/-
PCTool: deterministic extraction / verification helper for ProofCompress.

Subcommands (all print one JSON object on stdout):
  pctool parse   FILE                       -- syntax-level info (no elaboration of FILE)
  pctool extract DIR MODULE                 -- elaborated info from DIR/MODULE.olean
  pctool verify  DIR_BEFORE DIR_AFTER MODULE-- compare two compiled versions of MODULE

Policy decisions (what is accepted) live on the Python side; this tool only reports facts.
-/
import Lean
import Lean.Replay

open Lean

namespace PCTool

/-! ## Environment loading -/

/-- Put `dir` in front of the default search path (LEAN_PATH + sysroot). -/
def setSearchPath (dir : Option System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  if let some d := dir then
    searchPathRef.modify fun sp => d :: sp

unsafe def loadEnv (imports : Array Import) (loadExts := false) : IO Environment := do
  enableInitializersExecution
  importModules imports {} (trustLevel := 0) (loadExts := loadExts)

/-! ## Expr utilities -/

/-- Number of distinct subterms (DAG size); robust against exponential tree blow-up. -/
partial def exprSize (e : Expr) : Nat :=
  let rec go (e : Expr) (s : Std.HashSet Expr) : Std.HashSet Expr :=
    if s.contains e then s else
    let s := s.insert e
    match e with
    | .app f a => go a (go f s)
    | .lam _ t b _ => go b (go t s)
    | .forallE _ t b _ => go b (go t s)
    | .letE _ t v b _ => go b (go v (go t s))
    | .mdata _ b => go b s
    | .proj _ _ b => go b s
    | _ => s
  (go e {}).size

def constDeps (e : Expr) : Array Name := e.getUsedConstants

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"

/-- Own axiom collector (does not rely on any cached environment extension). -/
partial def collectAxioms (env : Environment) (roots : Array Name) : Array Name :=
  let rec go (n : Name) (st : NameSet × NameSet) : NameSet × NameSet :=
    if st.1.contains n then st else
    let st := (st.1.insert n, st.2)
    match env.find? n with
    | none => st
    | some ci =>
      let st := if ci matches .axiomInfo _ then (st.1, st.2.insert n) else st
      let st := ci.type.getUsedConstants.foldl (fun st d => go d st) st
      match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants.foldl (fun st d => go d st) st
      | none =>
        match ci with
        | .inductInfo v => v.ctors.foldl (fun st d => go d st) st
        | _ => st
  let (_, ax) := roots.foldl (fun st r => go r st) (({} : NameSet), ({} : NameSet))
  ax.toArray.qsort (fun a b => a.toString < b.toString)

def ppExprStr (env : Environment) (e : Expr) : IO String := do
  let ctx : Core.Context := { fileName := "<pctool>", fileMap := default }
  let st : Core.State := { env }
  try
    let (fmt, _) ← (Meta.ppExpr e).run'.toIO ctx st
    return fmt.pretty 100
  catch _ => return toString e

def moduleConstants (env : Environment) (mod : Name) : IO (Array ConstantInfo) := do
  match env.getModuleIdx? mod with
  | none => throw <| IO.userError s!"module {mod} not found in environment"
  | some idx => return env.header.moduleData[idx.toNat]!.constants

def isInternalName (n : Name) : Bool :=
  n.isInternalDetail || n.hasMacroScopes

/-! ## extract -/

unsafe def extract (dir : String) (mod : Name) : IO Json := do
  setSearchPath (some dir)
  let env ← loadEnv #[{ module := mod }] (loadExts := true)
  let consts ← moduleConstants env mod
  let own : NameSet := consts.foldl (fun s c => s.insert c.name) {}
  let mut out : Array Json := #[]
  for ci in consts do
    let n := ci.name
    let value? := ci.value? (allowOpaque := true)
    let typeDeps := constDeps ci.type
    let valueDeps := match value? with | some v => constDeps v | none => #[]
    let ranges? := declRangeExt.find? (level := .private) env n
    let rangeJson := match ranges? with
      | some r => Json.mkObj [
          ("line", r.range.pos.line), ("col", r.range.pos.column),
          ("endLine", r.range.endPos.line), ("endCol", r.range.endPos.column),
          ("selLine", r.selectionRange.pos.line), ("selCol", r.selectionRange.pos.column)]
      | none => Json.null
    let typePP ← ppExprStr env ci.type
    out := out.push <| Json.mkObj [
      ("name", n.toString),
      ("kind", kindOf ci),
      ("internal", isInternalName n),
      ("isProp", match ci with | .thmInfo _ => true | _ => false),
      ("type", typePP),
      ("typeHash", toString ci.type.hash),
      ("typeSize", exprSize ci.type),
      ("valueSize", match value? with | some v => Json.num (exprSize v) | none => Json.null),
      ("typeDeps", toJson (typeDeps.map (·.toString))),
      ("valueDeps", toJson (valueDeps.map (·.toString))),
      ("ownTypeDeps", toJson ((typeDeps.filter own.contains).map (·.toString))),
      ("ownValueDeps", toJson ((valueDeps.filter own.contains).map (·.toString))),
      ("axioms", toJson ((collectAxioms env #[n]).map (·.toString))),
      ("range", rangeJson)]
  return Json.mkObj [("module", mod.toString), ("constants", Json.arr out)]

/-! ## verify -/

def sameConst (a b : ConstantInfo) : Bool :=
  kindOf a == kindOf b && a.levelParams == b.levelParams && a.type == b.type &&
    (match a, b with
     | .thmInfo _, .thmInfo _ => true   -- proofs may differ
     | .inductInfo x, .inductInfo y => x.ctors == y.ctors && x.numParams == y.numParams
        && x.numIndices == y.numIndices
     | .ctorInfo x, .ctorInfo y => x.induct == y.induct && x.cidx == y.cidx
     | .recInfo x, .recInfo y => x.rules.map (·.rhs) == y.rules.map (·.rhs)
     | _, _ => a.value? (allowOpaque := true) == b.value? (allowOpaque := true))

partial def stripForalls : Expr → Expr
  | .forallE _ _ b _ => stripForalls b
  | .mdata _ b => stripForalls b
  | e => e

unsafe def verify (dirBefore dirAfter : String) (mod : Name) : IO Json := do
  setSearchPath (some dirBefore)
  let envB ← loadEnv #[{ module := mod }]
  let constsB ← moduleConstants envB mod
  setSearchPath (some dirAfter)
  let envA ← loadEnv #[{ module := mod }]
  let constsA ← moduleConstants envA mod
  let mapA : Std.HashMap Name ConstantInfo := constsA.foldl (fun m c => m.insert c.name c) {}
  -- 1. every original constant must be preserved
  let mut preserved : Array Json := #[]
  for cb in constsB do
    let n := cb.name
    let isThm := cb matches .thmInfo _
    -- auxiliary proof constants (`foo._proof_1` etc.) belong to proofs and may disappear
    if isThm && isInternalName n then continue
    let status := match mapA[n]? with
      | none => "missing"
      | some ca =>
        if kindOf ca != kindOf cb then "kind_mismatch"
        else if ca.type != cb.type || ca.levelParams != cb.levelParams then "type_mismatch"
        else if !sameConst cb ca then "value_mismatch"
        else "ok"
    preserved := preserved.push <| Json.mkObj [
      ("name", n.toString), ("kind", kindOf cb), ("status", status)]
  -- 2. facts about every constant of the new module
  let ownA : NameSet := constsA.foldl (fun s c => s.insert c.name) {}
  let mut after : Array Json := #[]
  for ca in constsA do
    let valueDeps := match ca.value? (allowOpaque := true) with
      | some v => constDeps v | none => #[]
    after := after.push <| Json.mkObj [
      ("name", ca.name.toString), ("kind", kindOf ca),
      ("internal", isInternalName ca.name),
      ("isNew", !(constsB.any (·.name == ca.name))),
      ("ownDeps", toJson (((constDeps ca.type ++ valueDeps).filter ownA.contains).map
        (·.toString))),
      ("axioms", toJson ((collectAxioms envA #[ca.name]).map (·.toString)))]
  -- 2b. packaging heuristic: does a new statement literally contain an original statement
  -- (or its quantifier-free body)? e.g. `G : A ∧ B` or `G : ∀ n, P n ∧ Q n`.
  let mut embeds : Array Json := #[]
  for ca in constsA do
    if isInternalName ca.name || constsB.any (·.name == ca.name) then continue
    unless ca matches .thmInfo _ do continue
    for cb in constsB do
      if isInternalName cb.name then continue
      unless cb matches .thmInfo _ do continue
      let body := stripForalls cb.type
      let whole := (ca.type.find? (· == cb.type)).isSome
      let inner := exprSize body ≥ 5 && (ca.type.find? (· == body)).isSome
      if whole || inner then
        embeds := embeds.push <| Json.mkObj [("new", ca.name.toString),
          ("original", cb.name.toString), ("mode", if whole then "statement" else "body")]
  -- 3. kernel replay of the new module on top of its imports only
  let imports := envA.header.moduleData[(envA.getModuleIdx? mod).get!.toNat]!.imports
  let base ← loadEnv imports
  let mut replayOk := true
  let mut replayErr := ""
  try
    discard <| Kernel.Environment.replay mapA base.toKernelEnv
  catch e =>
    replayOk := false
    replayErr := toString e
  return Json.mkObj [
    ("module", mod.toString),
    ("imports", toJson (imports.map (·.module.toString))),
    ("preserved", Json.arr preserved),
    ("after", Json.arr after),
    ("embeds", Json.arr embeds),
    ("replayOk", replayOk), ("replayError", replayErr)]

/-! ## parse -/

structure SynStats where
  tokens : Nat := 0
  nodes : Nat := 0
  chars : Nat := 0

partial def synStats (stx : Syntax) (s : SynStats := {}) : SynStats :=
  match stx with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.docComment || kind == ``Lean.Parser.Command.moduleDoc then s
    else
      let s := if kind == nullKind then s else { s with nodes := s.nodes + 1 }
      args.foldl (fun s a => synStats a s) s
  | .atom _ val => { s with tokens := s.tokens + 1, nodes := s.nodes + 1, chars := s.chars + val.length }
  | .ident _ raw _ _ =>
    { s with tokens := s.tokens + 1, nodes := s.nodes + 1, chars := s.chars + raw.toString.length }
  | .missing => s

def SynStats.toJson (s : SynStats) : Json :=
  Json.mkObj [("tokens", s.tokens), ("nodes", s.nodes), ("chars", s.chars)]

partial def collectKinds (stx : Syntax) (s : NameSet := {}) : NameSet :=
  match stx with
  | .node _ kind args => args.foldl (fun s a => collectKinds a s) (s.insert kind)
  | _ => s

partial def collectAtoms (stx : Syntax) (s : Std.HashSet String := {}) : Std.HashSet String :=
  match stx with
  | .node _ _ args => args.foldl (fun s a => collectAtoms a s) s
  | .atom _ val => s.insert val
  | _ => s

partial def findKind? (stx : Syntax) (p : Name → Bool) (depth : Nat) : Option Syntax :=
  match stx with
  | .node _ kind args =>
    if p kind then some stx
    else if depth == 0 then none
    else args.findSome? (findKind? · p (depth - 1))
  | _ => none

def posJson (stx : Syntax) : List (String × Json) :=
  match stx.getPos? (canonicalOnly := false), stx.getTailPos? (canonicalOnly := false) with
  | some a, some b => [("start", a.byteIdx), ("stop", b.byteIdx)]
  | _, _ => []

def declValKinds : List Name := [``Lean.Parser.Command.declValSimple,
  ``Lean.Parser.Command.declValEqns, ``Lean.Parser.Command.whereStructInst]

def commandJson (fileMap : FileMap) (stx : Syntax) : Json := Id.run do
  let mut fields : List (String × Json) := [("kind", Json.str stx.getKind.toString)] ++ posJson stx
  fields := fields ++ [("stats", (synStats stx).toJson),
    ("kinds", toJson ((collectKinds stx).toArray.map (·.toString))),
    ("atoms", toJson (collectAtoms stx).toArray)]
  if let some idStx := findKind? stx (· == ``Lean.Parser.Command.declId) 3 then
    let nameStx := idStx[0]
    fields := fields ++ [("declName", Json.str nameStx.getId.toString)]
    if let some p := nameStx.getPos? then
      let pos := fileMap.toPosition p
      fields := fields ++ [("selLine", toJson pos.line), ("selCol", toJson pos.column)]
    if let some v := findKind? stx (declValKinds.contains ·) 3 then
      fields := fields ++ [("value", Json.mkObj (posJson v ++ [("stats", (synStats v).toJson)]))]
  -- keyword of the declaration (`theorem`, `lemma`, `def`, ...)
  if stx.getKind == ``Lean.Parser.Command.declaration then
    fields := fields ++ [("declKind", Json.str stx[1].getKind.toString),
      ("modifiers", Json.mkObj (posJson stx[0] ++ [("stats", (synStats stx[0]).toJson)]))]
  return Json.mkObj fields

unsafe def parse (file : String) : IO Json := do
  setSearchPath none
  let contents ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext contents file
  let (header, mps, msgs) ← Parser.parseHeader inputCtx
  let imports := Elab.headerToImports header
  let env ← loadEnv imports (loadExts := true)
  let mut mps := mps
  let mut msgs := msgs
  let mut cmds : Array Json := #[]
  repeat
    let pmctx : Parser.ParserModuleContext := { env, options := {} }
    let (stx, mps', msgs') := Parser.parseCommand inputCtx pmctx mps msgs
    mps := mps'
    msgs := msgs'
    if Parser.isTerminalCommand stx then break
    cmds := cmds.push (commandJson inputCtx.fileMap stx)
  let mut errs : Array String := #[]
  for m in msgs.toList do
    if m.severity == .error then
      errs := errs.push s!"{m.pos.line}:{m.pos.column}: {← m.data.toString}"
  return Json.mkObj [
    ("file", file),
    ("imports", toJson (imports.map (·.module.toString))),
    ("headerStop", (header.raw.getTailPos? (canonicalOnly := false)).map (·.byteIdx) |>.getD 0),
    ("commands", Json.arr cmds),
    ("parseErrors", toJson errs)]

end PCTool

unsafe def main (args : List String) : IO UInt32 := do
  try
    let j ← match args with
      | ["parse", file] => PCTool.parse file
      | ["extract", dir, mod] => PCTool.extract dir mod.toName
      | ["verify", d1, d2, mod] => PCTool.verify d1 d2 mod.toName
      | _ => throw <| IO.userError "usage: pctool (parse FILE | extract DIR MOD | verify DIR_BEFORE DIR_AFTER MOD)"
    IO.println j.compress
    return 0
  catch e =>
    IO.eprintln s!"pctool error: {e}"
    return 1
