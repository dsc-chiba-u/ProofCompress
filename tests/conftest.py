from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
TINY_BEFORE = ROOT / "datasets/tiny/before/Tiny.lean"
TINY_GOLD = ROOT / "datasets/tiny/gold/Tiny.lean"
DEFS_BEFORE = ROOT / "datasets/defs/before/Defs.lean"
TINY_TARGETS = ["Tiny.six_dvd_seven_pow_sub_one", "Tiny.four_dvd_five_pow_sub_one",
                "Tiny.ten_dvd_eleven_pow_sub_one"]


@pytest.fixture(scope="session")
def tiny(tmp_path_factory):
    from proofcompress.library import analyze
    return analyze(TINY_BEFORE.read_text(), "Tiny", tmp_path_factory.mktemp("tiny_before"))


@pytest.fixture(scope="session")
def defs(tmp_path_factory):
    from proofcompress.library import analyze
    return analyze(DEFS_BEFORE.read_text(), "Defs", tmp_path_factory.mktemp("defs_before"))
