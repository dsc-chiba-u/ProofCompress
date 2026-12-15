#!/usr/bin/env bash
# Launch Phase 2 workflow targets detached. Usage: experiments/phase2/run.sh <log name> <cores> <api> <targets...>
# The Bedrock key is read from ~/.bashrc (long-term key in AWS_BEARER_TOKEN; boto3 reads
# AWS_BEARER_TOKEN_BEDROCK). Nothing about the key is printed or logged.
cd "$(dirname "$0")/../.."
source ~/.bashrc 2>/dev/null
export AWS_BEARER_TOKEN_BEDROCK="${AWS_BEARER_TOKEN:-$AWS_BEARER_TOKEN_BEDROCK}"
export PATH=$HOME/.elan/bin:$HOME/anaconda3/bin:$PATH HF_HUB_OFFLINE=1 TOKENIZERS_PARALLELISM=false
name=$1; cores=$2; api=$3; shift 3
mkdir -p logs/phase2
snakemake -s experiments/phase2/Snakefile --unlock "$@" > /dev/null 2>&1
setsid nohup snakemake -s experiments/phase2/Snakefile "$@" --cores "$cores" --resources api="$api" \
  --keep-going --rerun-incomplete --rerun-triggers mtime > "logs/phase2/snake_$name.log" 2>&1 < /dev/null &
