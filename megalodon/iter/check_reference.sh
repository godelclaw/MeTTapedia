#!/bin/bash
# Check the actual equations targeted by the proofs, without running a model.
set -euo pipefail
repo=${1:?Supply a godelclaw/iter checkout containing the metta-native branch}
ref=38c7c7066dfde8204af24ec3faed87117bec98ff
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
observed=$({
  echo '!(import! &self (library str))'
  # The constants, list helpers, Step and all three score equations.
  git -C "$repo" show "$ref:iter.metta" | sed -n '22p;27p;32p;39,40p;135,182p'
  git -C "$repo" show "$ref:lib_reliability.metta" | sed -n '47,67p'
  cat "$here/reference.metta"
} | "${CETTA_BIN:-cetta}" --lang petta --quiet --profile extended --repl |
    grep -E '^\((Observed|Revised|Plateau) ')
printf '%s\n' "$observed"
expected='(Observed ok 8 false true false (Cuts 0 2))
(Observed ok 0 true true true (Cuts 0 2))
(Observed ok 0 false false false (Cuts 1 3))
(Observed ok 0 true false true (Cuts 1 3))
(Observed ok 0 false true true (Cuts 0 2))
(Observed ok 0 true true true (Cuts 0 2))
(Observed ok 0 false false false (Cuts 1 3))
(Observed ok 0 true false true (Cuts 1 3))
(Revised 0.3333 0.8571)
(Revised 0.3334 0.8571)
(Plateau (Revised 1.0 0.993) (Revised 1.0 0.993))'
if [ "$observed" != "$expected" ]; then
  echo 'The reference changed a turn, checkpoint or rounding witness' >&2
  exit 1
fi
