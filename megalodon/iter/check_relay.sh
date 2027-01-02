#!/bin/sh
# Check the five source documents and the independent Relay conclusions.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
answers=$("${CETTA_BIN:-cetta}" --quiet --lang relay \
  --relay-input preamble "$here/../ramsey36/preamble.mgs" \
  --relay-input nal "$here/01_nal_truth.mg" \
  --relay-input experience "$here/02_experience_hygiene.mg" \
  --relay-input loop "$here/03_loop_state_machine.mg" \
  --relay-input boundaries "$here/04_data_boundaries.mg" \
  --relay-input extensions "$here/05_upstream_extensions.mg" \
  "$here/verify_relay.metta")
printf '%s\n' "$answers"
expected='[(Verified Truth 63)]
[(Verified History 117)]
[(Verified CheckpointsAndPacing 46)]
[(Verified Transcript 48)]
[(Verified LimitsAndFallback 47)]'
if [ "$answers" != "$expected" ]; then
  echo 'Missing or failed Iter proof in Relay' >&2
  exit 1
fi
