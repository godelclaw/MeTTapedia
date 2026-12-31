# Iter proofs in Megalodon and Relay

A new user task resets the clock. Later in the **same turn** the model
can return a call named `nop`. Does Iter wait? Yes. The reset belongs to
input handling. The retained batch determines whether to start a fresh burst.

| Input | Retained call | Prior count | Next count | Wait | Fresh burst |
|---|---|---:|---:|---|---|
| User | `read` | 49 | 0 | No | No |
| User | `nop` | 49 | 0 | Yes | Yes |
| Quiet | `read` | 49 | 0 | Yes | No |
| Quiet | `nop` | 49 | 0 | Yes | Yes |

This table uses the [historical Step][step] with a limit of 50. The
[loop model](03_loop_state_machine.mg) separates `next_post_task` from
`next_new_burst`. After user input followed by `nop` the former is zero
and the latter is one. On the next quiet poll Iter selects a task.

## Check the proofs

From the MeTTapedia root, with [CeTTa][engine] and its matching library
installed, set `CETTA_BIN` to the executable if it is outside PATH.

```sh
./megalodon/iter/check_relay.sh
"${CETTA_BIN:-cetta}" --lang petta --profile extended --no-results megalodon/iter/verify_iter.metta
```

[check_relay.sh](check_relay.sh) runs `--lang relay`. It grants access to
the [Egal preamble](../ramsey36/preamble.mgs) and the five source documents.
[verify_relay.metta](verify_relay.metta) checks all 321 theorems with
CeTTa's Megalodon kernel. Each document must have zero new axioms, admits,
unfinished proofs and `aby` steps. The preamble remains part of the basis.

Relay then constructs new proof terms using the resulting signatures.
It checks each closed term against an independently specified conclusion.
For example, assuming either zero wait or zero fresh burst after user input
and `nop` leads to `0 = 1`. The [previous model][old] passed its own
theorem checks and fails this additional check.

| Source | Checked | Further conclusion tested in Relay |
|---|---:|---|
| [Truth](01_nal_truth.mg) | 63 | A valid truth value and its negation can feed deduction. |
| [Experience](02_experience_hygiene.mg) | 117 | Two passes removing orphan results still leave no leading tool row. |
| [Loop](03_loop_state_machine.mg) | 46 | Exact recovery at the user and tool checkpoints. The `nop` outcome holds with or without new input. |
| [Data](04_data_boundaries.mg) | 48 | Feeding two chunks together or separately leaves the same bounded tail. |
| [Extensions](05_upstream_extensions.mg) | 47 | Zero omissions imply the count fits. Two provider exceptions preserve the primary error. |

The second command runs the original [PeTTa harness](verify_iter.metta)
over the same documents and checks 12 cleanup and 14 extension examples.
The two harnesses share a kernel. The [GödelClaw proofs][relay] also give
independent constructions in dependent types and in Relay's HOTG theory.

## Check what the program does

Use a Git checkout of [godelclaw/iter][iter] containing the historical
`metta-native` revision. No checkout switch, model or API key is needed.

```sh
./megalodon/iter/check_reference.sh "$ITER_REPO"
```

The [fixture](reference.metta) uses the original `Step` with scripted
input, model, tool, wait and persistence operations. The eight trials cross
two counts, two inputs and two call names. Each `Observed` row records
status, count, fresh burst, post-task mode, wait and the two checkpoint
lengths. The user turn saves one row before the request and three after
the assistant and its tool reply. This checks checkpoint placement.
The recovery theorems assume the saved prefix is still available.

Two scope limits matter when comparing versions.

* The reliability inequalities concern exact arithmetic. The historical
  [score update][scorer] feeds four-decimal results back into the next
  update. Two successes followed by four failures yield `0.3333`.
  Reversing the groups yields `0.3334`. After 132 and 133 consecutive successes
  the stored confidence is `0.993` both times. The fixture checks all three
  observations.
* The mathematical window retains zero rows when the count cut fires with
  retention zero. [Python's slice][slice] at that setting selects every row.
  Its character budget and leading-tool cleanup may still remove rows.

These are results about the named models and observations. They leave
transport, external effects and the behavior of a language model open.

[engine]: https://github.com/godelclaw/CeTTa/tree/aec55212e7ab50e3eda8fd0607ea2f608119ac48
[step]: https://github.com/godelclaw/iter/blob/38c7c7066dfde8204af24ec3faed87117bec98ff/iter.metta#L135-L182
[scorer]: https://github.com/godelclaw/iter/blob/38c7c7066dfde8204af24ec3faed87117bec98ff/lib_reliability.metta#L51-L80
[old]: https://github.com/godelclaw/MeTTapedia/blob/e170fb11e21c8dd5453f398628b4c2580f5707db/megalodon/iter/03_loop_state_machine.mg#L599-L683
[slice]: https://github.com/patham9/iter/blob/d207c43eed3b41888cb9ad48d1bb057b2f2a9a4c/iter.py#L319-L329
[relay]: https://github.com/godelclaw/godelclaw/tree/main/proofs
[iter]: https://github.com/godelclaw/iter/tree/metta-native
