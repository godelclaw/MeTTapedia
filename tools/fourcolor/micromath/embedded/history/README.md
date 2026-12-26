# Linking the five junction laws

Each module starts with the same equations. If one module writes slot
6 and another reads slot 6, the second must still see the initial
equation. Conversely, if one instruction both reads and replaces slot
6, it must see the latest equation from **its own** proof, before that
replacement. This is the whole issue with reusing scratch space.

Keep one bit per slot saying whether the current module has written
there. Read a marked slot from scratch. Read any other slot from the
shared snapshot, using the zero projection outside the snapshot.
Copy the conclusion to a reserved address and clear the marks. Private
symbol names advance with the running frontier. The scratch contents
can stay where they are.

## What Lean proves

* [The simulation](MettapediaFourColor/MicroSimulate.lean) preserves
  every read and the claim written by each instruction, up to renaming.
  [The history theorem](MettapediaFourColor/MicroHistory.lean) transports
  citations using the GSLT set-history semantics.
* [Composition](MettapediaFourColor/MicroComposition.lean) works for any
  number of modules with room for their exports. The
  [consumer](MettapediaFourColor/MicroConsumer.lean) has access to the
  initial equations, the exports and its own earlier work.
  [Soundness](MettapediaFourColor/MicroPersistent.lean) transfers the
  conclusion in the initial vocabulary back to every valid initial model.
* [The executable linker](MettapediaFourColor/MicroCompile.lean) recovers
  fresh-name counts and export slots from the instructions. A
  [sparse cache](MettapediaFourColor/MicroCache.lean) implements the
  original step function with a proved equality for the entire replay.
* [The junction theorem](MettapediaFourColor/MicroJunctionAudit.lean)
  `junction_checked` assumes the stated snapshot, seven initial equations,
  module lengths and acceptance of all five input streams at their
  specified conclusions. It gives the complete linked trace, its length,
  the result in slot 206 and a persistent history of citations.
  The [nine final steps](MettapediaFourColor/MicroJunction.lean) use
  those seven equations and the five exports. Swapping the first two
  requested exports fails in the replay.

The proof uses the logical Micromath calculus in
[zariuq/MeTTapedia](https://github.com/zariuq/MeTTapedia/tree/e88138a2eb9871dce5c03c14583132fcf80283fd/lean/mettapedia/Mettapedia/Languages/Micromath)
and its [GSLT history semantics](https://github.com/zariuq/MeTTapedia/blob/e88138a2eb9871dce5c03c14583132fcf80283fd/lean/mettapedia/Mettapedia/GSLT/Compilation/Correctness/SetHistory.lean).
It treats natural-number indices and successful storage. The binary
codec, snapshot readback, interpreter run, byte comparison, C code and
machine limits are outside the kernel proof. The mathematical force
of the snapshot depends on its interpretation. The general geometry
is proved separately in Lean.

## Reproduce

Use the [embedded replay prerequisites](../README.md#reproduce) for
`UM`, `DK` and the curriculum checkout. Use Lean 4.36 with the
[compositional project's](../../../../../lean/fourcolor-classical/compositional)
Mathlib dependencies built. From the parent directory of this file,
set `CURRICULUM` to the directory containing `repack_micromath.py`.
Use a fresh output directory for the junction example.

```sh
python3 -B phase_junction_laws.py "$UM" "$CURRICULUM" "$DK" junction
git init -q semantics
revision=e88138a2eb9871dce5c03c14583132fcf80283fd
git -C semantics fetch --no-tags https://github.com/zariuq/MeTTapedia.git "$revision"
git -C semantics checkout "$revision" -- lean/batteries/mettail-core/MeTTailCore/Tools/ReprMatchers.lean \
  lean/mettapedia/Mettapedia/GSLT/Compilation/Correctness/SetHistory.lean \
  lean/mettapedia/Mettapedia/Languages/Micromath
python3 -B history/check.py semantics "$CURRICULUM" junction
```

The check hashes the six upstream files and the codec, builds in a
temporary directory, and runs [Link.lean](Link.lean) on the five
isolated proofs. Compare the output to the checked stream produced by
[link.c](../link.c) with the Dedukti join. Both have 62,889 producer
instructions, three initial equations, five exports and nine final
instructions. Both issue 8,220 fresh symbols. All 597,218 bytes agree.

```text
SHA-256 624ebbe0809b17d7949d136bb9ea171e47afe53bf9863d1957358a715b76abed
```

This comparison measures agreement of proof composition. The instruction
count and the set of geometric cases covered are unchanged.
