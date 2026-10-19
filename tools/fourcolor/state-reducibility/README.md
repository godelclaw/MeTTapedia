# Ribbon-state reducibility

This directory independently reproduces the finite Birkhoff-diamond calculation
of Scott Baldridge and Ben McCarty,
[A new way to prove configuration reducibility using gauge theory](https://arxiv.org/abs/2412.18558v1),
Proposition 5.1. The paper and ancillary files are pinned in
[source-pins.json](source-pins.json). Their arXiv distribution licence does not
grant a general software licence; no upstream notebook or binary dataset is
redistributed here. The Python implementation was written independently.

Run from the repository root:

```sh
python3 tools/fourcolor/state-reducibility/reproduce_birkhoff.py \
  --check tools/fourcolor/state-reducibility/birkhoff-reproduction.json
```

The calculation uses only the Python standard library. It does not invoke
Mathematica, the classical configuration certificates, or a Four Colour theorem.

## Reproduction

| Object | Independently reproduced |
|---|---:|
| Basic cap shapes | 130 |
| Caps after the notebook's filter | 34,179 |
| Caps with a normalized proper three-colouring | 14,602 |
| Caps admitting a three-coloured reducer state | 3,744 |
| Coloured reducer caps | 7,210 |
| Reducer edge-state cube | 64 = 2^6 |
| Diamond edge-state cube | 2,097,152 = 2^21 |
| Checked diamond extension witnesses | 7,210 |

The diamond has twelve vertices, fifteen internal edges and six boundary
spokes. Its four internal faces in the plane state are all pentagons. The
paper's reducer has **two vertices and a bypass edge**, rather than the
four-vertex path used in the separate P2 investigation.

Each ribbon edge has two possible strand pairings. The search assigns one of
the 24 proper corner-colour triples to each trivalent vertex and requires the
unordered colour pair to agree across each edge. An assignment determines the
twist bits uniquely. Conversely, every properly coloured ribbon state gives
such an assignment, so this searches the whole state cube without materializing
all 2^21 uncoloured states.

The independent verifier joins literal strands into circles. It checks that
each circle has one colour, both sides of each edge differ, cap interactions
are respected, and at most two exterior arcs change to the fourth colour.
All 7,210 cases pass. These witnesses need at most one changed arc: 4,010 use
none and 3,200 use one. Corrupting a twist is rejected. The output shares
62 actual coloured patch witnesses among the joint cases; this number is
unrelated to the 62 classical certificates in the conditional P2 theorem.

Two source discrepancies are recorded rather than silently corrected:

* Section 5.1 prints 44,707 intermediate caps; the notebook and independent
  enumeration give **43,707**.
* One notebook filter has `f==7||f==10` where its geometric pattern requires
  `f==9||f==10`. Retaining that permissive condition gives 34,179 caps.
  Correcting it gives 34,017, exactly the independent arc-separation filter.
  All 162 additional caps are unused by the reducer; no compatible case is
  lost, and the extension result is unchanged.

This is **program-checked finite mathematics**, not a Lean kernel certificate,
a new P2 reduction, or a reduction in the unconditional catalogue. Exact
soundness obligations appear in [soundness-audit.txt](soundness-audit.txt).

## Physical P2 and P3 obstructions

The native 58/62-vertex fixture already stored in the classical tools also
supplies explicit failures of fixed-outside state extension. These are actual
plane graphs and proper three-coloured source ribbon states, rather than
unrealized arc diagrams. Run:

```sh
python3 tools/fourcolor/state-reducibility/check_p2_state_obstruction.py \
  --configuration P2 \
  --check tools/fourcolor/state-reducibility/p2-state-obstruction.json
python3 tools/fourcolor/state-reducibility/check_p2_state_obstruction.py \
  --configuration P3 \
  --check tools/fourcolor/state-reducibility/p3-state-obstruction.json
```

An optional `--independent-c DIRECTORY` compiles the separate exhaustive C
verifier there and checks the obstruction and an extendable positive control.
Both implementations allow **all outside face colours to vary**. They retain
the actual outside strand connectivity and contacts, including two closed
outside circles omitted by an arc-only cap.

| Patch | Specified reducer | Target states | Internal topological bridge | Outside topological bridge | Literal five-clique |
|---|---|---:|---:|---:|---:|
| Two adjacent pentagons, P2 | Four-vertex zigzag path | 32,768 | 32,740 | 20 | 8 |
| Three pairwise-adjacent pentagons, P3 | Pentagon with an attached leaf | 262,144 | 262,007 | 97 | 40 |

Every target twist mask has a face adjacent to itself or a five-clique in its
full face-adjacency graph. Thus no proper four-face-colouring exists with this
outside ribbon state fixed, irrespective of the source colours. In particular,
Kempe face recolouring that keeps that outside state fixed cannot repair these
specified reducers. The receipts retain the source masks, ordered arcs,
outside contacts and the explicit five-cliques.

Both patches have **six spokes**. Three pentagons joined in a path have seven;
that is a different configuration from the pairwise-adjacent P3 case in
Conjecture 3. These obstructions do not exclude every other smaller reducer,
weak P2, or a procedure that changes the outside ribbon state itself. No Lean
statement or unconditional catalogue reduction is claimed here.

## The preceding P2 argument

The extremal relocation argument remains open. An essential escaping exchange
has not been shown to finish a colouring or supply a compatible strictly
smaller marked witness. Writing the exact change as
`new_area = old_area - 2 + delta`, minimality gives `delta >= 2`, while strict
descent requires `delta <= 1`. The needed independent geometric bound is absent.

With the 62 retained certificates and the checked discharging assembly,
`FourColor.P2Replay62.fourColorTheorem_of_P2` proves Four Colour from weak P2.
Conversely, Four Colour rules out minimal counterexamples and thus makes weak
P2 vacuous. The conditional theorem therefore identifies the full remaining
difficulty; it does not establish weak P2. The full source catalogue and quiz
correspondence data are still imported. The unconditional Emery/Gonthier
baseline remains 633 configurations, 629 original repair roots and 32 rules.

The unsuccessful suppliers retain precise replayable evidence:

| Proposed implication | Replay and limitation |
|---|---|
| Structural junction has a small cut | [Structural inputs](../classical/check_p2_structural_inputs.py): an admitted coloured structural example has boundary 12; it is not a trapped minimum. |
| A lens supplies positive charge and contains P2 | [Lens charge](../classical/check_p2_lens_charge.py): the genuine two-arc lenses have zero final charge, while positive charge occurs in other cells. |
| Parity alone selects a useful exchange | [Relocation supply](../classical/check_p2_relocation_supply.py): a bad actual choice exists alongside a successful alternative. |
| Overlapping sites preserve a fixed exterior | [Overlap transfer](../classical/check_p2_overlap_transfer.py): all specified cyclic readings and palettes fail for one fixed common exterior. |
| Immediate transport or arbitrary normalization decreases area | [Transport rank](../classical/check_p2_transport_rank.py): area can increase; the saved outputs instead finish. |
| Fan insertion transports the existing repair unconditionally | [Large-face bridge](../classical/check_p2_large_face_bridge.py): an abstract closed obstruction and an erased boundary edge invalidate the proposed substitution. |

[The joint-cube replay](../classical/check_p2_joint_cube.py) retains 108 shared
states and all 42 bad path words, with no finishing state. It verifies exact
pair actions, noncrossing matchings and colour symmetry on that same state
set. Its atoms are not actual graph colourings: no physical trapped exterior,
weak-P2 refutation or impossibility of geometry-sensitive composition follows.
All previously checked proofs and their complete conditional consumers remain.
