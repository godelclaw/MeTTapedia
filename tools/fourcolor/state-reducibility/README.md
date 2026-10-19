# Ribbon-state reducibility

This directory independently reproduces the finite Birkhoff-diamond calculation
of Scott Baldridge and Ben McCarty,
[A new way to prove configuration reducibility using gauge theory](https://arxiv.org/abs/2412.18558v1),
Proposition 5.1. The paper and ancillary files are pinned in
[source-pins.json](source-pins.json). Their arXiv distribution licence does not
grant a general software licence; no upstream notebook or binary dataset is
redistributed here. The Python implementation was written independently. The
same state semantics also support the P2 decision and P3 tests below.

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

## P2 decision

The **uniform smaller cubic disk-reducer law fails** for P2, in the exact
domain stated in [p2-classification.txt](p2-classification.txt). The finite
classification has 1,174 boundary-relation representatives. Exactly 120 have
no source Tait colouring. Every remaining representative has a constructed
actual exterior obstruction; sixteen shared joint cap patterns suffice.

The construction checks the complete source and target plane maps, their
connectedness and absence of bridges, the literal reducer and ordered ports,
proper source three-coloured ribbon states, reconstructed source plane
four-colourings, the two pentagonal target faces and strict size reduction.
The examples have 34–52 source vertices and 40–54 target vertices. This uses
no Four Colour theorem.

```sh
python3 tools/fourcolor/state-reducibility/decide_p2.py \
  --independent-c /tmp/p2-state-verifier \
  --check tools/fourcolor/state-reducibility/p2-decision.json
```

The independent C check enumerates all 32,768 target twist masks for each of
the sixteen shared patterns, allowing all exterior colours to vary. Every
case fails. Removing the contact constraints gives an extendable positive
control. A separate Python check supplies an elementary obstruction for
every mask: a self-adjacent face or a literal five-clique. Across the sixteen
patterns, only 76 masks need the five-clique argument. The Python cap test
also allows any number of changes to the fourth colour; its failure is not
an artifact of limiting changes to two arcs.

The uniform mechanism behind the negative result is constructive. Build a
plane arc diagram in which every differently coloured pair of arcs meets.
Sew it to the actual reducer and refine only the exterior to make the map
cubic, preserving its strands. The resulting complete tripartite contact
graph forces any four-colouring, after one common palette permutation, to
keep each arc's original colour or use the fourth colour. The failed joint
cap relation already excludes every such assignment.

This also excludes ordinary face Kempe switches **while the outside ribbon
state stays fixed**: there is no possible exterior four-colouring that could
finish. Soundness of switching an actual component is proved directly in
the classification note; no cap-only approximation is used.

The quantifiers matter. For each fixed smaller reducer, an obstructing
exterior is constructed; the exterior may depend on the reducer. This does
not refute a globally selected reducer, weak P2 under minimal-counterexample
hypotheses, or operations that change the outside twists. The classification
argument and computations are not yet Lean kernel proofs. The completed
classical theorem and its 62-certificate conditional P2 consumer are unchanged.

## P3 test and conditional leverage

The same construction has a second consumer: three **pairwise-adjacent**
pentagons, with six ports and 262,144 local twist states. Applying the two
noncrossing deletion/suppression operations generates 362 admitted smaller
reducers. Three have no source Tait colouring; all 359 nonempty cases have
physical obstructions. Thirteen joint patterns suffice. One pattern requires
retaining a genuine closed outside circle of the third colour; omitting it
would invalidate the recolouring argument.

```sh
python3 tools/fourcolor/state-reducibility/probe_p3.py \
  --independent-c /tmp/p3-state-verifier \
  --check tools/fourcolor/state-reducibility/p3-surgery-obstructions.json
```

This P3 reducer family is **not** a classification of every possible smaller
reducer. Its failures therefore do not settle the whole P3 case of Conjecture
3. The single-pentagon and single-hexagon cases were not decided, and the
conjecture's disjunction is not refuted.

A separate, explicitly hypothetical P3 closer was measured in the unchanged
1997 discharging presentations. Fresh changed-checker replay for every hub
degree 7–11 succeeds with **462 classical configurations plus P3**, versus
629 configurations in the baseline. All 462 are actually selected in the new
replay. This is a feasible conditional cover, not a minimum claim, a verified
P3 law, or a Lean endpoint. Degrees 5 and 6 were not included in that experiment.

Given separately obtained original research-use sources, replay with:

```sh
python3 tools/fourcolor/state-reducibility/replay_p3_leverage.py \
  --source-dir SOURCE_DIRECTORY --output OUTPUT_DIRECTORY \
  --check tools/fourcolor/state-reducibility/p3-leverage.json
```

Only independently written instrumentation and hashes are distributed here.
The original RSST program, configurations and generated derivatives are not
redistributed. Every run checks the terminal verification message as well as
the exit code, and a hypothetical P3 success closes only its current axle,
preserving all pending stack obligations. The unconditional catalogue count
has not changed.

## The original native P2 and P3 obstructions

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
