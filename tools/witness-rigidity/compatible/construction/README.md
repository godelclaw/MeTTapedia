# The mathematics of distinctions and construction

A verifier receives a request and a proposed answer. A constructor receives the request and has to choose an answer. What does it cost to use the information the verifier preserves?

There is a useful sanity check. Suppose a report determines whether **every** proposed answer is acceptable. Then requests with the same report have identical sets of acceptable answers. On a finite domain with at least one answer per request, a constructor could use a lookup table indexed by the report. An information argument alone cannot rule that out. A meaningful separation must say what it costs to obtain the report, store the table, make a choice or use that choice after the next change.

## Start with one change

Take two bits and expose only the first. A verifier for the first bit can check a proposed answer. Both 00 and 01 give it the same report. After swapping the bits they demand opposite answers. An observer that merges the two inputs can verify the present bit. It cannot update that report through the swap without more information.

For a general relation $R$, write $A_x$ for the answers acceptable at $x$. If the public history leaves a possible population $S$, the answers safe to return immediately are

$$
\bigcap_{x\in S} A_x.
$$

This simple operation gives four different tests.

| Demand | Test |
|---|---|
| Verify a proposed answer $y$ | Membership of $y$ is constant across the population. |
| Choose an answer now | The intersection contains an available answer. |
| Choose an action | The action is available throughout the population and every possible report permits a winning continuation. |
| Keep the choice within budget | The history leading to each possible outcome carries its own cost. |

The choice of when a restriction arrives already matters on twelve bits. In [one family](../disclosure) the exact message alphabet grows from 2 to 924 when disclosure is delayed. With no stored message the corresponding rereading task takes exactly six adaptive probes in the worst case.

## Three results to read first

### 1. One observer at many scales

The [graded choice theorem](../hierarchical-choice) gives a positive rule or a small certificate of impossibility for every acceptance relation, under an exact criterion on the two systems of distances. The criterion holds for ultrametrics. A counterrule picks a rejecting request for each possible answer and must contract strictly when it changes requests. It meets every permitted positive rule in exactly one cell.

Take $n$ requests and $m$ answers with independently readable acceptance bits. Checking a supplied legal rule takes $n$ tests. Deciding existence takes $nm$ in the deterministic worst case. Finding one under a promise of existence takes exactly $n(m-1)$. Any adaptive selector has a successful history whose entire list of queries suffices as a fixed schedule. The answer function after reading that list can change.

For a concrete example, group four labels 00, 01, 10 and 11 by their first bit. Let each request accept all labels except its own. At the finer scale require equal answers within each input group. At the coarser scale require a common first bit across all answers. Each scale alone permits a solution. Together they fail because the input group matching that common bit must use one of its own two labels for both requests. Whichever label it uses rejects itself.

This is a theorem about the [distinction calculus](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/GradedQueries.lean). With [group reports](../graded), a map's one-sided preservation allowance describes the sensor threshold shift needed for transfer over an entire finite interaction. There are separate costs for finding that map and for using it. When a minimum preservation allowance is positive on finite hierarchies with an answer per row, a single rejecting map certifies that every smaller allowance fails. This separates checking the quality of a candidate from establishing optimality.

The failure can persist even when every small test passes. In a [random table](../random-choice) of 20,480 requests and as many answers, each acceptance bit is independently fair. Pair the requests and group the answers in twenties. Require agreement within each pair and membership in a single answer group across pairs. With probability greater than $1-2^{-36}$, each requirement can be met separately on the whole table, both can be met on **every** subset of at most 170 pairs, and they cannot be met together on the whole table. Lean proves the finite inequality. An exact integer calculation evaluates the bound.

### 2. Finding one of many successful checks

In the [binary tree example](../selection), a 20-bit name fixes a sequence of priorities for inspecting a tree with 1,048,576 input bits. For **every** input, at least 524,289 names work within 76,543 probes. Returning just one working name with a deterministic guarantee requires at least 972,033 distinct probes somewhere. Random sampling followed by checking takes under two attempts in expectation.

Why can a short name cost so much to find? Run the selector and then the check it selects. If their joint history always misses a bit, flip one missed bit chosen from the history. The same history replays, pairing away the full parity coefficient of the decision. In this example that coefficient is nonzero. The argument charges queries, including the cost of finding the name, without charging local computation.

### 3. When a real machine can forget a distinction

On an arbitrary Mathlib stack machine, reaching a halted configuration with the correct projected stack can give a false positive. A wrong internal state or leftover scratch data suffices. For a computation already certified to produce a valid output, projection plus the halt flag is sufficient **at every deadline**, even before the certified time bound. No earlier invalid stop could be repaired later.

The [machine observer](../halt) makes both observations executable and proves their precise domains of validity. It also recovers the original time witness from a successful full observation. This is a case where an invariant makes some distinctions genuinely unnecessary.

## Histories, costs and consistency

[Execution histories](../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/BudgetDisclosure.lean) concatenate, and a monoidal price multiplies in execution order. With exact accounting, reading the price from the completed path and accumulating it while stepping give the same enriched endpoints. The [declaration-level Cost functor](../../../../lean/mettapedia/Mettapedia/GSLT/LanguageDef/CostFunctor.lean) concerns translation of symbols. The operational theorem uses actual paths and a step accounting hypothesis.

[Strategy transfer](../policies) keeps the association between each price and its outcome. Fix the same dynamics and initial term on both sides, use natural prices and assume the current term and public action–report pair determine the next term. Then a carried allowance $v$ gives an exact local criterion for transfer at every finite horizon. On each reachable step, the target charge plus the next allowance cannot exceed the source charge plus the current allowance. Hidden branches can make this pointwise test arbitrarily more demanding than the observable guarantee.

[Reversible choice](../reversible) shows how a consistency requirement can create a memory cost. When eight of sixteen positions are occupied and the input permutes the positions, following one member needs 16 states. Returning the same member whenever the occupied set is the same needs 12,870. This is a count of memory states, corresponding to four and fourteen bits. The more general classification allows bounds on the number or quantale weight of worlds represented by a memory state.

Bennett's extension count is useful here. Its limits are also measurable. Two [families with identical count histograms](../adaptive) can have ratios of adaptive reward to the best fixed choice of $1$ and $4^r$. The missing information is which dispensable positions can be chosen **together**. In these examples the gain concerns expected reward. Both procedures still inspect every position in the worst case. The [observation theorem](../observation) determines how many inspections make the price identifiable.

## One witness versus a compatible history

The [v13 application](../couplings) rewrites Goertzel's simultaneous coupling obligations at a fixed leakage bound into finite tests. It treats the support-wide coherence condition separately. [Adaptive inspections](../inspections) explain the failure of switching between individually perfect couplings when one coupling must serve every test. These results leave the existing obstruction to the full combination of assumptions in place.

A different model measures the cost of revising an actual agreement. In a family of 120-state systems with six edits per step, the least temporary error is 10 to satisfy each final-layer request separately, 11 to follow one complete history and 18 to recover from every legal checkpoint. At 11 there are at least 12,376 connected components. [The proof](../connected-repair) accounts for arbitrary legal sublists as well as the compressed representatives.

## What this leaves open

The input representation matters. If an acceptance table has identical rows, a promised constructor can find a common answer by testing at most $m-1$ entries of just one row. The $n(m-1)$ worst case above permits the entries to vary independently. A succinct verifier may expose further relations, and a program may use them. A lower bound against all polynomial-time constructors would need to account for every such use of the input.

These results do not settle P versus NP. They give tests for proposed proofs. Specify when choices are fixed, which observations and changes are permitted, what internal computation is charged, and whether the same method must work across all input lengths. Then check whether the desired uniform strategy is already hidden in the premises.

## Proof index

Each result links to its assumptions, controls and source files. The revisions link to the complete changes. A core audit enumerates individual Lean declarations. Where there is a second interface it connects to existing formalizations in other namespaces.

| Result and proof guide | Core audit | Other proof interface | Revision |
|---|---|---|---|
| [Early and late disclosure, budgets and path grades](../disclosure) | [Disclosure](../../DisclosureAudit.lean) | [Audit](../disclosure/Bridge.lean) | [008f20bb6d](https://github.com/godelclaw/MeTTapedia/commit/008f20bb6d8f42067db63622dcfe7e9bb80bb958) |
| [Sensor comparison under finite deadlines](../contingent) | [Contingent](../../ContingentAudit.lean) | — | [1fd06b5eca](https://github.com/godelclaw/MeTTapedia/commit/1fd06b5ecad7e9db6aa39d9dd35080f44f098c15) |
| [Preservation grades and sharp metric approximation](../graded) | [SensorGrade](../../SensorGradeAudit.lean) | [Audit](../graded/Bridge.lean) | [bbb75156cf](https://github.com/godelclaw/MeTTapedia/commit/bbb75156cfa6020a00776269d94b1376cb8efef5) |
| [Exact controller memory and clock constraints](../controllers) | [Controller](../../ControllerAudit.lean) | — | [cd77df9d8b](https://github.com/godelclaw/MeTTapedia/commit/cd77df9d8bfe2f47d02382368ddf4671fb8df24e) |
| [History and cost conditions for reusing a strategy](../policies) | [Policy](../../PolicyAudit.lean) | [Audit](../policies/Bridge.lean) | [4f8c2026cf](https://github.com/godelclaw/MeTTapedia/commit/4f8c2026cfd899e95c836966ded19a85018459f3) |
| [Reversible machines, consistency and weakness](../reversible) | [Reversible](../../ReversibleAudit.lean) | — | [f5010c90f0](https://github.com/godelclaw/MeTTapedia/commit/f5010c90f03437fbf0d9cb3db2c26824a5adf804) |
| [Resampled quadratic collisions and prediction costs](../resampling) | [Displacement](../../DisplacementAudit.lean), [Resampling](../../ResamplingAudit.lean) | — | [ce92176517](https://github.com/godelclaw/MeTTapedia/commit/ce92176517ab32c8e0dfcf2566da1dcff85f5d2b) |
| [Finite tests for one common coupling in v13](../couplings) | [JointTest](../../JointTestAudit.lean) | [Audit](../couplings/Bridge.lean) | [48798ab551](https://github.com/godelclaw/MeTTapedia/commit/48798ab5511bd56f2cc1e62a7b1ae450edc837ea) |
| [Parity witnesses and adaptive inspection prices](../inspections) | [ObservationLaw](../../ObservationLawAudit.lean) | [Audit](../inspections/Bridge.lean) | [8c805b8363](https://github.com/godelclaw/MeTTapedia/commit/8c805b8363fa004e8ef50ce7338e057487c9d68e) |
| [Certificate size and finding an agreeing pair](../certificates) | [LocalCertificate](../../LocalCertificateAudit.lean) | — | [9215c7b281](https://github.com/godelclaw/MeTTapedia/commit/9215c7b281b5a902ab7b0456e43d7149b46fc723) |
| [Equality in the parity certificate bound](../parity) | [ParityFace](../../ParityFaceAudit.lean) | — | [05f5c2ede4](https://github.com/godelclaw/MeTTapedia/commit/05f5c2ede4fb7439199b91efae52815634704491) |
| [Choosing masks at equal counts](../adaptive) | [MaskPrice](../../MaskPriceAudit.lean) | — | [04211804a8](https://github.com/godelclaw/MeTTapedia/commit/04211804a88004457b832914a418ccd9ff76c83f) |
| [Threshold for estimating the value of a fixed mask](../observation) | [MaskSignal](../../MaskSignalAudit.lean) | — | [7e661ce5e9](https://github.com/godelclaw/MeTTapedia/commit/7e661ce5e9388366470cb5b8c16a8f1b81003df3) |
| [Witness counts from short transcripts](../moments) | [CompletionMoment](../../CompletionMomentAudit.lean) | — | [c572786ab4](https://github.com/godelclaw/MeTTapedia/commit/c572786ab40318d34e3cdf485b91ef7cae4050e0) |
| [Sharp finite approximation from moment information](../approximation) | [MomentPrice](../../MomentPriceAudit.lean) | — | [a85d9a54cd](https://github.com/godelclaw/MeTTapedia/commit/a85d9a54cdb2cf692057f28743a748b53bc381e2) |
| [Realizing joint laws by limited inspections](../inspections-lift) | [InspectionLift](../../InspectionLiftAudit.lean) | — | [981c88f022](https://github.com/godelclaw/MeTTapedia/commit/981c88f02204c0287bf7cb6cd74551a9e991b31c) |
| [Matching counts and extremal reading costs](../realization) | [MomentLift](../../MomentLiftAudit.lean) | — | [869366b7e9](https://github.com/godelclaw/MeTTapedia/commit/869366b7e95746da98d5b25ad8312943a22f86c9) |
| [Choosing a successful verification order](../selection) | [SeedChoice](../../SeedChoiceAudit.lean) | — | [b4e7ae4569](https://github.com/godelclaw/MeTTapedia/commit/b4e7ae45696b0bf006bbc9c27191298e29f466b8) |
| [Guarantees from a shortlist of candidates](../shortlists) | [BlockChoice](../../BlockChoiceAudit.lean) | — | [e69d07e406](https://github.com/godelclaw/MeTTapedia/commit/e69d07e40696525882c3da07992cdd263785a3d0) |
| [Minimal lattice for interacting decisions](../interleaving) | [Interleaving](../../InterleavingAudit.lean) | — | [f565a839fc](https://github.com/godelclaw/MeTTapedia/commit/f565a839fc7ce79d1793f1d02f38b2785a9a1dc1) |
| [Sharp depth of three-outcome games](../public-depth) | [PublicDepth](../../PublicDepthAudit.lean) | — | [87739c812a](https://github.com/godelclaw/MeTTapedia/commit/87739c812a51a7d46bfacaa44f983709702a644f) |
| [Simultaneous optimal transport on trees](../tree-transport) | [TreeTransport](../../TreeTransportAudit.lean) | — | [8cf8645f55](https://github.com/godelclaw/MeTTapedia/commit/8cf8645f55468371c61e49d3052b27d8046e0c4a) |
| [Uniform witnesses and bounded test sizes](../uniform-transport) | [UniformTransport](../../UniformTransportAudit.lean) | — | [ab1e7109bd](https://github.com/godelclaw/MeTTapedia/commit/ab1e7109bd4e04f41d8f837074455c51336aa1ed) |
| [Three observations with large supporting sets](../forest-transport) | [ForestTransport](../../ForestTransportAudit.lean) | — | [722c17f532](https://github.com/godelclaw/MeTTapedia/commit/722c17f53232b310fb8ddbc6739d64ef44e315f9) |
| [Extreme pair observations](../paired-transport) | [PairedTransport](../../PairedTransportAudit.lean) | — | [d80564db19](https://github.com/godelclaw/MeTTapedia/commit/d80564db1929036dd2e161acf4ca2897680bf6ab) |
| [Exponential precision from three readings](../layer-transport) | [LayerTransport](../../LayerTransportAudit.lean) | — | [047a8b2f29](https://github.com/godelclaw/MeTTapedia/commit/047a8b2f29e9a0d4967444b549991e7022d9e09b) |
| [Stability and multiplicity](../atom-transport) | [AtomTransport](../../AtomTransportAudit.lean) | — | [121a6f37fc](https://github.com/godelclaw/MeTTapedia/commit/121a6f37fce154f249f4e1ef6f641976b8c8824d) |
| [Indispensable tests for general prices](../rational-transport) | [RationalTransport](../../RationalTransportAudit.lean) | — | [8ff483fd19](https://github.com/godelclaw/MeTTapedia/commit/8ff483fd19a31b9fc1fec9c13879e65e460121fe) |
| [The penalty for committing early](../commitment) | [Commitment](../../CommitmentAudit.lean) | — | [61564e29c8](https://github.com/godelclaw/MeTTapedia/commit/61564e29c872bcd1ddc019888dda7c5fe28c84fb) |
| [Agreement after deleting observations](../agreement-repair) | [AgreementRepair](../../AgreementRepairAudit.lean) | — | [3604fe54ef](https://github.com/godelclaw/MeTTapedia/commit/3604fe54ef22fe98db60708085d5b9b2b600bf10) |
| [Maximal agreements and exact revisions](../diagonal-repair) | [DiagonalRepair](../../DiagonalRepairAudit.lean) | — | [d0e7791a4e](https://github.com/godelclaw/MeTTapedia/commit/d0e7791a4e5de3461fa48a74b40256c350e80c5c) |
| [Static error versus an entire legal path](../path-repair) | [PathRepair](../../PathRepairAudit.lean) | — | [6eb9aa41b2](https://github.com/godelclaw/MeTTapedia/commit/6eb9aa41b29f20cfe670cfafa839fd23fb1378ab) |
| [Simultaneous edits versus temporary error](../batch-repair) | [BatchRepair](../../BatchRepairAudit.lean) | — | [73c58aa246](https://github.com/godelclaw/MeTTapedia/commit/73c58aa24605999eb44cd162fe1a219920b34dc1) |
| [Recovering from arbitrary legal checkpoints](../connected-repair) | [ConnectedRepair](../../ConnectedRepairAudit.lean) | — | [c641c813b3](https://github.com/godelclaw/MeTTapedia/commit/c641c813b30300384e875349bf4974e15ae851b2) |
| [Choosing an observer at a prescribed grade](../hierarchical-choice) | [HierarchicalChoice](../../HierarchicalChoiceAudit.lean) | [Audit](../hierarchical-choice/Bridge.lean) | [f5ad4fec71](https://github.com/godelclaw/MeTTapedia/commit/f5ad4fec718879e67d1304ba5ac8c34cde1d7d0f) |
| [The output test for clocked machines](../halt) | — | [Audit](../halt/Bridge.lean) | [2d609114aa](https://github.com/godelclaw/MeTTapedia/commit/2d609114aac0b9f0719e058c8a60900a6517dc3e) |
| [Random tables with local success and global failure](../random-choice) | [RandomChoice](../../RandomChoiceAudit.lean) | — | [7eb5bc98ce](https://github.com/godelclaw/MeTTapedia/commit/7eb5bc98cee65b52fd190b3008ea205655a63683) |

## Reproducing the results

[The combined audit](audit.py) checks 2,734 distinct declarations from the 37 core audits and seven interface audits in one Lean environment. It checks the axiom lists of the indexed exports, including definitions. From the Lean project with the pinned dependencies available, run

```sh
index=../../tools/witness-rigidity/compatible/construction/audit.py
lake build $(python3 -B "$index" --targets)
lake env python3 -B "$index"
```

For a shorter reading route with a fresh kernel replay of two central results, run

```sh
lake build Mettapedia.Cybernetics.DistinctionCalculus.GradedQueries \
  Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceScales \
  Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceSelector \
  Mettapedia.Computability.HaltTransport
lake env python3 -B ../../tools/witness-rigidity/replay.py HierarchicalChoiceAudit SeedChoiceAudit
lake env lean ../../tools/witness-rigidity/compatible/hierarchical-choice/Bridge.lean
lake env lean ../../tools/witness-rigidity/compatible/halt/Bridge.lean
python3 -B ../../tools/witness-rigidity/compatible/hierarchical-choice/checks.py
python3 -B ../../tools/witness-rigidity/compatible/selection/checks.py
```

[The replay tool](../../replay.py) recompiles the specified core modules and dependencies in isolation, checks the axiom reports and uses the fresh kernel checker. The separate interface files are ordinary Lean audits. The finite enumerations use independent representations of the examples and test the interpretations of the statements.
