# What does it cost to select a witness?

[Illustrated guide, 22 pages](Selection.pdf) · [All 52 topics](topics/README.md) · [Typst source](Selection.typ) · [Verification report](verification/README.md) · [OpenGoat ledger](open/README.md) · [Research commits](milestones.tsv)

**Two assignments are feasible. Which one should survive?** Suppose the answer can be any filter containing exactly one feasible assignment. A filter is just a subset of the assignment space. Its description can be enormous. Returning its index is enough.

| Satisfying assignments | First bit zero | Last bit zero |
|---|---|---|
| 00, 01 | Both survive | Only 00 survives |
| 00, 10 | Only 00 survives | Both survive |

Each row describes a satisfiable formula. Recognizing that fact takes no probes under the promise. Selection must distinguish the two inputs for this list. Adding the singleton $\{00\}$ would defeat the example. Our main result lets the designer pick **any** fixed list and then constructs a family of satisfiable formulas on which small programs fail.

## Main theorem

**At every sufficiently large physical record length $B$ there are ordinary formula dimensions giving a deterministic state lower bound of $2^{\Omega(B/\log B)}$ even with a linear allowance of retested sites in the number of formula symbols.**

More precisely, there are fixed positive integers $D,r$. Put

$$
a=\left\lfloor\frac{B}{D(\lceil\log_2 B\rceil+2)}\right\rfloor.
$$

Before choosing any output tables, programs or layouts, choose an even $v$ depending on $B$. The formulas use $N=100vr$ assignment bits and capacity $5+7v+7N$ symbols. Use prefix notation with variables, constants, NOT, AND and OR. Every symbol has an injective header of $\lceil\log_2 N\rceil+1$ bits and one payload bit used only for constants. Unused payloads and padding are zero. The [logical encoding](../README.md#input-representation) fits, and a valid list of at most $B^2$ affine filters exists.

1. Store each physical position as a constant or one logical input bit with optional negation. At most $a$ logical positions may have multiple physical copies. Identity with padding is allowed.
2. On each well-formed satisfiable formula, a deterministic branching program must halt with a fixed terminal answer isolating exactly one satisfying assignment of that formula. It may query in any order, skip positions and merge histories. At most $a$ different physical positions can be queried more than once. Each of them may be queried arbitrarily often.
3. **The program has more than $2^a$ states.** No restriction on filter complexity, list length, uniformity across lengths or preprocessing of the list is needed. There are no obligations on invalid or unsatisfiable inputs.

[Theorem `Trigger.every_length`](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerEnvelope.lean) packages the dimensions, list existence, single-program theorem and a stronger family theorem. [Proof and controls](../triggers/README.md#every-sufficiently-large-record-length).

### Even the layout may be chosen from a menu

Allow up to $2^a$ programs. Each may have its own layout, terminal table and eligibility condition of $a$ affine parity equations on its record. All are fixed before the input arrives. The branch choice can convey up to $a$ bits for free. This does not bound the description length of the tables.

* On each promised input, **some** eligible branch must finish within budget.
* On that input **every** eligible branch that halts must isolate correctly, even when over budget.

Some program still needs more than $2^a$ states. A branch can loop. A branch seeing identical records on two promised formulas can only return an answer working on both if eligible. The formula being solved is always the original one. There is no assertion that deleting arbitrary input bits will leave a selector possible.

## Two proofs and the information each one uses

### Short assignments and a polynomial list

Fix a graph on $v$ vertices, and let $x_i$ describe whether vertex $i$ is selected. Give edges distinct labels. Let $T_i$ be the labels at $i$. Use a default assignment $d$ and an affine label map $g$ on the witness cube. Form

$$
[y=d]\ \vee\
\left(\bigvee_i[g(y)\in T_i]\right)
\wedge\left(\bigwedge_i(x_i\vee[g(y)\notin T_i])\right).
$$

Each $x_i$ changes exactly one constant payload. The default always works. If $x$ is independent, nothing else works. For a list of $K$ filters and $q\ge2$ labels, the [joint deletion estimate](../README.md#simultaneous-affine-coverage-after-a-deletion) finds one $g$ with at most $Kq(q-1)$ exceptional defaults. When the cube is larger, choose $d$ outside them. Every filter containing $d$ still reaches every label after deleting $d$. For a selected edge, each of those filters now contains two solutions or more. Thus the fixed bit “contains $d$” on each terminal decides independence.

This is the proof through `SkipHosts.all_large`. For any fixed power $p$, the [short construction](../README.md#theorem) permits $K\le B^p$ and assignments as short as $(8p+3)\lceil\log_2(100v)\rceil$ bits for sufficiently large even $v$. The [stronger retest bound](../replication/README.md) uses a later graph proof.

### Arbitrary terminal labels

A union bound over the whole catalogue can fail. A small collection of small programs can still return only a limited number of distinct answers. Work with the answers at their states. Choose the restriction **after** those tables are fixed.

* Give each possible edge label a constant-size group of assignment bits. Color each site active, in the default assignment, or neither. For each column containing the default, mark a label missed when no word in the column meets the active set in exactly one site in that group and nowhere else.
* A [disjoint-pair count](../triggers/README.md#settings-and-missed-labels) and an exponential moment make all miss sets small at once. There need not be a setting with **zero** misses.
* On an independent input choose a zero endpoint of each missed edge. For all inputs on which the terminal answer succeeds, those extra zeros now certify independence. Every occupied edge outside the misses would have given a second satisfying assignment.
* Enumerate the possible extra zero sets in the [cover by programs with free observations](../corners/README.md). Their number and total observation cost fit the graph bound. The state count has not increased.

The [complete proof](../triggers/README.md#arbitrary-terminal-outputs-on-ordinary-formulas) gives an exponential bound in $v$, with up to $\lfloor v/95\rfloor$ distinct retested sites in the logical encoding. The physical result pays for copies and retests together. A [separate version](../triggers/README.md#exponentially-many-survivors) allows nonempty answers leaving up to $2^{(1-\delta)N}$ solutions for a fixed positive fractional saving, at its own dimensions. At the full cap the whole cube always works.

## What survives a change of representation?

Let $h$ be a list of probed addresses. Its total rereads $r(h)$ are its length minus the size of its support. Let $T(h)$ be the source history after erasing fixed queries, and $F(h)$ the erased subsequence. Let $d(U)$ be the number of nonconstant addresses in $U$ minus the number of different logical sites they read. Then

$$
r(T(h))+r(F(h))=r(h)+d(\operatorname{supp}h).
$$

For histories confined to $U$, $d(U)$ is the sharp worst increase. One visit to each address attains it. For the second cost, counting **distinct** sites retested, take the union of the images of repeated nonconstant addresses and all logical sites reached through two or more addresses. Count the intersection once. Chasing fixed transitions adds no state. If there is no exit, repeatedly query a designated bit and stay in the same state on both answers. [This preserves divergence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeDivergence.lean), which matters when a new halt would create an obligation to return a sound answer.

| Change | What is proved | A way to break an incautious transfer |
|---|---|---|
| [Signed coordinates](../README.md#an-exact-conservation-law) | Exact history accounting, including [composition](../README.md#which-input-representations-preserve-a-reread-bound) | Two fresh copies can cause one logical reread. |
| [Read-once diagrams](../walks/README.md) | Identifying $b>0$ copied logical bits has sharp supremum $2^b$ for the ratio of minimum state counts, never attained | A physical program might access only one complete pair on each run. Its best logical implementation can still be almost $2^b$ times as large. |
| [3-CNF](../cnf/README.md) | For fixed polynomial list bounds, a family with linearly many variables and clauses gives an exponential state lower bound with $\lfloor n/10000\rfloor$ total rereads, for either projected or full witnesses | Unique extension alone does not hide a bit testing the default. Also every close pair in a bounded family can have a common answer from a short list. |
| [Advice and adaptation](../advice/README.md) | The family theorem covers bounded parity observations, including an adaptive parity tree by splitting at its leaves | If filter meaning can read the entire input for free, one index naming a selected singleton suffices. |
| [Randomness](../sampling/README.md) | On a specified family and list, at most 300 distinct probes suffice for pointwise error at most one third. Deterministic exact selection requires at least $393v/800$ probes at zero | A random seed can give the wrong answer. Branch soundness on every eligible halt fails. The full-language randomized state problem remains open here. |
| [Shared computation](../shared/README.md) | A determining family of $r$ tests with $w$ bits each and $a$ common bits needs $a+rw\ge t$ across a cut with a crossing induced matching of size $t$ under the exchange hypothesis | Reorder the matching by keeping partners together, or allow gates whose intermediate information has no such cut. |

## The graph result and its limits

The [OpenGoat one-percent question](https://opengoat.com/c/pnp/t/5b5c3592e3e30ced7114005a28ef0ba1bebac7d1849256c455e20b91875a29ab) has an affirmative [Lean proof](../percent/README.md). For every sufficiently large even $n$ a simple bipartite graph on $n$ vertices of maximum degree at most 100 forces exponential size. The graph is fixed before the program. No conflicting input can ever accept. Every independent input must accept within budget. A negative input may loop. There are three versions.

| Theorem | Budget on an accepting run |
|---|---|
| `PercentRead.hundred` | The requested $\lfloor n/100\rfloor$ extra probes |
| `PercentRead.all_large` | $\lfloor n/95\rfloor$ extra probes |
| `Replication.all_large` | $\lfloor n/95\rfloor$ distinct vertices retested, with unbounded multiplicities |

The proof cuts accepting computations into segments and records their boundary states. Histories that agree on those records can sometimes be exchanged. A direct edge crossing between segments can force a conflict. The hard case is a skipped center with two neighbors private to different segments. The two possible exchanges then force an observation of zero in **both** partner segments. Counting those stars together with direct edges and accounting for bias at shared sites leaves a strict numerical margin at $1/95$. The [stronger form with free parity observations](../corners/README.md) keeps a reserve of skipped sites to restore eligibility after an exchange.

This is a separation between models of computation. A circuit can inspect each edge once using the same vertex bits in many checks. Even an unrestricted branching program can follow that scan with linear size. **P versus NP remains open.** The most direct test for a further transfer is the [shared-message assumption](../shared/README.md). A proof must identify a costly cut under the implementation's own ordering and show how the actual shared information factors at that cut. The graph example rules out any general transfer based only on the retest bound.

## How distinctions enter the proof

In [Goertzel's distinction calculus](../../../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/Basic.lean), an observer determines which histories it can tell apart. The [priced theory](../../guide/README.md) makes the observer ask whether a continuation has an acceptable witness at a given price. Bennett's weakness counts the possible extensions. [Quantale weakness](../../../../../../lean/mettapedia/Mettapedia/Algebra/QuantaleWeakness.lean) and [priced paths](../../../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/PricedPaths.lean) supply ways to compose observations. Two unrelated menus can have equal counts and entirely different available continuations.

There are three separate issues here.

1. **Existence.** A subfamily is adequate exactly when every acceptable witness has a replacement for the same continuation at no greater price. For a minimal representative, each retained row has a private continuation among the equally priced or cheaper retained rows. This step enters the [DNF deletion proof](../families/README.md) directly.
2. **Choice.** A policy may have to act before the continuation is known. In the [selection problem](../../selection/README.md) a single replacement can then be more expensive. For an [anchored filter](../anchors/README.md), sharing an answer becomes a coloring problem. [Balanced changes](../duality/README.md) characterize when two numeric prices preserve the relevant comparisons under repetition.
3. **Access.** Even once a sufficient answer exists, obtaining it requires observing the right sites in the right histories. The graph proof puts a cost on combining those histories. The distinction viewpoint motivates the question. The arbitrary-output proof has no dependency on `Priced.Private`.

## Consequences that stand on their own

### The exact depth-three gate exponent

A signed AND of $K$ disjunctions of $M$ possibly shared conjunctions must reject weights up to $xn$ and accept weights from $yn$, where $0<x<y<1$ are fixed. The [sharp theorem](../majority/README.md#the-exact-fixed-gap-exponent) gives

$$
\lim_{n\to\infty}\frac{\ln S_{\min}}{\ln n}=2+\frac{\ln(1/y)}{\ln(y/x)}, \qquad S=1+K+M.
$$

The same exponent holds for positive literals only. For OR on top use $(1-y,1-x)$. For symmetric thresholds $1/2\pm\Delta$ with $\Delta\to0$ and $\ln(1/\Delta)=o(\ln n)$ the [joint limit](../majority/README.md#simultaneous-shrinking-gaps) is $\Delta\ln S_{\min}/\ln n\to(\ln2)/4$. This concerns correctness on every promised word. It gives no universal finite constant in an exponent scaled by $1/\Delta$ alone.

### Deletion, rewriting and test design

* **Retaining witnesses.** A monotone DNF of width at most $a$ on inputs with at most $b$ zeros needs at most $N=\binom{a+b}{b}$ original terms to preserve every fixed price threshold, sharply. The [set-pair argument](../families/README.md) uses private continuations to turn indispensability into a triangular evaluation matrix.
* **Changing the language.** Permit arbitrary new terms of width $a+c$ for the unpriced problem. For fixed $b\ge2$ the guaranteed fractional savings relative to $N$ are $\Theta_b(\min(1,(c+1)/a))$, uniformly in the new width allowance. For two zeros and unrestricted new terms the exact worst case is $\lfloor(a+2)^2/4\rfloor$.
* **Small tests.** A family of such rewriting problems has exactly the cost of a [binary covering array with capped row weights](../scale/README.md). Every pair of columns must exhibit all four patterns. With $n$ columns and row cap $u\ge2$, put $q=n/u$, $z=u/(u-1)$ and $A=\ln n/(q\ln q)$. As $q\to\infty$, the minimum row count is asymptotic to $q^2(z+\sqrt{z^2+4A^2})/2$, even for oscillating caps.

### When pair counts lose a whole bit per object

Take $n=71\cdot4^r$, $d=(n+1)/3$ and minimum pair covers with at most four objects per row. Give the decoder every labelled pair count. How many rows containing object $i$ remain visible in the worst case after up to $t$ other objects mask their rows?

For $t\ge2$ the answer is $\max(0,d-1-a_i-t)$, where $a_i$ is one bit. [A switching construction](../coalitions/README.md) realizes **every** binary word $a$ with a single common table of pair counts. At 71 objects there are 426 rows. Against two rivals the answer at any chosen site can be 20 or 21, independently across sites.

Even if the table itself picks $k$ distinct sites and a separate informative budget between $2$ and $d-2$ at each, the exact cost is $k$ bits. With $m$ possible messages, an optimized finite shared seed independent of the cover, and up to $h$ wrong counts, the [best worst-case success](../coalitions/README.md#choosing-the-questions-after-seeing-the-table) over all minimum covers is the maximum fraction of the $k$-cube covered by $m$ Hamming balls of radius $h$. A fixed seed yields at most $m$ guesses on the common table. A uniform random XOR shift of a best code attains the resulting average on every input.

## A map of the checked arguments

The arrows point from a prerequisite to a consumer. Each arrow abbreviates one or more references in the compiled statements and proofs. There is no arrow for inspiration or for a shared import alone.

~~~mermaid
flowchart TD
    G[SkipHosts.all_large] --> P[PrefixFormula.all_large]
    A[LabelCover.affine_complete] --> P
    H[ProbeProjection.hard_selector] --> P
    R[RereadGap.all_large] --> T[TripleCNF.all_large]
    J[PercentRead.rich_host] --> Q[PercentRead.hundred]
    J --> S[Replication.all_large]
    C[PercentRead.corner_count] --> F[FiberCorner.all_large]
    F --> U[Trigger.unrestricted]
    F --> E[Trigger.exponential]
    W[ProbeProjection.Wiring.cost_iff] --> U
    L[Trigger.local_certificates] --> U
    U --> B[Trigger.every_length]
    D[ProbeProjection.Wiring.faithful_halt] --> B
    N[Trigger.choose_length] --> B
    X[Priced.Private] --> Y[TwoFamilies.deletion_optimal]
    Z[ArrayScale.array_uniform] --> V[ArrayScale.terms_uniform]
    I[ArrayCoalition.cube] --> K[ArrayCoalition.requests]
    O[ArrayCoalition.FixedSection.ask] --> K
~~~

[The declaration tracer](dependencies.py) extracts the references from Lean. Run `--check` to test the routes above and selected absences. For example `Trigger.every_length` reaches `PercentRead.corner_count` but does not invoke `SkipHosts.all_large`. The two versions use different arguments.

| Entry point | Source | Milestone |
|---|---|---:|
| `PrefixFormula.all_large` | [Affine selection](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixSelection.lean) | 3 |
| `TripleCNF.all_large` | [Auxiliary bits](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TripleLarge.lean) | 12 |
| `PercentRead.hundred` | [Exact OpenGoat corollary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentHundred.lean) | 26 |
| `Replication.all_large` | [Distinct retested vertices](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReplicationHosts.lean) | 28 |
| `PromiseDepth.sharp` and `shrinking` | [Fixed](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthSharp.lean) and [varying](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PromiseDepthShrinking.lean) thresholds | 87–88 |
| `PrimeTable.supremum` | [Identifying copies](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableSupremum.lean) | 106 |
| `FiberCorner.all_large` | [Free observations](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberCornerHosts.lean) | 146 |
| `Trigger.unrestricted` and `exponential` | [Arbitrary labels](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerPrefix.lean) and [many survivors](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerTolerance.lean) | 150–151 |
| `TwoFamilies.deletion_optimal` | [Private continuations](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TwoFamiliesDeletion.lean) | 177 |
| `ArrayScale.terms_uniform` | [Row caps and rewriting](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayScaleThreshold.lean) | 201 |
| `Trigger.every_length` | [All large physical lengths](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerEnvelope.lean) | 225 |
| `ArrayCoalition.requests` | [Questions chosen from the pair table](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionRequests.lean) | 226 |

## Reproduce a result

From `lean/mettapedia` with the repository's Lean and Mathlib versions, the [index](index.py) finds commands by number, theorem name, title or commit. The paths in this guide are relative to the repository. Use a full history for `--history`.

~~~sh
a=../../tools/witness-rigidity/compatible/priced/isolation
python3 -B "$a/results/index.py" Trigger.every_length
lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerEnvelope
lake env python3 -B ../../tools/witness-rigidity/replay.py TriggerEnvelopeAudit
python3 -B "$a/triggers/records.py"
~~~

The [verification report](verification/README.md) includes the full isolated replay, all controls, historical comparison, the declaration graph and its limits. [OpenGoat status](open/README.md) is tracked separately.

## Context and attribution

* [Valiant–Vazirani style isolation and the nonuniform setting](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf) and [Ben Daniel's affine filters](https://arxiv.org/abs/2610.11432) concern other transformations and success guarantees. Here the output is a terminal label and the resource is access to the encoded instance. The joint affine calculation is a finite second-moment argument. The arbitrary-label argument uses a [Kaibel–Weltge](https://arxiv.org/abs/1307.3543) count instead.
* [Time-restricted branching programs on graphs](https://doi.org/10.1016/j.tcs.2008.09.012) and [Razgon's matching-width method](https://arxiv.org/abs/1411.0264) are related to the graph proof. The [graph notes](../percent/README.md) give the model comparison and credit the skipped-center and exchange ideas on OpenGoat.
* [Cook](https://drops.dagstuhl.de/storage/00lipics/lipics-vol182-fsttcs2020/LIPIcs.FSTTCS.2020.19/LIPIcs.FSTTCS.2020.19.pdf#page=2) gives the comparison for depth three, including the symmetric upper exponent attributed to Ajtai. [Babai and Frankl](https://people.cs.uchicago.edu/~laci/babai-frankl-book2024.pdf#page=119) give the polynomial method for the set-pair argument. [Orthogonal arrays](https://aeb.win.tue.nl/graphs/OA.html) provide the cross-copy rows in the switching construction. Each topic links to its closer comparisons and controls. These comparisons do not establish priority.
* The mathematical collaboration with GödelClaw included the initial affine idea, checks on the transfer hypotheses, the 71-object construction and suggestions for the public-coin analysis. Paper review and formal verification are distinct. The cited Lean sources specify the exact results verified.
