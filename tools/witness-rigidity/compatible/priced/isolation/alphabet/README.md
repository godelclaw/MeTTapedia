# Three labels and the cost of ambiguity

Allow an arbitrary predicate of the input for each witness label. How few labels support randomized selection using a bounded number of probes? The answer is **three** for the gap below, with a fixed filter list and one permanent witness. The same question with [signed conjunctions as predicates](../banks/README.md#lower-bounds-with-a-fixed-filter-list) requires a superquadratic number.

For a graph on $v$ vertices, a word marks the vertices carrying ones. A marked edge has both ends marked. Independent words have no marked edges. A word is allowed if at most $3v/8$ edges are marked. Use the same simple sparse bipartite hosts as in the [sampling example](../sampling/README.md). The numerical inputs for the lower bound are maximum degree 100 and at least $99v$ directed arcs, counting both directions. The sampler uses only the upper bound $100v$ on the number of arcs and the existence of an edge.

A fixed list must isolate one label on every nonempty subset of labels. A successful answer is a list index containing exactly one label satisfying its predicate on the word. The permanent label $d$ is always present and is alone on independent words. Every successful index containing $d$ certifies that the word is allowed. Call these indices positive and the others negative. On the gray region both signs can succeed.

[AlphabetMinimum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AlphabetMinimum.lean) proves the exact equivalence for any real budget $u\ge300$ with $2400u<393v$. A feasible scheme with at most $b$ labels exists if and only if $3\le b$. It must have error at most $1/3$ on each word, with expected access cost at most $u$ on **each** word. We count the distinct input sites inspected. The upper construction uses nonadaptive samples. The lower bound even allows a distribution over arbitrary functions with a certificate for the answer at each word. The certificates can be all sites visited on an adaptive path. The predicate evaluation cost and the work of generating the list are outside this model.

## Why three suffice

Use the following labels.

| Label | Predicate |
|---|---|
| $d$ | Always true |
| $y$ | Some edge is marked |
| $z$ | More than $3v/8$ edges are marked |

The three filters are $\{d,z\}$, $\{y\}$, $\{z\}$. They work on all seven nonempty subsets. The first is the only possible answer at zero. Sample 150 independent uniform directed arcs with replacement, reading at most 300 sites. On seeing a marked arc answer $\{y\}$, otherwise answer $\{d,z\}$. On an independent word the first filter succeeds. On a gray word either choice works. Beyond the gap the failure probability is at most $(397/400)^{150}<1/3$.

See [AlphabetThree](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AlphabetThree.lean), [AlphabetSampler](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AlphabetSampler.lean) and [AlphabetUpper](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AlphabetUpper.lean). The third predicate cannot be a subcube under the lower-bound assumptions for $v\ge3$. It holds on the all-ones word and on every word obtained from it by clearing one coordinate. This would force the subcube to include the blank word. The construction is at the level of abstract witness relations. It carries no guarantee about representing these predicates with a single occurrence of each varying input bit.

## Why two force linear access

Call a word pure if every successful index there is positive. Call it mixed if both signs occur. Choose a maximal pure support $S$ starting from the fact that the blank word is pure. Some answer succeeds at $S$ by reliability. Thus $S$ is allowed. Its complement $Z$ is large, with $393v\le800|Z|$, by the [partial cover inequality](../sampling/README.md). Marking any additional nonempty subset of $Z$ leaves the pure class.

For each site $i$ let $\pi_i$ be the chance of inspecting $i$ at this one base word. If two words have disjoint sets of successful answers, a run from the first must inspect the difference set with probability at least $1/3$. Otherwise with positive probability the same seed succeeds twice and sees identical observations. Consequently every nonempty $V\subseteq Z$ with $\sum_{i\in V}\pi_i<1/3$ gives a **mixed** word $S\cup V$. It even shares a successful positive index with $S$.

With at most two labels no mixed word exists. At a mixed word a negative answer would require a second label $y$. A positive answer there must exclude $y$. At a word beyond the gap that positive index must fail, so it must contain a third label. Thus every site in $Z$ costs probability at least $1/3$, giving expected cost at least $393v/2400$ on this one input. No monotonicity of the predicates is used. See [AlphabetReads](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AlphabetReads.lean), [AlphabetPure](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AlphabetPure.lean), [AlphabetBoundary](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AlphabetBoundary.lean) and [AlphabetTwo](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AlphabetTwo.lean).

The same lower bound holds with any number of labels whenever successful signs are unambiguous on every input. More generally, if $T$ is the expected cost at the base, at most $3T$ of the immediate upward neighbors are unmixed. For each integer $r>0$, let $L$ be the sites in $Z$ with $3r\pi_i<1$. Then
$$
|L|\ge |Z|-3rT,\qquad
\#\{\text{mixed words}\}\ge\binom{|L|}{r}.
$$
Every nonempty subset of $L$ of size at most $r$ works simultaneously at the same base. This gives exponentially many mixed words for constant $T$ by taking a sufficiently small positive linear $r$. It counts words, which can have identical successful answer sets. See [AlphabetExtensions](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AlphabetExtensions.lean).

The pair argument is related to [Aaronson's randomized certificates](https://www.scottaaronson.com/papers/qcc.pdf#page=2) and the difference-set constraints of [fractional certificate complexity](https://eccc.weizmann.ac.il/report/2022/143/revision/2/download/#page=14). Here the task is relational. A maximal pure input forces explicit overlap on its extensions, and the number of available witness labels controls whether such overlap is possible.

## Two changes that invalidate the threshold

1. **Allow the dummy to disappear.** Use two predicates, “allowed” and “some edge is marked”, with singleton filters. The same sampler works. No label persists from zero to every word. See [AlphabetVariable](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AlphabetVariable.lean).
2. **Charge only the blank run.** Use $d,z$ as above with filters $\{d,z\}$ and $\{z\}$. If sampling sees no marked arc, return the first filter. On seeing one, read the whole input, compute whether $z$ is present, and answer exactly. The blank word always costs at most 300 sites. The linear lower bound still applies somewhere else. See [AlphabetRescan](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AlphabetRescan.lean).

## Verification

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AlphabetMinimum
lake env python3 -B ../../tools/witness-rigidity/replay.py AlphabetMinimumAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/alphabet/check.py
~~~

The independent control checks 1,024 two-label systems and 3,329 maximal inputs on a small bipartite graph. It checks the three-label sampler and both changes across all 10,201 pairs of side weights on the complete bipartite graph with two sides of size 100. It also checks 480 extensions under skewed site probabilities.
