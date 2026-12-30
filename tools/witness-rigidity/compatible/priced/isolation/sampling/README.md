# Bounded error changes the cost of selecting an isolating index

For every sufficiently large even $v$, there is a family of always satisfiable ordinary formulas and **one fixed list** with these properties.

* The list works on every satisfiable formula of the physical format, including those outside the family.
* On every member of the family, a randomized selector succeeds with probability at least $2/3$ after at most **300 nonadaptive physical bit probes**, with no repeats.
* Every deterministic selector correct on the whole family must probe at least **$393v/800$ distinct physical bits** on one specified input, even with adaptive queries, arbitrary computation and arbitrary state reuse.

The parameter $v$ counts varying payload bits. The prefix uses $5+408v$ slots and $\lceil\log_2(v+4)\rceil+1$ bits per slot. There are $v$ assignment bits. The randomized guarantee is pointwise over inputs to this restricted family. No bound is claimed on other descriptions, and no single choice of the random seed has to work on all inputs.

## Why the same list works

Fix a simple bipartite graph $G$ on $v$ vertices of degree at most 100. Count both orientations of each edge in its arc set $D$. An input $x$ and a witness $y$ are vertex subsets. Write $e(x)$ for the number of **undirected** edges inside $x$. Call $x$ allowed when $e(x)\le 3v/8$. Use the following relation.
$$
R(x,y)\quad\Longleftrightarrow\quad
y=\varnothing\quad\text{or}\quad (e(y)>0\ \land\ y\subseteq x).
$$
A disjunction over arcs tests $e(y)>0$. The inclusion test uses one guard $\neg y_i\lor x_i$ at each vertex. The formula has one occurrence of each varying input bit. Assignment variables may recur. All inputs have the blank witness, and it is the only witness on independent inputs.

Use a distinguished column containing the blank witness and all forbidden masks. This column succeeds exactly on the allowed inputs. Indeed every subset of an allowed input is allowed. A forbidden input supplies a second witness, itself. Add one singleton column per directed arc containing its endpoint mask. This column succeeds exactly when both endpoints are active.

To cover the whole physical language, apply the [fixed isolation list theorem](../README.md) to the nonblank part of each described solution set and erase the blank from the resulting filters. If the blank is the only solution, the distinguished column works by itself. With $B$ physical bits, the total number of columns is
$$
|D|+(v+2)8(B+1)+1 .
$$
Each column other than the distinguished one excludes the blank. Thus **every** successful index on an independent input is distinguished and **no** successful index on a forbidden input is distinguished. The list may depend on the graph. The particular input word and random draws are chosen later.

## Exact error and physical cost

Sample $k$ arcs independently and uniformly with replacement. Output the singleton for the first sampled edge inside $x$, or the distinguished column if there is no hit. A hit always succeeds. On every allowed input even a miss succeeds. On forbidden inputs the error probability is exactly
$$
\left(1-\frac{2e(x)}{|D|}\right)^k
\le \left(\frac{397}{400}\right)^k,
$$
since $|D|\le 100v$. At $k=150$ this is below $1/3$. The choice of index is a function of at most $2k$ endpoint bits. Sampling local violations is a standard device in [bounded-degree property testing](https://www.cs.princeton.edu/courses/archive/spr04/cos598B/bib/GoldreichR-boundedG.pdf#page=1). Here the graph is fixed, the oracle is a physical formula, and even in the gap the selector must output an isolating index.

Two general facts transfer these costs through any bit wiring, allowing constants, complements, duplicates and missing variables.

1. [ProbeProjectionBatch](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeProjectionBatch.lean) proves that a function of the source is implementable with $k$ nonadaptive physical reads exactly when it is constant on fibers of the wiring and determined by at most $k$ source bits. A single address suffices for each visible bit of a determining set. Invisible bits can be completed arbitrarily.
2. [ProbeProjectionCertificate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeProjectionCertificate.lean) characterizes the least number of distinct physical bits read on one chosen input among all trees correct on the image. It equals the smallest size of a source set on which agreement makes a single common answer valid. This assumes every input in the image has an answer. One direction uses deterministic replay. In the other direction, read the certificate first and, if necessary, the remaining physical word.

These are nonuniform statements about information access with unlimited local computation.

## Exact deterministic cost on the blank input

A set $U$ is a certificate at $x=\varnothing$ exactly when the subgraph induced by the vertices outside $U$ has at most $3v/8$ edges. In one direction the complement is the largest possible input after reading only zeros in $U$. In the other direction every smaller completion is also allowed. This identifies the optimum with a partial vertex cover.

At most $200|U|$ directed arcs touch $U$. So
$$
4|D|\le 3v+800|U|.
$$
The hosts used here have $|D|\ge99v$, yielding the stated lower bound. On a balanced bipartition it suffices to query one side except for $\lfloor 3v/800\rfloor$ of its vertices. For a 100-regular balanced graph these two bounds coincide after rounding, giving $v/2-\lfloor 3v/800\rfloor$.

The [adaptive advice bound](../observations/README.md#randomness-and-advice) requires that each fixed choice avoid forbidden outputs on the stated successes. A frozen sampler can miss every active edge of a forbidden input. It then returns an incorrect index. This is precisely where that assumption can fail.

## Proof map and controls

[ArcSampleMasks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArcSampleMasks.lean) and [ArcSampleColumns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArcSampleColumns.lean) prove correctness and universal list validity. [ArcSampleFormula](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArcSampleFormula.lean) builds the ordinary formula. [ArcSampleProbe](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArcSampleProbe.lean), [ArcSampleRate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArcSampleRate.lean) and [ArcSampleAccess](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArcSampleAccess.lean) prove the sampling rule, exact count and physical implementation. [ArcSampleCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArcSampleCover.lean) gives the deterministic equivalence. [ArcSampleBoth](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArcSampleBoth.lean) combines the results, and [ArcSampleLarge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArcSampleLarge.lean) supplies all large even dimensions.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArcSampleLarge
lake env python3 -B ../../tools/witness-rigidity/replay.py ArcSampleLargeAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/sampling/check.py
~~~

The independent control enumerates every nonempty simple graph on four and five vertices. It checks 911,872 two-sample trials, 33,744 candidate certificates and 17,584 pairs of three-bit wirings and functions. It also checks the rounding formula across 400 sizes. The small graphs test the exact error and certificate characterizations, independent of the existence theorem for large dense hosts.
