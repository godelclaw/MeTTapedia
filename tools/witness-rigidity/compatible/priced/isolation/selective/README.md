# How validity extends the selector bound

Write $M=2^n$ for the number of possible assignments, $K$ for the number of fixed filters and $q$ for the number of minimal violations to be encoded. For arbitrary lists the [directed witness criterion](../blocks/README.md) is sharp at $Kq<M$. A **valid** list can support this transfer even when $Kq>M$. The gain comes from how many large filters validity forces into the list.

## Finite statement

Use integers $q\ge16$, $M\ge32$ and $2Kq\le 3M$. Suppose every nonempty set of at most $a$ points has a singleton intersection with some filter. Choose nonnegative integers $u,r$ with
$$
4u\le a,\qquad 16u\,2^r\le M.
$$
If
$$
6Kq < 6M+ruq
$$
then some assignment $d$ admits a [four-piece labeling with bounded edits](../post/README.md#beyond-unit-charge) realizing every name in every filter through $d$ away from $d$. This allows almost $ru/6$ more filters, subject to the other inequalities. The construction can depend on the list.

For $b$ prefix slots choose $h,t$ with
$$
1+t\big(4+10n+h(2+3\cdot2^h)\big)\le b.
$$
Validity of a list, or the existence of a selector on all well-formed satisfiable inputs, gives the hypothesis with $a=th$. The size bound for the directed encoding must also fit in $b$. These are two separate uses of the same input format.

In particular, take $q=50v$ and $b\ge\mathrm{editCapacity}(v,n)$. For all sufficiently large even $v$, the hypotheses above imply the deterministic state bound $>2^{\lfloor v/D\rfloor}$ for a fixed $D>0$, allowing unrestricted repetition at up to $\lfloor v/95\rfloor$ distinct physical bit positions per satisfiable input. This uses the upper bound $50v$ on the actual number of edges. The finite inequalities are monotone under decreasing $K$ or $q$ within the stated range. The repeated positions are measured against $v$, the number of varying source bits.

## Why this works

1. **Local charge.** Call a filter small if it has size at most $q$. Write $L$ for the number of other filters. At most $(K-L)q$ points touch any small filter. If no point satisfies the sufficient condition for the compact coloring, every remaining point receives charge at least $6/5$ from the large filters, where filter $F$ pays $q/|F|$ to each of its members. Total charge from large filters is $Lq$. Hence $6M+Lq\le 6Kq$.
2. **Equal signatures.** At least $M-(K-L)q/2$ points lie in at most one small filter. Their small-filter membership vectors assume at most $K-L+1$ values. Pair points with identical vectors, leaving at most one unmatched per value. This gives $p$ disjoint pairs with $2M\le4p+(K-L)(q+2)+2$, so $p\ge\lfloor M/16\rfloor$ under the hypotheses.
3. **Parity packing.** Map each choice of up to $u$ pairs to the parities of the intersection sizes of their union with the $L$ large filters. Two distinct choices with the same vector give a nonempty symmetric difference of at most $4u$ points, meeting every filter evenly. This contradicts validity on small sets. Thus
$$
2^L\ge \sum_{j=0}^u \binom pj \ge \binom pu \ge 2^{ru}.
$$
The last inequality follows from $u2^r\le p$. The proof works with arbitrary disjoint nonempty sets invisible to the chosen coordinates under parity, with the appropriate size bound.
4. **Batching in a formula tree.** For a batch of at most $h$ prescribed assignments, consider the $n$ variable columns across these assignments. At most $2^h$ different columns occur. Test equality of each variable to its representative, then use an ordinary disjunction of point tests on the representatives. The equalities force the full word. This takes at most $3+10n+h(2+3\cdot2^h)$ symbols even when the description shares no gates. Combine up to $t$ batches by disjunction. When $h>0$ and $h2^h\le n$, $1+19nt$ slots suffice.

For perspective, with a packed header of order $\log n$ bits, $B=\Theta(b\log n)$ physical bits. Choose $h=\lfloor(\log_2 n)/2\rfloor$, $t=\lfloor(b-1)/(19n)\rfloor$, $u=\lfloor th/4\rfloor$ and $r=\lfloor\log_2(M/(16u))\rfloor$. For $b/n\to\infty$ and $\log(M/u)=\Omega(n)$, the additive term $ru$ has order $B$. The [converse by appending a valid list](../blocks/README.md#validity-and-the-remaining-interval) costs order $nB$. A gap remains even within this method. These asymptotic comparisons interpret the finite inequalities proved in Lean.

## Relationship to existing bounds

In [selective families](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2016.139) the singleton-intersection condition models one successful transmission. The same condition means the incidence matrix, with filters as rows, has [stopping distance](https://arxiv.org/abs/cs/0503058) greater than $a$ when a stopping set exists. The packing argument is a form of the Hamming bound. Counting **only the large filters** after canceling the other coordinates is what permits the local charge calculation. The batching argument uses equality of variable profiles across a finite set and needs no assumption of random points.

## Proof map and replay

- [LabelDeficit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelDeficit.lean) proves the charge inequality using the six-fifths condition.
- [IsolationParity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationParity.lean), [IsolationBundles](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationBundles.lean) and [IsolationPacking](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationPacking.lean) prove separation of small sets and injection on all choices up to the permitted size.
- [IsolationPairExtract](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationPairExtract.lean), [IsolationSignatures](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationSignatures.lean) and [IsolationLargeColumns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationLargeColumns.lean) give the disjoint pairs, their count, the lower bound on $L$ and the strict sufficient condition.
- [PrefixBatch](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixBatch.lean) and [PrefixGroups](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixGroups.lean) build and bound the actual prefix tests. [AdviceSelective](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceSelective.lean) supplies the physical directed encoding. [AdviceBeyond](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceBeyond.lean) gives the valid-list result, the rare-issue bound on resistant graphs and the deterministic selector theorem.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AdviceBeyond
lake env python3 -B ../../tools/witness-rigidity/replay.py AdviceBeyondAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/selective/check.py
~~~

The control checks 38,588 lists, including 1,281 with more than one packed choice, and 30,936 evaluations of flat prefix formulas. It also checks 245 numerical instances with $Kq>M$. Pair validity alone can leave two pairs indistinguishable by parity. Omitting the variable equalities can accept an assignment outside the prescribed set. Both failures are tested directly.

## Selective families with a size cap on every filter

Let $M$ be the number of points, $m$ the cap and $a$ the largest set size requiring isolation. Each of $d+2$ rounds partitions the points into $B$ indexed filters, allowing empty filters. Suppose
$$
m,B\ge1,\qquad M\le Bm,\qquad a\le B,\qquad (16M)^2(2a)^d\le B^{d+2}.
$$
Then the rounds can be chosen to isolate every nonempty set of at most $a$ points. Every point belongs to exactly $d+2$ filters and every filter contains at most $m$ points. This is a finite existence statement.

For example, $M=q^4$, $m=q$, $B=q^3$ and $d=2$ give **four rounds** isolating all sets of size at most $\lfloor q^2/32\rfloor$. The family size $4q^3$ is within a factor four of the lower bound for covering all points once whenever $q^2\ge32$.

### Counting the failures

Pad to $Bm$ slots and take independent uniform permutations into groups of $m$ slots. A fixed set of size $s$ that has no singleton intersection occupies at most $j=\lfloor s/2\rfloor$ groups. For any specified $j$ groups the probability of containment is at most $(j/B)^s$. Exposing one more image leaves only the still unused slots. This is the sampling-without-replacement inequality in [BoundedSample](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedSample.lean).

After summing over choices of groups, the square of the one-round failure probability is at most
$$
\binom Bj^2(j/B)^{2s}\le (2s/B)^s.
$$
This uses $\binom Bj j^j\le (4B)^j$ and $2j\le s$. For $1\le s\le a$, the probability of any surviving failure at size $s$ is at most
$$
\binom Ms (2s/B)^{s(d+2)/2}\le 2^{-s}.
$$
To see the last step, square it, use $\binom Ms s^s\le(4M)^s$, and apply the hypothesis with $s$ in place of $a$. The finite sum is strictly less than one. [BoundedArithmetic](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedArithmetic.lean), [BoundedRounds](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedRounds.lean), [BoundedBuckets](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedBuckets.lean), [BoundedMiss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedMiss.lean), [BoundedAvoid](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedAvoid.lean) and [BoundedFamily](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedFamily.lean) check this using integer arithmetic.

### Application to ambiguity

[Several cuts of a formula](../shared/README.md#several-cuts-tolerate-a-linear-number-of-conflicts) turn these small filters into an obstruction to reductions. [BoundedPhysical](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedPhysical.lean) appends the prefix validity list and proves a bound for the actual encoded tree. When $2^n=q^4$, take $4q^3\le2^\ell$. For every tree giving one to $\lfloor q^2/32\rfloor$ solutions on each independent input, a successful-index decoder with the stated gap requires
$$
50s+1\le E(r+\ell+q)
$$
whenever $E\ell<v$. Here $s$ is the graph scale, $v$ the vertex count, $r$ the maximum shared boundary and $E=4\cdot10^{15}$. No upper bound on the number of solutions on the negative side is needed.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BoundedPhysical
lake env python3 -B ../../tools/witness-rigidity/replay.py BoundedPhysicalAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/selective/rounds.py
~~~

The control checks all 40,320 permutations of eight slots with one unused slot. It tests 196,605 nonempty subsets across three lists, including a failure caused by identical rounds. The quartic checks evaluate the exact containment bound for 170 choices of set size, up to 16,777,216 possible points.

## Validity without an ambiguity bound

Let $R$ be **any** relation on at most $2^P$ descriptions and $M\ge1$ possible witnesses. Under the partition hypotheses above with $a=P$, a list of
$$
(d+2)B+8m(P+1)
$$
filters of size at most $m$ isolates a witness on every description with at least one solution. The list also works on every nonempty subset of size at most $P$, whether describable or not. Sets of solutions on actual descriptions can be arbitrarily large.

Here is why the extra filters are inexpensive. Keep the same random partitions. For $P<s\le B/8$, failing on a particular set in the first two rounds has probability at most $(2s/B)^s\le 2^{-2s}$. A union bound over the described sets costs at most $2^{-(P+1)}$. This fits into the unused term of the finite geometric series for sizes $1$ through $P$. Hence one choice of partitions works for both ranges.

For $s>B/8$ the density is greater than $1/(8m)$. A batch of $8m$ independent uniform singleton filters misses the set with probability at most $1/2$. Taking $P+1$ batches and summing over descriptions proves existence. The batches may contain repetitions. The proof uses the elementary inequality $z^k(z+ku)\le(z+u)^k z$ for nonnegative integers. Only the partitions and singletons are charged. See [BoundedMiddle](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedMiddle.lean), [BoundedSimultaneous](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedSimultaneous.lean), [BoundedDense](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedDense.lean) and [BoundedValid](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedValid.lean).

### Consequence for physical formulas

Fix a header, $n$ assignment bits and a prefix slot count, with total physical length at most $P$ bits including headers. [BoundedUniversal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedUniversal.lean) gives these two regimes.

| Assignment count | Description bound | Maximum filter size | Number of filters |
|---|---|---|---|
| $2^n=q^4$ | $32P\le q^2$ | $q$ | $4q^3+8q(P+1)$ |
| $2^n=q^5$ | $512P\le q^2$ | $q$ | $3q^4+8q(P+1)$ |

The list is chosen before the graph and the encoding tree. For every tree in the format, require just one or more solutions on each independent input. There is no common witness requirement. If the list length is at most $2^\ell$, the [gap decoder](../shared/README.md#several-cuts-tolerate-a-linear-number-of-conflicts) requires $50s+1\le E(r+\ell+q)$ when $E\ell<v$. This follows for **any** valid list with that length and size cap. The construction proves that such lists exist. The result limits a method of transferring a lower bound through an encoding. It gives no efficient procedure for selecting an index.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BoundedUniversal
lake env python3 -B ../../tools/witness-rigidity/replay.py BoundedUniversalAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/selective/language.py
~~~

The control checks 2,080 small subsets and a language that includes the whole universe. The full universe defeats every partition in the example and is handled by the singleton stage. It also checks 2,840 exact containment inequalities and 30 parameter choices.

## A sharp leading constant for bounded valid lists

Suppose there are $q^5=2^n$ assignments. A filter may contain at most $q$ assignments. The prefix format with a fixed header must have room for $1+10(2+3n)$ slots and use at most $P\le q^2/512$ physical bits. The minimum length of a list valid for all satisfiable descriptions in this format is
$$
(3+o(1))q^4 .
$$
The limit is along admissible sizes, uniformly in the choice of header and slot count within these bounds. This counts filters. It makes no claim about the time to find the list or select a successful index.

Here is the finite version from [BoundedSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedSharp.lean). For any positive integer $c$, take
$$
q\ge \max\{42c,3(6c)^5\}.
$$
Every valid list of length $K$ under this cap satisfies $3c q^4\le cK+q^4$. The construction above has $cK\le3c q^4+q^4$. Taking $c$ arbitrarily large gives the limit. The upper bound works for any language of the stated description length. The lower bound needs only the ability to realize every nonempty set of up to ten assignments.

### Why covering a point twice can cost more than it saves

Consider any family on $M$ points selecting from all nonempty sets of size at most $2t$, with $t\ge1$. The signature of a point lists the indices of filters containing it. Signatures are nonempty and pairwise distinct. Signatures of size two form the edges of a simple graph on the $K$ indices. Any cycle of length at most $2t$ would be an unselected set. The phenomenon is familiar from the [Moore bound for irregular graphs](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf#page=1). We use a weaker elementary estimate suited to finite signatures.

If $K<(D+1)^t$, at most $(D+t)K$ signatures have size two. To see this, in any nonempty induced subgraph of minimum degree at least $D+t$, start at one vertex and take $t$ steps while avoiding visited vertices. Each step offers at least $D+1$ choices. Different paths from this start have different endpoints. Otherwise the symmetric difference of their edge sets has even incidence at every vertex and contains at most $2t$ edges. It is nonempty because at the first divergence the paths take distinct edges and cannot revisit that vertex. This contradicts selection. Consequently every induced subgraph has a vertex of degree less than $D+t$. Delete such vertices one by one to get the edge count.

At most $K$ points have a signature of size one. Charging the rest at least three incidences, with one unit deducted for each size-two signature, gives
$$
3M\le \sum_j |F_j| + (D+t+2)K .
$$
For $M=q^5$ take $t=5$. If $K\ge3q^4$ the desired lower bound holds already. Otherwise set $D=\lfloor q/(6c)\rfloor$. The stated threshold ensures $(D+1)^5>3q^4$ and $3c(D+7)\le q$. Substitute $\sum_j|F_j|\le Kq$ to obtain the finite result.

[BoundedEnds](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedEnds.lean) and [BoundedTree](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedTree.lean) work directly with the endpoint parities of sets of points. [BoundedPairs](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedPairs.lean) proves the deletion bound, [BoundedTripleCost](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedTripleCost.lean) counts incidences, and [BoundedLeading](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundedLeading.lean) proves the finite error estimate. [PrefixSmallSets](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrefixSmallSets.lean) supplies the ten-point expressivity used in the application.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BoundedSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py BoundedSharpAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/selective/sharp.py
~~~

The control checks all 32,768 subfamilies of nonempty signatures on four indices and all 32,768 simple graphs on six indices. It tests 100 finite precision parameters and a ten-cycle where two five-edge paths share endpoints. In that example selection through size nine holds, and selection at size ten fails.
