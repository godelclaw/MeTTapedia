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
