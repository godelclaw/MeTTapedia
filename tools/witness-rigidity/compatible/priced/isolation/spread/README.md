# Spread families and disjoint observations

A binary array realizes 11 on each pair of columns when its column supports intersect. A row cap controls the fraction containing a given point. To prove a joint bound on the number of columns and the row cap we will also need frequencies for **sets** of points. This page gives the finite counting tools for that argument.

## A finite spread lemma

Let $G$ index a nonempty family of subsets $Z_i$ of a finite universe. Indices may repeat the same set. The family is $r$-spread if, for every $T$,
$$
r^{|T|}\cdot|\{i\in G:T\subseteq Z_i\}|\le |G|.
$$
Take two families on the same universe, each $r$-spread, with every member of size less than $2^t$. For positive integers $b,q$ satisfying
$$
2t\le b,\qquad 2t<q,\qquad (2bq)^2\le r,
$$
**some member of one family is disjoint from a member of the other**. In particular $r=(2(2t+1)^2)^2$ suffices. The two distributions may differ. All counts below are exact integers.

This is a deliberately loose polylogarithmic version of a classical technique. See [Alweiss, Lovett, Wu and Zhang](https://arxiv.org/abs/1908.08483), [Frankston, Kahn, Narayanan and Park](https://arxiv.org/abs/1910.13433), [a second moment proof](https://arxiv.org/abs/2209.11347) and [Lovett's lecture notes](https://www.ias.edu/sites/default/files/Shachar%20Lovett%20Lecture%20Notes%201.pdf#page=11) for background and stronger bounds. The version here emphasizes the use of unconditioned counts and an explicit permutation of observation histories.

### Fragments

A mask is the set of sites colored zero in a uniformly chosen $b$-coloring. Take $t$ independent masks. Write $U$ for the union of masks so far. For each surviving index maintain a fragment $F_i\subseteq Z_i$ of size at most $k$, such that $U\cup F_i$ contains some original member. Initially $U$ is empty and $F_i=Z_i$.

Given the next mask $W$, form $V=F_i\cup W$. Select a current fragment $Y\subseteq V$ using **only** the current family of fragments and $V$. Such a choice exists since $F_i$ fits. The new fragment $Y\setminus W$ is contained in $F_i$, and together with $U\cup W$ it still contains a member. Discard the index if the new fragment exceeds $\lfloor k/2\rfloor$.

To bound losses, force color zero at every site of $F_i$. This produces mask $V$ and has at most $b^k$ preimages, by recording the overwritten colors. A discarded index has $|Z_i\cap Y|>k/2$. For a fixed forced coloring the selected $Y$ is fixed, so the number of such indices is at most
$$
2^k |G| / r^{\lfloor k/2\rfloor+1}.
$$
Indeed, take the union over subsets of $Y$ of size $\lfloor k/2\rfloor+1$ and use the spread condition in the **original** family. Including the preimage factor still gives at most $|G|/q$ lost per coloring on average for $k>0$. At rank zero any surviving index already certifies success. After $t$ rounds fewer than half the histories can lose every index, so a strict majority of histories contain a member in their visible union.

### Coupling two majorities

At one site, at most half the length-$t$ color words contain zero, by a union bound. There is a permutation sending all such words into the zero-free words. Apply it separately at every site. This permutes histories while making the two visible unions disjoint. The two strict majorities overlap after this permutation, giving the required representatives.

### Verification

* [ArraySpreadTail](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadTail.lean) gives `Spread.tail` and `Spread.rare`.
* [ArraySpreadForce](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadForce.lean), [ArraySpreadFragment](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadFragment.lean), [ArraySpreadLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadLoss.lean) and [ArraySpreadRound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadRound.lean) give `force_le`, `Residual.advance`, `Residual.loss_one` and `Residual.retain`.
* [ArraySpreadObservation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadObservation.lean), [ArraySpreadIteration](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadIteration.lean), [ArraySpreadWords](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadWords.lean) and [ArraySpreadDisjoint](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadDisjoint.lean) give `Spread.majority`, `word_pairing`, `Spread.disjoint` and `Spread.cross`.

Run these commands from `lean/mettapedia`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadDisjoint
lake env python3 -B ../../tools/witness-rigidity/replay.py ArraySpreadDisjointAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/spread/masks.py
~~~

[Declaration audit](../../../../ArraySpreadDisjointAudit.lean) · [Independent check](masks.py)

The control exhausts the fragment evolution of all 255 nonempty families on three sites for all 64 pairs of masks. It checks the color pairing up to five rounds and counts successful histories for the family of 2,560,000 choices of one point from each of two blocks of 1,600 sites. The seven Fano lines give a warning about relaxing the definition. Every point has frequency $3/7$, yet there is no disjoint pair. Even the $r=2$ inequalities on singletons miss the violation on triples.

## A joint obstruction to intersection and distinctness

Let $n$ distinct nonempty subsets of an $m$-element universe meet pairwise. Assume that no point belongs to more than $w$ sets. The sets need not be uniform. This includes the column supports of [binary covering arrays with a row cap](../families/README.md#row-budgets-between-the-two-extremes).

Take any integers $d,p\ge1$, $\ell\ge0$, and $t$ with $m<2^t$. Put
$$
R=p(2(2t+1)^2)^2,\quad
s=\max(0,n-\lfloor mw/d\rfloor-\lfloor n/p\rfloor),\quad
z=pR^d\sum_{j<\ell}\binom mj.
$$
Then the **finite joint inequality** is
$$
(1-1/p)m s^2+\ell^2\max(0,s-z)^2 \le (mw)^2.
$$
The first term charges intersections forced through common cores. The second charges the incidences required to distinguish members within the blocks. Both must fit in the same budget.

### Proof

Discard sets of size greater than $d$. There are at most $\lfloor mw/d\rfloor$ of these by counting incidences. While more than $n/p$ sets remain unassigned, choose $T$ maximizing $R^{|T|}$ times the number of unassigned sets containing $T$. Group all such sets in a block with core $T$ and remove them. Three facts follow.

1. The empty core is a competitor. Thus each block contains at least $n/(pR^d)$ sets. There are at most $pR^d$ blocks and at least $s$ sets assigned.
2. Within each block the residuals $X\setminus T$ form an $R$-spread family. For a test disjoint from $T$, compare $T$ with its union with the test. A nonempty test touching $T$ is impossible for a residual.
3. Deleting the same contained core preserves distinctness. At most $z$ assigned sets have residual size less than $\ell$. Write $D$ for the sum of residual sizes, so $D\ge \ell\max(0,s-z)$.

For any ordered pair of blocks, even a repeated block, consider pairs of sets $X,Y$ such that $X$ avoids the second core and $Y$ avoids the first. Such pairs occupy at most a $1/p$ fraction. Otherwise each avoidance event has probability greater than $1/p$ in its own block. The two restricted residual families are still $(R/p)$-spread, since conditioning multiplies nonempty test probabilities by at most $p$. The finite spread lemma gives disjoint residuals. Avoidance makes the original sets disjoint too, a contradiction.

All remaining pairs have a common point outside the intersection of their two residuals. Let $a_x,b_x$ be the number of assigned sets and residuals through point $x$, respectively. Count intersections over **ordered pairs with repetition**. With $s'$ sets assigned,
$$
mw^2\ge\sum_x a_x^2\ge (1-1/p)(s')^2+\sum_x b_x^2,\qquad
m\sum_x b_x^2\ge D^2.
$$
This proves the claim. It remains valid if a positive universe size is enlarged to the proposed budget $m$, with the parameters evaluated at that budget.

For an array of strength two, pairs of columns have a shared 1, and directed differences ensure distinctness. In the [encoding with $c+2$ pads per column](../families/README.md#an-exact-translation-into-binary-covering-arrays), any rewrite with at most $m$ terms of width at most $n+w(c+1)+c$ therefore satisfies this inequality for $n,w\ge2$.

### A finite separation

Let $e=2^{22}$, $q=2^e$, $n=q^q$, $w=n/q$, and suppose $m=3q^2/2$ rows suffice. Take $p=128$, $d=128q$, $t=2e+1$ and $\ell=15q/16$. Then $s/n\ge251/256$. By the binomial theorem,
$$
\sum_{j<\ell}\binom mj\le q^\ell(1+1/q)^m\le q^\ell 2^{3q}.
$$
With these parameters $z/n\le1/128$. Dividing the inequality by $q^2n^2$ would give
$$
\frac{127}{128}\frac32\left(\frac{251}{256}\right)^2+
\left(\frac{15}{16}\frac{249}{256}\right)^2\le\frac94.
$$
The left side exceeds the right by $102435/8388608$. The parameter sizes illustrate the cost of the deliberately loose spread estimate. This numerical specialization uses the displayed argument and exact rational arithmetic in the control.

### Verification of the joint inequality

* [ArraySpreadCore](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadCore.lean), [ArraySpreadBlock](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadBlock.lean), [ArraySpreadPacking](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadPacking.lean) and [ArraySpreadVolume](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadVolume.lean) give `spread_max`, `extract`, `packing` and `Packed.weight`.
* [ArraySpreadContact](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadContact.lean), [ArraySpreadOverlap](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadOverlap.lean), [ArraySpreadGram](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadGram.lean) and [ArraySpreadBudget](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadBudget.lean) give `contact`, `paid`, `remaining_sq` and `Packed.quadratic`.
* [ArraySpreadTrim](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadTrim.lean), [ArraySpreadQuadratic](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadQuadratic.lean), [ArraySpreadArray](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadArray.lean) and [ArraySpreadMonotone](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArraySpreadMonotone.lean) give `retained_le`, `joint`, `array_bound`, `Joint.mono`, `row_bound` and `term_bound`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadMonotone
lake env python3 -B ../../tools/witness-rigidity/replay.py ArraySpreadMonotoneAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/spread/joint.py
~~~

[Declaration audit](../../../../ArraySpreadMonotoneAudit.lean) · [Independent check](joint.py)

The control exhausts all 1,375 nonempty intersecting families of nonempty sets on four sites. It checks the block charges, residual frequencies and exact intersection sums at three deliberately small values of $R$. These values are outside the theorem's hypotheses. In 1,375 runs the fraction of pairs avoiding both cores exceeded one half. The final control verifies the large-parameter separation without constructing the enormous families.
