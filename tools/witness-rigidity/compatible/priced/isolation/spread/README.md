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
