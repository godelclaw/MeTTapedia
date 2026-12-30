# How many filters can keep a shared answer?

Fix a marking $x$ in the [parity construction](../ports/README.md). For each center $d$, the marked instance has a set of feasible words including $d$. Every independent marking has just the solution $d$. We ask for a fixed family of filters such that **for every center**, at least one filter isolates $d$ on the marked instance. Call such a family anchored. This is equivalent to having some common successful index on the marked instance and the independent instance, for every center. The index may depend on the center.

An anchored family blocks any rule that must distinguish the two cases from **every** successful index. This measures a limitation of that decoding method. The selector may still use the whole input, and the task of finding any successful index on all instances has different quantifiers. In particular a list valid for the original selection problem need not be anchored here. One can append the anchored filters to a valid list while keeping validity.

## Exact reduction to coloring

Take any reflexive relation $R(d,y)$ of allowed words and any fixed injective observation $e$ of words. Join distinct $d,y$ when $R(d,y)$ or $R(y,d)$. Then

$$
\min \{\text{size of an anchored family}\}=\chi.
$$

From an anchored family choose one successful index containing $e(d)$ for each $d$. Two adjacent vertices cannot choose the same index, even if the filters overlap. Conversely take the observed images of the color classes as filters. [AnchorGraphMenu](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphMenu.lean) proves both directions. [AnchorGraphBlock](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphBlock.lean) proves the shared-index characterization, augmentation and the obstruction for independent markings. The observation can include the [full grid auxiliaries](../ports/README.md#explicit-compact-3-cnf), which depend only on the raw word and the fixed neighbor lists.

## All cliques admit one description

For each site $i$ suppose any two members of a family agree either on $a_i$ or on $b_i$. The choice may depend on the pair. Then one choice at each site suffices simultaneously for **all** pairs. Indeed, if two members differ on $a_i$, they agree on $b_i$. Every other member differs from at least one of them on $a_i$, so it has that same $b_i$. With three alternatives the three indicator functions of the three individual points already break the assertion. [AnchorGraphPair](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphPair.lean) needs no linearity or restriction on the observation alphabets.

In one bit plane let $A$ be the adjacency matrix over $\mathbb F_2$ and $w$ the difference between two words. At every changed site we require $x_i=1$ and $(Aw)_i=1$. Equivalently, the support of $w$ consists of marked vertices and induces odd degree at every one of them. The two observations above are the raw bit and the bit plus its neighbor parity, with only the raw bit available off the marking. For a common choice of the second observation on $S$, the differences are zero off $S$ and lie in $\ker(I+A[S])$ on $S$. The whole kernel extended by zero is a clique. Hence for $k$ planes,

$$
\omega=2^{kr},\qquad r=\max_{S\subseteq\{i:x_i=1\}}
             \operatorname{nullity}_{\mathbb F_2}(I+A[S]).
$$

Every plane projection of any clique is a clique and the full product attains the bound. Mixing planes or using nonlinear cliques cannot increase it. Lean states the result using cardinalities of the fixed spaces, avoiding any choice of bases.

* [AnchorGraphPlane](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphPlane.lean) and [AnchorGraphKernel](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphKernel.lean) prove the single-space theorem for any binary linear update. [AnchorGraphPower](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphPower.lean) proves multiplicativity for any relation with an attained maximum.
* [AnchorGraphParity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphParity.lean) proves the XOR law and cancels all padding in a difference. [AnchorGraphFlip](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphFlip.lean) proves the identification with the power, `graph_maximum` and the lower bound on filter count.
* [AnchorGraphCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphCover.lean) gives $q^a\le\omega\le\chi\le q^b$ for $q=2^k$, any induced matching of size $a$ and any vertex cover of size $b$ on the marked subgraph. Translate both endpoints of each matching edge by a common word. For the upper bound simply report the cover coordinates, since every changed bit needs a changed neighbor. Thus one isolated edge costs exactly $q$, and a disjoint matching of size $a$ costs $q^a$. Enlarging a globally valid menu by just $q$ filters can defeat exact decoding at a designated single conflict for all centers.

For an undirected simple graph $r$ is also the degree of the vertex-nullity interlace polynomial of the marked induced subgraph **with a loop added to every vertex**, by the subset expansion in [Arratia, Bollobás and Sorkin](https://arxiv.org/abs/math/0209054). The largest exponent of the shifted variable has positive coefficient. The use of chromatic numbers and strong powers is familiar from [zero-error coding with side information](https://arxiv.org/abs/1406.0767). The application here identifies the precise relation for anchored filters and locates every clique inside a common fiber. The graph and algebra interpretations do not give an unrestricted circuit lower bound.

## Reproduction

From the Lean project directory run

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphBlock
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorGraphBlockAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/anchors/control.py
~~~

[Declaration audit](../../../../AnchorGraphBlockAudit.lean) · [Independent check](control.py)

The control tests all 1,024 marked simple graphs on four labeled vertices, enumerating 2,172 cliques through zero. It checks containment in a single fixed space, tests two planes independently and finds 15 cases with a gap between the clique and vertex-cover bounds. Those 15 comparisons alone leave the chromatic number undecided.
