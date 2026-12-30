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

## An exponential gap on disjoint eight-cycles

Mark all sites of $m$ disjoint eight-cycles. Use $k$ planes. On words with $8mk$ bits, join distinct centers whenever one is feasible for the other. The clique formula above is exact, yet underestimates the required filter count by an exponential factor.

$$
\omega=4^{mk},\qquad (14/3)^{mk}\le\chi\le 8^{mk}.
$$

With one cycle and a byte per vertex, $\omega=65{,}536$ and every anchored list has at least **224,934** filters. This applies to the actual three-literal grids, with full assignments or any fixed observation injective on the encoded words. The two grids use the same center, with the markings all zero and all one. For each center some index must isolate on both grids. The index need not be the same across centers. This lower bound does not apply to ordinary validity, which allows the two grids to use different indices.

### Why the clique stops at four

Number vertices modulo eight. Write $e_i$ for the word with ones at $i,i+1$. Consider the two-bit linear map

$$
T(w)=(w_1+w_3+w_7, w_5+w_7)
$$

over $\mathbb F_2$. The only nonzero feasible difference killed by $T$ is $b=e_0+e_3$. The differences feasible both from zero and from $b$ are exactly $0,e_0,e_3,b$. These form a clique. If $T$ identifies two members of any clique, translate one member to zero. The other becomes $b$, forcing the entire clique into that four-set. Otherwise $T$ is injective there. Appending $w_0$ to $T$ separates every feasible nonzero difference, giving the stated coloring upper bound.

### A stronger filter bound

Use the following integer weight on differences, with zero elsewhere.

| Difference | Count | Weight each |
|---|---:|---:|
| Zero | 1 | 12 |
| $e_i$ | 8 | 3 |
| $e_i+e_{i+3}$ | 8 | 2 |
| $e_i+e_{i+4}$ | 4 | 1 |

Every weighted change is feasible. Call the weight function $L$. Its sum is 56. Every Walsh coefficient is nonnegative, verified in Lean by a finite sign calculation. If $s_i$ is the sign of a character on $e_i$, the coefficient is

$$
12+3\sum_i s_i+2\sum_i s_i s_{i+3}+\sum_{i=0}^3s_i s_{i+4}.
$$

For $r=mk$ and any color class $C$, the sum of the product weight $L^{\otimes r}(u+v)$ over ordered pairs in $C$ is exactly $12^r|C|$. Only the diagonal contributes. The Walsh expansion is a sum of squares with nonnegative coefficients. Keeping just the constant term gives at least $56^r |C|^2/256^r$. Summing the resulting size bounds over colors proves $14^r\le 3^r\chi$. All calculations in this proof use integers. The method is a [Delsarte bound](https://ir.cwi.nl/pub/9904/9904D.pdf) on a binary group. The particular support comes from the parity tests on the eight-cycle.

### Theorem map and checks

* [AnchorGraphCycle](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphCycle.lean), [AnchorGraphWindow](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphWindow.lean) and [AnchorGraphFour](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphFour.lean) prove the two finite tests, `Eight.four` and the coloring `Eight.colors`.
* [AnchorGraphEnergy](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphEnergy.lean) and [AnchorGraphTensor](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphTensor.lean) bound color classes under any nonnegative signed expansion supported on compatible pairs. [AnchorGraphWalsh](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphWalsh.lean) and [AnchorGraphFourier](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphFourier.lean) specialize this to weighted changes with nonnegative Walsh spectrum.
* [AnchorGraphMoves](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphMoves.lean) and [AnchorGraphScore](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphScore.lean) supply the certificate. [AnchorGraphCopies](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphCopies.lean) identifies independent copies with extra planes. [AnchorGraphDisjoint](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphDisjoint.lean) proves the separation for arbitrary finite plane and copy sets. [AnchorGraphGrid](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphGrid.lean) connects `Eight.one_grid` and `Eight.physical` directly to filter success on observed models of three-literal grids.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphGrid
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorGraphGridAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/anchors/cycle.py
~~~

[Declaration audit](../../../../AnchorGraphGridAudit.lean) · [Independent check](cycle.py)

The control reconstructs the 21 allowed differences, all 12 maximum cliques through zero, the eight-coloring and the spectrum on all 256 frequencies. Deleting either family of double-edge terms leaves a negative coefficient. Deleting just the single-edge terms preserves positivity but weakens the ratio to $32/12$.

## The exact semidefinite bound

Let $R$ be one-plane compatibility on the eight-cycle including the diagonal. For **every** $r$, take all real symmetric positive semidefinite matrices $H$ indexed by $r$-tuples of planes, of positive trace and with $H_{yz}=0$ unless $R(y_i,z_i)$ holds for every $i$. Then

$$
\max_H \frac{\sum_{y,z}H_{yz}}{\operatorname{tr}H}=(14/3)^r.
$$

This is the Lovász theta formulation for the complement of the compatibility graph, with diagonal entries free. The earlier product weight attains the maximum. The converse allows arbitrary matrices, including those without translation symmetry or product structure. Improving the lower bound on filter count requires information beyond this optimization. The equality leaves the exact chromatic number open.

### Two small certificates

Use characters $\chi_m(w)=(-1)^{m\cdot w}$ on the eight bits, numbered from zero. The following masks specify the character weights. Integers stand for little-endian bit vectors, so 21 is supported on $0,2,4$.

| Seed mask | Cyclic right rotations | Weight per rotation |
|---:|---|---:|
| 0 | 0 | 12 |
| 21 | 0 through 7 | 3 |
| 5 | 0 through 7 | 2 |
| 51 | 0 and 1 | 2 |

The weights sum to 56. The weighted character sum vanishes at every nonzero feasible difference. In $r$ planes take products of these character lists. Then the sum of weighted quadratic forms $\chi^\top H\chi$ over the resulting characters is precisely $56^r\operatorname{tr}H$. All contributions are nonnegative, and the term indexed by the constant characters is $12^r\sum_{y,z}H_{yz}$. This proves the upper bound. Combined with the preceding lower certificate, it verifies the optimum without an optimization solver or a duality assumption.

[AnchorGraphQuadratic](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphQuadratic.lean) expresses the pairing with a real quadratic form. [AnchorGraphDual](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphDual.lean) proves both inequalities. [AnchorGraphSandwich](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphSandwich.lean) proves a general criterion for sharpness in every power. [AnchorGraphFrequency](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphFrequency.lean) verifies the 19 masks. [AnchorGraphOptimal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphOptimal.lean) instantiates the result in `Eight.optimum`. The upper inequality in Lean even allows nonsymmetric matrices whose quadratic forms are nonnegative. The attaining matrix is symmetric.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphOptimal
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorGraphOptimalAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/anchors/dual.py
~~~

[Declaration audit](../../../../AnchorGraphOptimalAudit.lean) · [Independent check](dual.py)

The control contracts both certificates on all 65,536 ordered pairs. The unnormalized primal matrix has entry sum 14,336 and trace 3,072. The common weighted sum is 172,032. This is a concrete computation within the [Delsarte and Lovász framework](https://ir.cwi.nl/pub/9904/9904D.pdf).

## Multiple colors improve the upper bound

The earlier three-bit coloring uses $8^r$ filters for $r$ planes, where each extra cycle counts as another group of planes. Here is a different bound,

$$
\chi_r\le (5r+1)\big(\lfloor32^r/5^r\rfloor+1\big).
$$

It saves a factor greater than seven at $r=32$. It gives an exponential upper rate of $32/5$, while the lower rate is at least $14/3$. For small $r$ the earlier construction can be smaller.

Project each plane to five bits by the binary linear map with columns $0,16,6,26,11,25,13,19$ in cyclic vertex order, writing each column as an integer with bit zero least significant. On nonzero feasible differences the high bit of the result is one, or the result belongs to $\{1,2,4,8,15\}$. This describes a map into a graph on two copies of the folded five-cube with every cross edge present. In particular no edge collapses. Give each projected word its translate of $\{0,3,5,9,14\}$ as a palette of five colors. The difference of any two elements of this set has high bit zero and avoids all five listed directions. Thus adjacent words have disjoint palettes.

In $r$ planes, each projected word permits $5^r$ of the $32^r$ possible color vectors. A list meeting every palette gives a proper coloring by assigning any one list position in each palette. If every vertex permits at least $a$ of $N$ colors and $ba\ge N$, then $2(N-a)^b\le N^b$. Each batch of $b$ independent uniform choices therefore halves the miss probability. More precisely, for $t$ choices on $M$ vertices a list exists whenever $M(N-a)^t<N^t$. Apply this to the projected graph on $32^r$ vertices with $5r+1$ batches. This is a finite rounding argument, with no assumption that the successful list is generated efficiently.

[AnchorGraphMultiple](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphMultiple.lean) and [AnchorGraphHalving](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphHalving.lean) prove the general bound. [AnchorGraphQuotient](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphQuotient.lean) proves transfer through a map preserving every distinct adjacent pair. [AnchorGraphFold](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphFold.lean) gives the explicit map and palettes. [AnchorGraphReduced](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorGraphReduced.lean) proves the bound for all powers, disjoint cycles and actual three-literal grids.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphReduced
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorGraphReducedAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/anchors/fold.py
~~~

[Declaration audit](../../../../AnchorGraphReducedAudit.lean) · [Independent check](fold.py)

The control tests all 256 words against every nonzero feasible difference. There are 13 distinct projected directions. Each of the 32 colors is available at 40 words. Greedy rounding on two planes uses 64 colors, tying the elementary product construction. The general upper bound gives a factor of about 7.84 at 32 planes.
