# Selection with a gap between the two decisions

## A deterministic promise lower bound

There is a positive integer $D$ such that for every sufficiently large even $n$ there is a simple bipartite graph on $n$ vertices of maximum degree at most 100 with the following property. Put

$$
E=8D^2+10000,\qquad g=\lfloor n/E\rfloor.
$$

A deterministic branching program must have at least $2^{\lfloor n/D\rfloor}$ states if

1. every independent set reaches acceptance with at most $\lfloor n/10000\rfloor$ rereads, and
2. every word ever accepted has at most $g$ conflicting directed edges.

An undirected edge with both endpoints on contributes two conflicts. Each probe after the first to its vertex counts as a reread. The program can skip vertices, merge histories, change its query order adaptively and even run forever on negative inputs. It has no correctness or cost obligation on words with between one and $g$ conflicts. The graph is fixed before the program and may be hardwired into it. These constants give an asymptotic result only.

The theorem is `RereadGap.all_large` in [GapHosts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapHosts.lean). It allows some false positives in the [earlier exact theorem](../../circuits/splice/README.md). The [OpenGoat question](https://opengoat.com/c/pnp/t/5b5c3592e3e30ced7114005a28ef0ba1bebac7d1849256c455e20b91875a29ab) asks about the larger reread allowance $\lfloor n/100\rfloor$ and exact soundness. That allowance remains outside this proof.

## What survives when a computation may accept some conflicting edges?

At a fixed pair of control points, a partial history records read positions and answers. A completion agrees with both histories. Use the [weighted splicing bound](../../circuits/splice/README.md) with $n$ Boolean coordinates, two readers, selected input mass $\delta$ and product price $C$. Require that every completion of any compatible left and right histories occurring separately in the selected family has at most $g$ **directed** edges with both endpoints on. This condition includes completions of zero probability under the input law. The price is a bound on the joint mass of each recorded pair divided by the product of two fixed marginal priors.

For a fixed selected input $x$, a partner $y$ is another selected input for which both crossed pairs of records occur in the selected family. The four-cycle bound gives $\delta^3\le C^2 L$ if every input has at most $L$ partner mass.

### Skipped centers

Suppose each anchor has $h$ stars with distinct centers and $2h$ distinct arms. Each center is skipped by both records of the anchor. The first arm is absent from the right record and the second from the left. When both arms are on in a partner, the partner either reads the center as zero on both sides or creates a conflict in one of the two crossed pairs. To charge all such exceptions at once, use the greatest completion of each pair. Turn on every coordinate except the explicit zeros. Each missing block on a center gives a directed edge from its corresponding arm to that center. Distinct centers give distinct edges.

Hence at most $e+2g$ pairs of arms are on simultaneously if the partner has at most $e$ common zero readings. The coefficient two can occur for directed stars. In two stars let the anchor block only the first arm on the left and only the second on the right. Let the partner read the corresponding arms as one, blocking the first center on the left and the second on the right. The original pairs admit no conflicts. Each crossed pair admits one.

For independent Bernoulli arms of parameter $t$, independent of the exterior, and $0<q\le1$, the moment bound becomes

$$
\delta^3 q^{e+2g}\le C^2(1-(1-q)t^2)^h.
$$

### Reversing occupied edges

Assume disjoint left and right reads on selected pairs. Each anchor has a matching of $h$ edges with one endpoint read on each side. The matching may vary with the anchor. Each edge has conditional probabilities proportional to $(1-t,t,t,0)$ on $00,01,10,11$ given all other coordinates. Write $u_j,v_j$ for the left and right endpoints of an anchor's matching.

1. For each partner move any occupied endpoint to the right of its edge. This preserves weight and leaves the remaining coordinates unchanged.
2. Two partners $y,z$ mapped to the same word agree off the matching. Mixing the left record of $y$ with the right record of $z$ is feasible. A position read by both is missed on both sides of the anchor by disjointness of the crossed pairs. The greatest completion turns on both endpoints whenever $y(u_j)=z(v_j)=1$. This can happen on at most $g$ edges.
3. Interchanging $y,z$ bounds the opposite disagreements by $g$ as well. Choose one representative in each nonempty fiber. The subset of orientations reversed relative to it identifies each preimage and has size at most $2g$.
4. The mass of words with every left endpoint zero is at most $(1+t)^{-h}$. This follows by successively conditioning on the exterior of each edge.

Thus the partner mass is at most

$$
(1+t)^{-h}\sum_{a=0}^{2g}\binom{h}{a}.
$$

For integers $D>0$, $n\le 2Dk$ and $8Dg\le k$, the sum is at most $2^{2k}$. Weight subsets by $(4D)^{-a}$ and use $(1+1/(4D))^{2D}\le2$ and $(4D)^{2g}\le2^k$. For a product of isolated edges with all other positions frozen as in the original edge experiment, $e$ active split edges give $C=(1+t)^e$, so

$$
\delta^3(1+t)^h\le 2^{2k}(1+t)^{2e}.
$$

Here an active split has its endpoints read on different sides and exactly one on. The Lean theorem `Safe.edge_savings` assumes the corresponding bound for every selected transcript and the precise cylinder hypotheses from `CrossRead`.

### Relation to earlier results

[Razgon's partial matching width](https://arxiv.org/abs/1709.08890) gives lower bounds allowing a subfamily of satisfying assignments for nondeterministic read-once programs. The relaxation above concerns additional accepted words, measured by how many directed constraints each violates. The input ordering may depend on the input. The counting argument builds on the skipped-star observation credited in the [splicing guide](../../circuits/splice/README.md) and the existing four-cycle inequality. The common orientation and the two charges for imperfect splices handle the additional completions. All these estimates concern specified readers and prices.

### Local proof map and checks

* [GapCompletion](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapCompletion.lean) and [GapCross](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapCross.lean) handle maximal completions and the two kinds of conflict.
* [GapOrient](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapOrient.lean) and [GapReversals](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapReversals.lean) prove weight preservation and the fiber bound.
* [GapVolume](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapVolume.lean), [GapMass](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapMass.lean) and [GapPrices](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapPrices.lean) combine the estimates.

Run from the Lean project.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.GapPrices
lake env python3 -B ../../tools/witness-rigidity/replay.py GapPricesAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/gap/prices.py
~~~

The control checks 343 compatible pairs, 3,200 star instances, 65,809 nonempty orientation families through four edges, 265,720 three-point words through eleven edges and 48 volume inequalities.

## From the two tests to a whole program

Use the same locally sparse hosts and decomposition into $b$ blocks and $c$ induced matching classes as in the [exact proof](../../circuits/splice/README.md). The block boundaries are control states. Only the independent inputs need short accepting runs. Any successful combination of the segment tests runs the original program to acceptance after the designated number of steps, so the bound $g$ on conflicts applies to every such combination.

Three changes to the estimates suffice.

* When all other blocks are frozen, conflicts supported on the remaining coordinates survive restoration of the frozen bits. This gives the local condition on every compatible pair.
* On a passing history turn on all skipped live vertices at once. There are at most $g$ directed edges inside that set. Removing their first endpoints gives an independent set. The host has a perfect matching, so there are at most $n/2+g$ skipped live vertices. The count of edges between private blocks and this set still fits the old $25n$ allowance, and the final edge census gains at most $g$ internal arcs.
* Ask the combinatorial census for a surplus of $2\ell$ and keep only $\ell$ in the probability estimate. Let $k=\lfloor n/D\rfloor$ and choose

$$
D=2(2+c)b^2\cdot100000\cdot48(b+2),\qquad
\ell=100000\cdot48(b+2)k .
$$

Then $(2+c)b^2\cdot2\ell\le n$, $n\le2Dk$ for $n\ge D$, $8Dg\le k$, and $10000g\le n$. For the stars the extra cost in surplus units is at most $1200000g\le\ell$. For the matching, divide the selected mass and its original upper bound by $2^{2k}$ before applying the exact masking inequality. Restoring this factor in the 48th power costs at most $(2^{2k})^{48}\le (1+1/100000)^\ell$. The remaining surplus pays for the same polynomial census of reports as before. The exponent denominator has doubled.

### Global proof map and checks

* [GapCells](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapCells.lean) handles the restoration argument.
* [GapStar](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapStar.lean) and [GapDirect](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapDirect.lean) apply the two estimates after conditioning.
* [GapSpare](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapSpare.lean) bounds the unread part of a history.
* [GapDecay](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapDecay.lean) and [GapCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapCover.lean) combine the estimates into a cover bound.
* [GapProgram](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapProgram.lean) proves the finite statement and absorbs the overhead. [GapHosts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GapHosts.lean) instantiates the graph.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.GapHosts
lake env python3 -B ../../tools/witness-rigidity/replay.py GapHostsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/gap/hosts.py
~~~

The independent check tests 160 parameter choices, verifies the arithmetic with exact fractions, and checks 172,032 combinations of bipartite graphs and partial histories. The same accounting would allow the term for repeated probes in the direct test to reach $1920n$ at the larger reread allowance. This pinpoints a loss of the estimate. It does not imply a matching upper bound on the model.
