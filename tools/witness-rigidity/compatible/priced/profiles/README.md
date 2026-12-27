# Distinct rows can outgrow rank on balanced colouring cuts

A prefix can be summarized by the set of suffixes it accepts. How much more information does it take to name that set than to communicate through a linear space? For the compatibility matrix of proper three-colourings, the numbers of states can differ by an exponential factor.

The [weighted construction](lifts) raises the achievable base to every $1\le c<(3/2)^{57/92}$, including $1.28558$. The fully subdivided construction below gives a shorter proof of a first separation.

**Theorem.** Write $D$ for the number of distinct nonzero rows and $r_K$ for rank over a field $K$. For every $1\le c < (3/2)^{3/5}$ and all sufficiently large $n$, there exists a simple graph with a cut of sizes $\lfloor n/2\rfloor,\lceil n/2\rceil$ such that, simultaneously over every field,

$$
0 < r_K,\qquad D \ge c^n r_K .
$$

In particular one can take $c=1.27$. Conversely, at every cut of sizes $a,b$,

$$
D \le r_K\min(2^a,3^b).
$$

This gives bounds for the [OpenGoat extremal question](https://opengoat.com/c/pnp/t/6c6d1779a01cdee1298eacb0652e41758447cdd13517201a4f23ebd21b29aa0f). The exact maximum remains open. The field can matter even for one edge, where the three-by-three matrix has rank two in characteristic two and rank three otherwise.

The matrix has one row and column per colour word on the respective sides. An entry is one precisely when the combined colouring is proper. Deleting internal violations removes only zero rows or columns. Colours are labelled. The cut is part of the instance. Optimizing over all vertex orders is a different question.

## A small example

Take the cycle on $0,\ldots,9$ with chords $04,27,59$ on the right. Attach one left leaf to each right vertex. Direct enumeration gives 31,704 distinct nonempty rows and 300 nonempty columns. The ratio is at least $105.68$ since the rank cannot exceed 300. For comparison, one right vertex with two left leaves has six nonempty row types on three columns of rank three. Repeating that star gives base $2^{1/3}$ per vertex. Already $105.68^3>2^{20}$.

The 20-vertex example also has binary rank 300. These small counts are computational checks. The asymptotic proof below is independent of them.

## The upper bound from representatives

Choose a minimum subfamily of columns meeting every nonempty row. Each chosen column has a private row. This gives an identity submatrix after permutation, so at most $r_K$ columns suffice. The argument works with any nonzero weights on the support. In fact the representative theorem bounds the number needed by the maximum induced matching.

For a fixed chosen column $y$, count the distinct supports of rows meeting $y$.

* On the left, each vertex with a crossing edge avoids the colour of one fixed right neighbour. One bit per active vertex suffices. Other left vertices have no effect on a row known to meet $y$.
* On the right, the colours seen across the cut at any active vertex form a nonempty subset of the two colours different from its own colour in $y$. This gives at most three possibilities. Knowing these subsets determines the entire row.

Use the smaller code. [ProfileBound.lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileBound.lean) proves the local coding bound for arbitrary relations. It applies to cuts with arbitrary within-side feasibility predicates. [ProfileGraph.lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileGraph.lean) specializes it to actual graphs.

## The lower bound

Start with a high-girth bipartite cubic graph with $2h$ vertices and $3h$ edges. Subdivide every edge once. The $5h$ vertices of this subdivision lie on the right. Place their $5h$ private leaves on the left. The two sides together have $10h$ vertices.

The prefix word $x$ excludes one colour at each right vertex. The resulting two-element lists determine the row. Call the lists full if every entry of every list occurs in some proper colouring respecting all lists. Different full lists give different nonempty rows, since their coordinate projections recover all the lists.

### Many lists are full

A literal chooses one allowed colour at a vertex. Choosing colour $i$ forces the other option at any neighbour whose list contains $i$. Replacing each literal by its opposite reverses implications. If no literal reaches its opposite, the closure of any one literal is consistent. From any consistent closed set, an unassigned literal and its closure can be added. A conflict with an existing literal would already force the opposite of the proposed literal. Thus every option extends individually.

An immediate return in an implication path restores the starting literal, so it can be deleted. In a graph of sufficiently large girth, reaching the opposite therefore requires a propagating segment of $2m$ steps starting and ending at original vertices. We forbid these segments. [ProfileStraight.lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileStraight.lean) and [ProfileFull.lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileFull.lean) also handle paths starting or stopping at a subdivision vertex.

Each segment visits $2m+1$ distinct sites. With the incoming colour fixed, there are two choices of outgoing colour, each fixing the excluded colour. There are three possible initial colours. The fraction of words permitting propagation is at most $3(2/3)^{2m+1}$, even subject to any restrictions outside the segment.

Each site is in at most $3\cdot 2^m(m+1)$ tested segments. Use a reduced word in three edge labels and mark which of its $m+1$ original vertices is the site. For a subdivision site, use the endpoint of parity zero. The label word and this position determine the starting vertex.

Write $F(S)$ for the number of words on all sites that avoid the forbidden segments contained in $S$. A deletion induction gives $F(S)\ge \rho F(S\setminus\{v\})$ for each $v\in S$, provided

$$
3\cdot 2^m(m+1)\cdot 3(2/3)^{2m+1}\le (1-\rho)\rho^{2m}.
$$

Indeed each newly forbidden segment contains $v$. Removing its other $2m$ sites costs a factor at most $\rho^{-2m}$ by induction. Apply the fraction bound to the remaining restrictions and sum over incident segments. This is the [Rosenfeld counting argument](https://graphcoloringmethods.com/GraphColoringMethods.pdf#page=208), related to the general framework of [Wanless and Wood](https://arxiv.org/abs/2008.00775). [ProfileCounting.lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileCounting.lean) gives a reusable lemma for tests on a common space. [ProfilePropagation.lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfilePropagation.lean) proves the path bound by coordinate rotations.

For any $\sqrt{8/9}<\rho<1$ the inequality holds for all large $m$. Hence there are at least $(3\rho)^{5h}$ distinct nonempty rows.

### Few columns suffice

Each original edge has one choice at its subdivision vertex if its endpoints differ, two if they agree. Count pairs consisting of colours on the original vertices and a subset of the monochromatic edges marked. For a set $S$ of edges allowed to carry marks, write $Z(S)$ for this count. At the full edge set it counts proper right colourings. This is a three-state ferromagnetic Potts model. For background on limits on locally tree-like graphs see [Basak, Dembo and Sly](https://arxiv.org/abs/2312.16008). The proof here uses a finite injection and applies to every intermediate edge set.

Adding an edge multiplies the count by one plus the probability that its ends agree, in the uniform distribution on the old pairs. When its ends are disconnected by marked edges, rotating just one marked component shows that one third of such pairs agree. Connection would require a long marked path.

**Five copies.** Fix two spokes at one original vertex, requiring both to be marked. The two neighbours have the colour of the centre. Make four copies by independently retaining or clearing those two marks. In a fifth, clear all three marks and change the centre to one of the other colours, encoding the previous third mark. The first neighbour still carries the old colour. One can tell which copy was used and reconstruct the input. All marks outside the star survive. See [ProfileStar.lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileStar.lean).

A fixed simple path of $2t$ edges is therefore fully marked with probability at most $5^{-t}$. Group consecutive edges in pairs and apply the injection while requiring the remaining edges. The remaining path avoids the centre of the current pair. No independence is required.

For girth greater than $2t$, a connection across a missing edge contains such a path starting at a specified end. There are at most $3\cdot 4^t$ possible prefixes. Each edge insertion thus multiplies $Z$ by at most $4/3 + 3(4/5)^t$. Starting with the $3^{2h}$ unrestricted root colourings gives

$$
r_K \le 3^{2h}\bigl(4/3+3(4/5)^t\bigr)^{3h}.
$$

[ProfileCluster.lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileCluster.lean) and [ProfilePotts.lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfilePotts.lean) carry out this estimate.

### Taking the rate

The ratio lower bound per ten vertices tends to $3^5/(3^2(4/3)^3)=(3/2)^6$. Fix the desired rate strictly below the tenth root, then choose $\rho$ close to one and $m,t$ sufficiently large. The required graph is finite. We use involutions on reduced words in a ball, then act on the permutation group and take a bipartite double cover. See [Biggs, sections 6 and 8](https://doi.org/10.37236/1386) for the group construction and [ProfileTree.lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileTree.lean) for the explicit action.

For all large sizes, take tagged copies and pad with fewer than one block of isolated vertices divided between the two sides. The slack in the rate absorbs the padding. The required starting size can be enormous. [ProfileBlocks.lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileBlocks.lean) proves the finite inequality and [ProfileRate.lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileRate.lean) proves the quantified limit statement.

## A two-sided estimate for other graphs

[Local comparison inequalities](mixing) give upper and lower bounds on the number of proper right colourings under a weighted condition on directed edges. They allow different spacing between branch vertices.

## A sharp criterion for private leaves

With $N$ right vertices before padding, the [forest theorem](forests) characterizes when binary rank and ordered representative width attain $2^N$. This happens exactly for forests. The [list recovery theorem](recovery) shows that the distinct row count reaches $3^N$ exactly for bipartite pseudoforests. This restriction [costs an exponential factor in the attainable ratio](gap) even compared with a single sequence on which the distinct row count has maximal exponential growth. For a connected right graph, even constant prices give at least two thirds of the number of proper right words.

[Arbitrary positive leaf multiplicities](marks) give a more general threshold. A right vertex with two or more leaves is marked. For $k$ marks the full row count $3^N 2^k$ requires a bipartite pseudoforest with every marked component a tree containing exactly one mark. Full binary rank $3^k2^{N-k}$ further excludes unmarked cycles. Every component with a mark allows full isolation of its proper colourings, even in the presence of cycles.

## What this measures

The logarithm of $D$ measures the message needed to identify a nonempty residual language exactly in this order. The logarithm of rank measures the dimension cost of a linear representation on a logarithmic scale. A linear combination can represent many distinct residuals. Converting a count of residuals directly into the same lower bound on linear width can lose an exponential factor. Even here the argument gives no unrestricted circuit lower bound or separation of P and NP.

## Verification

Run the following from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ProfileRate
lake env python3 -B ../../tools/witness-rigidity/replay.py ProfileAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/profiles.py
```

The [audit](../../../ProfileAudit.lean) names 121 results. The [independent checks](../profiles.py) compare implication closure with the actual extensions in 5,184 four-vertex list instances. They also check the five copies for all three-colour neighbourhoods and the exact edge-insertion identity in 24,576 cases on the cube. For the finite rate test they use rational arithmetic with $\rho=299/300$, $m=200$ and $t=30$. The displayed decimal root is informational.
