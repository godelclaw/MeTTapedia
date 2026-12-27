# Can we recover the lists from all proper colourings?

At each vertex of a finite simple graph $H$ forbid one of the three labelled colours. Write $x$ for the word of forbidden colours and $R(x)$ for the set of proper colourings avoiding $x$ pointwise. When is every $R(x)$ nonempty and when do these sets tell us exactly which lists were supplied?

**Theorem.** Both properties hold together if and only if each connected component is a tree or has exactly one cycle of even length. Equivalently, $H$ is a bipartite pseudoforest.

For the cut obtained by putting $H$ on the right and attaching one left leaf to each right vertex, $D=|\{R(x)\mid R(x)\ne\varnothing\}|$ counts distinct nonempty rows. There are $N$ right vertices before any isolated padding. The [classification](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ListBranchClassification.lean) gives

| Property | Exact condition on $H$ |
|---|---|
| $D=3^N$ | Bipartite pseudoforest |
| $D=3^N$ with rank below $2^N$ in characteristic two | Bipartite pseudoforest containing a cycle |
| Rank $2^N$ in characteristic two | Forest |
| Worst-case minimum representative size $2^N$ for fixed linearly ordered prices | Forest |

The last two rows use the [forest theorem](../forests). Thus a distinction can survive every test for equality of rows even when the linear representation and witness requirements shrink. For the square there are 81 rows, rank 15 in characteristic two and maximum induced matching 13.

## A separating example

On $K_{2,3}$ put the two vertices of degree three first. The forbidden words $10012$ and $01012$ both give precisely $22100,22101$. The three common neighbours omit all three colours between them. The first two vertices must agree, since otherwise one of the three neighbours has no colour. Exchanging the first two exclusions changes nothing. All 243 words have a solution, with only 225 distinct sets of solutions.

The [Erdős–Rubin–Taylor theorem on 2-choosability](https://old.renyi.hu/~p_erdos/1980-07.pdf#page=8) allows arbitrary two-element lists and asks for existence. Its connected cores include $\Theta_{2,2,2m}$ as well as a point and even cycles. Here the palette is fixed to three colours and we also ask for recovery. The example is $\Theta_{2,2,2}$. The proof below deals directly with the fixed palette. It neither assumes the general choosability classification nor infers recovery from existence.

## Why an even cycle remembers every list

A leaf can be restored after its neighbour has been coloured. Projecting the set of solutions back down therefore recovers the old set. After fixing one old solution, two different leaf exclusions are distinguishable because at most one equals the neighbour's colour. The [leaf lemma](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DistinctGraphLeaf.lean) also covers isolated vertices. Independent components combine by products of nonempty sets. The essential case is a cycle.

On a path with prescribed ends, an incoming colour leaves one or two choices at the next vertex. If two choices are available, fill the rest backwards and choose the one differing from the following colour. Consequently failure propagates only through forced choices. Two different failed incoming colours traversing the same list must be exactly its two colours, and they exchange places. For existence, try both initial choices around an even cycle. Failure of both would force every list to equal the first. Alternation on the even cycle then succeeds.

Now suppose $R(x)=R(z)$ and fix a common colouring $y$. At a changed site $v$, where $x_v\ne z_v$, the common colour $y_v$ is the third colour. Starting at $v$ with $z_v$ for the first assignment must fail, as must starting with $x_v$ for the second.

1. On a consecutive interval of unchanged sites beyond $v$ both failures propagate. Each such site excludes $y_v$. If there is no further change the interval has odd length and we can alternate through it, a contradiction.
2. Otherwise let $w$ be the next changed site. If the interval is nonempty, propagation from $w$ backwards gives $y_w=y_v$. At $v$ choose one of the two alternative starts avoiding the fixed neighbour on the other side. Alternate through the interval and keep $w$ and the remaining sites as in $y$. This completes one of the failed starts. Thus the [next site must change](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CycleListsGap.lean).
3. Two adjacent changed sites cannot have the same $z$ exclusion. If they did, their two distinct $y$ colours would be the two remaining colours. At either site changing just that site to the common exclusion would satisfy its $x$ list. This must fail, so its other neighbour must already have that excluded colour. Now [swap the two colours](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CycleListsSwap.lean). This satisfies $z$ and violates $x$.

Consequently any change propagates all the way around and makes $z$ itself a proper colouring differing everywhere from $x$. Then $z\in R(x)$ and $z\notin R(z)$, a contradiction. See the [cyclic induction](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CycleListsPropagate.lean).

## Why branching inside the core loses a distinction

Existence for the constant exclusion gives a bipartition. Two further tests suffice to disprove recovery. If constraints away from a vertex force one colour there, either of the other colours can be excluded with the same effect. If constraints away from a pair force the two vertices to agree, exchanging their exclusions has the same effect. These tests remain valid if no solution survives.

A [path with at least two internal vertices](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ListObstructionSegment.lean) can forbid any one prescribed pair of endpoint colours using only exclusions inside. Choose successive colours with neighbouring colours different, from the first prescribed colour to the second. At each internal site allow exactly the previous and current colours. The first endpoint forces each successor and rules out the final prescribed colour. With fewer internal vertices one can still forbid some final colour given any starting colour.

* **Two cycles.** At a common vertex, forbid one colour by each cycle. For disjoint cycles joined by a path, forbid colour 1 at the first anchor. Arrange that colour 2 there would exclude colour $b$ at the second anchor. Use the second cycle and an exclusion at its anchor to rule out both alternatives to $b$.
* **Three internally disjoint paths.** Their parities agree. For even paths use the three different constant pairs, one per path. Distinct endpoint colours would belong to one pair and violate alternation along that path. For odd paths reserve the shortest for the constant pair $\{1,2\}$, ruling out equal endpoints from this pair. The others have at least two internal sites each and can rule out $(1,2)$ and $(2,1)$. Exclude 0 at the second endpoint. The first endpoint is forced to 0.

The [extraction proof](../../../../../../lean/mettapedia/Combinatorics/WitnessRigidity/ListBranchSparse.lean) takes an induced subgraph of minimum degree two. At a cycle vertex with a third edge, follow that edge and keep moving without immediately reversing until the first return to a seen site. Returning to the start, another cycle vertex or a new path vertex gives exactly the three configurations above. Thus each cycle in this subgraph is isolated. Removing it preserves minimum degree two on what remains. This proves the formal sparsity condition that each induced subgraph of minimum degree at least two has maximum degree at most two.

## Verification

[Independent checks](recovery.py) inspect all 33,868 labelled graphs on zero through six vertices. All lists extend on 5,325 graphs. Exactly 4,940 pass both tests. The graph criterion uses component edge counts and a two-colouring.

A second check treats cycles as finite automata. Rotate to a difference and relabel its exclusions as 0 and 1. For each direction of comparison store a table indexed by first and current colours. Entries 0, 1, 2 mean impossible, reachable, or reachable with a violation of the other assignment. Take maxima over possible previous colours and close only at differing boundary colours. The transition and closing tests are monotone in all 18 entries. Consequently it suffices to keep the minimal tables at each parity. The program checks coverage of the start, closure under all nine input pairs and a distinguishing solution at every even state. The invariant has 156 even and 152 odd minimal states. This check is independent of the structural proof in Lean.

Run from the Lean project directory. The [cycle](../../../../CycleListsAudit.lean), [graph](../../../../DistinctGraphAudit.lean), [obstruction](../../../../ListObstructionAudit.lean) and [branching](../../../../ListBranchAudit.lean) audits list 33, 36, 24 and 20 results respectively.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ListBranchClassification
lake env python3 -B ../../tools/witness-rigidity/replay.py CycleListsAudit DistinctGraphAudit ListObstructionAudit ListBranchAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/profiles/recovery/recovery.py
```

This describes one family of fixed cuts. An algorithm may change the observation order, choose a different encoding, or share work across many cuts. The theorem supplies no unrestricted circuit lower bound.
