# When one transport plan works for every tree

A sender and receiver have prescribed probability laws $p,q$ on a finite set. The decision is a **coupling**, a nonnegative table with those row and column sums. Different observers may charge different prices $d(x,y)$ for pairing two points. Write $W_d$ for the least mean price for the given laws.

For a family of tree distances $d_i$ the following are equivalent.

1. For **every** $p,q$ a single coupling attains all the $W_{d_i}$.
2. This holds when $p,q$ are each uniform on a list of just **two** points.
3. No two prices strictly prefer opposite pairings of four points.
4. Every pairwise sum $d_i+d_j$ is a tree distance.

These assertions allow an infinite family and zero distance between distinct points. For a law of finite support on the prices, the equivalent condition on that support is

$$
\mathbb E W_d = W_{\mathbb E d} \quad\text{for all } p,q.
$$

On the left we learn the price and then choose a plan. On the right we commit to one plan before learning it. Equality for **given** laws just requires a common optimizer for those laws.

## Evidence on four points

A tree distance here is a symmetric real table with zero diagonal satisfying the four-point condition. Of the three sums of distances over perfect matchings of four points, the largest must be attained twice. Repeated points are allowed. For prices $d,e$ preferring opposite pairings, write $a,b$ for their positive differences between the two matching costs, each cost being a sum of two entries. Use mass $1/2$ at each source and each target. Then

$$
W_{d+e} - W_d - W_e = \tfrac12\min(a,b).
$$

For a fair draw of the two prices divide this saving by two. The formula works even for arbitrary rectangular cost tables. For trees the third matching ties the more expensive one in each table, so its lead in the sum is exactly $\min(a,b)$.

**The whole sum can hide the evidence.** Split four points into pairs in all three ways. Each price charges 1 between the two members of a pair and 2 across pairs. Each is an ultrametric. The sum is 5 on every distinct pair, also an ultrametric. Every pairwise sum fails the four-point condition.

## Why the test suffices

* A two-way exchange moves equal amounts from $(x,y),(u,v)$ to $(x,v),(u,y)$. An optimal plan admits no strict improvement by such an exchange.
* Root a tree distance at any label $r$. The shared length $h(x,y)=(d(x,r)+d(y,r)-d(x,y))/2$ satisfies $h(x,y)\ge\min(h(x,z),h(z,y))$. At each threshold the labels still present fall into disjoint clusters. Each cluster gives one binary distinction, inside versus outside. A strict improvement for one of these distinctions strictly improves the tree cost. Thus a stable plan can never send positive mass across a cluster boundary in both directions. Its disagreement there is exactly $|p(S)-q(S)|$, the least possible. Summing the cluster costs with the lengths between consecutive thresholds recovers $d$, proving global optimality.
* Only finitely many strict pairing comparisons are possible. Choose one price witnessing each comparison and minimize their sum. With no opposing preference, every strict improvement for a family member improves this sum. The minimizing plan is therefore stable for the whole family.

For binary distinctions on the same labels, the condition just says that no two splits cross, meaning one of their four joint cells is empty. The Lean results also treat binary tests with different source and target predicates.

**Preserving all optimal plans** has a direction. Every optimizer for $d$ works for $e$, for every pair of laws, exactly when every strict pairing preference of $e$ is strict in the same direction for $d$. An indifference of $d$ can otherwise conceal a choice important to $e$.

## Application to a random tree embedding

[Sections 2.1–2.2 of Fakcharoenphol, Rao and Talwar](https://cedric.cnam.fr/~bentzc/INITREC/Files/FM4.pdf#page=4) use a hierarchy with singleton leaves and allow extra vertices for internal clusters. The following implication is formalized against the mathematical statements of two OpenGoat P vs NP library results.

| Input | What it supplies |
|---|---|
| `784d3e7488f2` | A finitely supported law on dominating ultrametrics with expected stretch bounded by $C H_n$ |
| `860a324225ae` | The finite four-point characterization by a labeled weighted simple tree, allowing extra vertices and requiring strictly positive lengths on edges |

`weighted_trees` takes these as **hypotheses**. The implication uses no result imported from the hub. Ultrametrics pass the four-point test. Choose one tree per supported table and push the law onto structures containing the finite size, graph, labeling and weights. Recovering the unique path distances gives **exactly the original law**. Domination of a metric forces the labels to be injective. This conclusion allows labels at internal vertices and general positive edge lengths. It does not impose a rooted hierarchy or dyadic edge lengths.

For base distance $c$, random dominating distance $d$ and expected stretch at most $k$, we get

$$
 W_c \le \mathbb E W_d \le W_{\mathbb E d} \le k W_c .
$$

All the stretch can come from the middle inequality. Take the four corners of a unit square with taxicab distance and send equal masses from the two even corners to the two odd ones. With equal probability group corners by first or second coordinate. Different corners cost 1 within a group and $2k-1$ across groups. For $k\ge 3/2$ both ultrametrics dominate the base metric. The three prices are exactly **1, 1, $k$**. This example tests what follows from the embedding inequalities alone. It makes no claim that a particular random partition algorithm draws these two trees.

## Background and verification

The cut formula for a single tree is classical. See [Evans and Matsen](https://arxiv.org/abs/1005.1699) and [Mathey-Prevot and Valette](https://arxiv.org/abs/2110.02115), especially Lemma 2.2 of the latter for stochastic embeddings of Wasserstein spaces. The distinction between averaging optimized tree costs and optimizing a single plan also matters for [tree-sliced Wasserstein distances](https://papers.nips.cc/paper_files/paper/2019/file/2d36b5821f8affc6868b59dfc9af6c9f-Paper.pdf). This development combines these ingredients with exact simultaneous and directional transfer tests. No priority claim is intended.

The [independent check](checks.py) enumerates all 372 four-label tree tables with entries in $\{0,1,2,3\}$ and all 138,384 ordered pairs. Of these, 78,384 admit simultaneous optima and 22,917 transfer all optima in the indicated direction. Direct assignment tests include ties and repeated labels. They check 892,800 three-shipment permutations for equivalence of exchange stability and optimality.

See the [Lean audit](../../TreeTransportAudit.lean) and [TreeTransport modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). Key results are `best_iff`, `universal_four`, `universal_pairs`, `transfer_iff`, `split_criterion`, `pair_saving`, `exact_average`, `lift_embedding`, `Embeds.transport`, `Embeds.exact`, `Square.tight` and `Square.sharp`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TreeTransportSquare Mettapedia.Combinatorics.WitnessRigidity.TreeTransportCancellation
lake env python3 -B ../../tools/witness-rigidity/replay.py TreeTransportAudit
python3 -B ../../tools/witness-rigidity/compatible/tree-transport/checks.py
```
