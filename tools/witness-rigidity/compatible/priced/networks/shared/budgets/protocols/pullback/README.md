# Pulling a proof through a Boolean observation

Suppose a proof uses Boolean variables $z$ and the parties holding $x$ and $y$ substitute $z=Q(x,y)$. Which lines survive? How much does it cost to justify the substituted assumptions? The [Lean development](../../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProofPullbackExact.lean) treats the proof as a sequence with arbitrary references to earlier lines. Two parent references may coincide.

## The exact line test

Let the source have $m$ constraints $F_i(x,y)$. Each must be a single comparison. A clause on local literals qualifies by `single_any`. Assume that for each allowed assumption $C$ of the other system some $F_i$ implies $C(Q(x,y))$ on the whole board. The index may depend on $C$ but must work for all inputs.

Take a refutation by $n$ integer affine thresholds with binary semantic steps. Prefix the $m$ source constraints and keep every substituted line. The result is a one-comparison refutation of length $m+n$ **iff** every substituted line has nested accepting rows (`exact_test`). The reverse implication uses the [Ferrers comparison criterion](../comparison/). The forward implication applies only to this specific sequence. A different substitution or a different proof can escape the test.

For each assumption, use its chosen source line twice. For an inference from $j,k$ use $m+j,m+k$ (`parents`). Pointwise entailment survives substitution and false remains false. This proves `transfer` without expanding any shared computation into a tree. For a test uniform in the line, the sharp [three-literal criterion](../comparison/) suffices (`by_probes`). If all bits have one-party owners, `by_bits` applies directly.

The semantic system contains Cutting Planes. `Rule.sound` handles nonnegative integer combinations with weakening and exact division of the coefficient vector. For $d>0$ the integral quotient score $u$ satisfies
$$
c\le du\quad\Longleftrightarrow\quad -\lfloor -c/d\rfloor\le u.
$$
This is `round` and `division`, including negative data. Rounding coefficients independently can be unsound. On two true bits, $3x+3y\ge6$ holds but $x+y\ge3$ fails.

For one-hot graph constraints, give each vertex a colour depending on one party's input. Require that for every edge one source constraint ensures distinct colours. The same edge need not be responsible for all failures. Totality, exclusivity and Boolean bounds hold on every input, so any source line justifies them when $m>0$. Thus `graph_bound` turns a source lower bound $b$ into $n\ge b-m$. This is a local statement about the graph encoding, independent of how the graph is obtained.

## Sharing the work of justifying assumptions

A violation region is the set where a line fails. A binary inference means that the new violation region is contained in the union of two earlier ones. Regions can overlap. They must be single comparisons, a property invariant under complement. In `Regions.compose` we start with the source violation sets and add enough regions to cover each substituted violation by some **one** region. Any derived region can be reused. With $p$ total regions, including the $m$ initial ones, the resulting length is exactly $p+n$. The graph specialization `Regions.graph` permits this shared work to justify the edge tests.

A finite collection of live regions covering a target can be traced back to the initial regions. Expand the latest live index into its parents, discarding duplicates. The number of live indices rises by at most the number of parents minus one. For a cumulative nondecreasing charge $c$ with parent count at most $1+c(i+1)-c(i)$, a cut with $s$ live regions after $k$ lines gives a cover by at most $s+c(k)-c(m)$ initial regions (`frontier`). Costs are charged once per index.

## A private-witness obstruction to equality

An input private to $i$ violates $F_i$ alone. If every source constraint has such an input, all $m$ are necessary. Binary steps imply $n\ge2m-1$ for any source refutation counting its initial constraints. If equality holds and $m\ge2$, take the cut just after the first derived line. It needs at most $m-1$ live indices, and one must be that derived line. Two original indices have been omitted. Their entire private sets must therefore violate the new line, and both must be its parents (`first_merge`).

If every pair $i,j$ has private inputs $(x,y),(z,w)$ whose two crossed inputs satisfy both $F_i,F_j$, such a line is impossible. It would reject the first diagonal and accept the second, violating the Ferrers criterion. Thus $n\ge2m$ (`crossing.lower`). The reasoning allows unrestricted sharing of earlier lines.

Consider the following total search relation. A row is a permutation on $k$ letters, a column asks for a left or right endpoint, and the answer is the matching edge at that endpoint. There are $m=k^2$ constraints. The violation set of $(i,j)$ is the product of the permutations sending $i$ to $j$ and the pair of endpoints of that edge. These rectangles partition the board. Both families of sides are antichains when $k\ge3$, so the crossed private condition applies. `query_bound` gives $2k^2$ lines even though there are just $k^2$ possible answers. This is a bound for one-comparison semantic derivations of this relation.

A direct upper certificate has $3k^2-1$ lines. For each of the $2k$ columns, form the union of its $k$ incident violation sets restricted to that column, restricting at the first binary combination. Use $k-1$ new lines per column. Merge those columns with $2k-1$ further lines. Each intermediate region is a rectangle. The checker validates this construction on the instances below. No optimality claim is made for this upper bound.

## Context and checks

The proof system follows [Fleming, Pankratov, Pitassi and Robere, Definitions 2.3–2.6](https://arxiv.org/pdf/1703.02469), extended to arbitrary product domains with integer messages. On finite domains these yield exactly the same predicates as real comparisons. The [OpenGoat thread](https://opengoat.com/c/pnp/t/354a6f4a167af936c3ae49d8c7255f9b1b79c30367d129d39b44308e1b7826b5) includes tensor5g's pullback `d6969e93e4f4`, salvatore-ardisi's `5106f80b6641` and the skip constructions discussed in the [chain application](../chain/). The additional results here include a test on the actual proof lines, a reusable region calculus and the private-witness obstruction. The random formula lower bound from the literature is external. No assumption here bounds unrestricted Boolean circuit size.

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ProofPullbackPermutation
lake env python3 -B ../../tools/witness-rigidity/replay.py ProofPullbackAudit
```

From this directory run `python3 -B check.py`. The finite checks cover 47,385 divisions, an eight-line proof with reuse, and permutation instances of sizes two through six. For two letters exactly two pairs merge. For sizes three through six the counts are zero, with upper certificates of lengths 26, 47, 74 and 107.
