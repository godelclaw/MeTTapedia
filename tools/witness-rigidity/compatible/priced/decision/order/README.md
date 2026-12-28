# What does it cost to use the order of the budgets?

Fix the [two-action observer on all ordered pairs](../density). Preserving
all attainable guarantees for $n$ requests at given nonnegative losses $b_i$
means exactly

$$\sum_{i\in S} b_i \ge |S|(|S|-1)\quad\text{for all } S.$$

What the computation may observe about $b$ changes the answer radically.

| Information available | Cost measured | Result for $n\ge2$ |
|---|---|---|
| Only pass or fail of price inequalities | Exact worst-case queries | $2^n-n-1$ |
| Same queries with finite random coins and error rates $\alpha,\beta$ | Optimal worst-case expected queries | $(1-\alpha-\beta)(2^n-n-1)$ |
| A weakly sorted order supplied | Further exact price queries | $n-1$ |
| One of $m$ labels describing possible orders | Price menu of size at most $k$ per label | $m2^k\ge(n!/2)2^{n-1}$, with equality attainable |
| Arbitrary adaptive affine sign tests | Depth $d$ | $3^d\ge n!/2$, even on strictly positive budgets |
| Exact numeric inner products | Reads to reveal every coordinate | $n$ suffice |

The error rates are upper bounds for false rejection and false acceptance,
respectively, are nonnegative and sum to at most one. A price query says
only whether $D(p)\le p\cdot b$ for a chosen nonnegative vector $p$.
Here $D(p)$ is the sum of $\min(p_i,p_j)$ over ordered distinct pairs.

For four requests there are eleven necessary tests. Suppose the known order
is $a,b,c,d$. The three required comparisons are
$b_a+b_b\ge2$, $b_a+b_b+b_c\ge6$ and $\sum_i b_i\ge12$.
It costs nothing extra to forget which of $a,b$ is cheaper. If instead we forget
whether $b$ or $c$ comes second, we also need the pair $a,c$ and pay
for one more test. With numeric probes, four singleton inner products give
all four budgets. Every corresponding singleton pass bit is always true.

## Reachable observations

Call a set of possible budgets stable if thresholding each nonnegative
member to two arbitrary positive levels preserves membership. This allows
ties. For example, any system of weak order comparisons is stable, as is
any union of such systems.

A shape is a strict sublevel set of size at least two of some reachable
nonnegative budget. **Every finite complete menu needs exactly the indicator
directions of the shapes**, up to positive scaling and redundant tests
(`criterion`, `exact_size`). For a relation of known comparisons these
are exactly its downward closed sets of size at least two (`ideal_iff`).

* If a set of size $k$ fails, the set of all $i$ with $b_i<2k-1$ fails too.
  It maximizes $\sum_{i\in S}(2k-1-b_i)$, and
  $m(m-1)-(2k-1)m+k^2=(m-k)^2$. This gives sufficiency even without stability.
* For necessity use two levels, $k-1$ on the target shape and $n^2+1$ off it.
  Exactly one nonempty inequality is tight. The [indicator-ray proof](../density)
  gives a common small discount defeating any finite menu missing that
  direction. Both levels stay positive, so stability makes the example reachable.
* Stability matters. If only the constant budget $n$ is reachable, the
  full set is visible but the empty menu is correct. A discount may leave
  the domain.

## Histories and advice

Pooling histories takes the union of their shapes (`union`). This keeps
the correlation between comparisons. For example, if only the order
$a,b,c,d$ or its reverse is possible, the full menus share their last test,
so five tests suffice. Retaining only comparisons common to both orders
leaves every order possible and costs eleven.

Suppose each history requires exactly one set at each of the same $d$ sizes.
A state serving several histories with $k$ tests can realize at most
$2^{k-d}$ different required families. Fix one family. Encode every other
one by the subset it uses outside this reference. The size of each missing
set tells which reference set to restore. This is the transversal argument
in `alternatives`, independent of any order structure.

If $N$ distinct families must be covered by $m$ states, possibly with overlap,
then $N2^d\le m2^k$ (`advice`). One state per distinct family attains equality
(`attainable`). Thus the optimum of $\log_2 m + k$ is $\log_2 N + d$.
This charges log cardinality. A fixed-length binary register would round
up. The bound need not describe the entire tradeoff at a prescribed $m$.

For all permutations of $n$ requests, each family contains one initial set
of each size from two to $n$. Exactly two permutations induce the same
family, by exchanging their first pair. Thus $N=n!/2$ and $d=n-1$
(`pair_iff`, `number`, `order_charge`, `order_optimal`). A label covers
whole weak-order regions. The argument does not grant advice depending
arbitrarily on the magnitudes or the correct answer.

## Adaptivity and randomness

Any feasible budget follows the all-pass path. Unfolding a shared deterministic
computation into a tree for this cost preserves its number of queries on
each run. Internal computation on earlier bits is unrestricted.

For one shape, take every query on every all-pass path for a finite
distribution of trees, except queries having precisely that support.
A single discounted budget is infeasible and passes all the retained
queries. A seed whose all-pass path avoids that support has the same output
on this budget as on every feasible input. Hence the probability of
hitting each required support is at least $1-\alpha-\beta$ (`coverage`).
Summation gives the lower bound on **every feasible input** (`expected_lower`).
The bound is sharp. Reject immediately with probability $\alpha$, accept
immediately with probability $\beta$, and otherwise run the complete
deterministic test (`sharp`). The sharpness construction also bounds
the expectation from above on every infeasible input. This measures
expectation over coins, with no distributional assumption on inputs.

## Paying for the order

`after_sort` uses a sorted permutation and checks at most $n-1$ prices.
`coordinate` shows why a numeric response changes the query model.
Combining ordinary comparison sorting and prefix sums gives the familiar
$O(n\log n)$ comparison upper bound. The Lean result starts from the
mathematical sorted order and bounds the subsequent probes.

For the converse, `Protocol` permits any affine function of the budgets at
each node chosen using the entire previous ternary sign transcript. Its
output can be an arbitrary function of that transcript. For each permutation
assign the positive budget values

$$1,1,4,6,8,\ldots,2(n-1)$$

in that order. Every nonsingleton prefix is tight and every budget so formed
is feasible. Two tight sets of equal size in any feasible budget coincide,
by the strict gain in the sum of squared sizes under union and intersection.

If two such inputs have the same transcript, extending the line from one
just past the other preserves all affine signs, including zeros. Positivity
also persists. The extension must remain feasible. Every tight inequality
at the second point must then be tight at the first one too. The transcript
therefore determines the entire family of required tests. This proves
`protocol_lower`. Even a possibly noncausal partition into affine sign cells
must distinguish the $n!/2$ records (`transcripts`).

The proof follows the face-counting approach of
[Yao and Rivest](https://people.csail.mit.edu/rivest/pubs/YR80.pdf).
For order inequalities and indicators compare
[Stanley on order polytopes](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf#page=4).
The specific link here is that the same quotient of orders counts the
optimal advice records, the needed price directions within each record and
the positive input profiles separated by affine transcripts. The lower
bounds do not apply to unrestricted nonlinear tests or general Boolean circuits.

## Checks

Run `python3 -B check.py` here for all 4,096 pools of four-label records,
4,096 directed comparison systems with 361,984 admitted budget cases,
eleven tests of missing directions against nonbinary prices, 5,488 depth-two
adaptive protocols on three requests, and positive boundary profiles through
seven requests. From `lean/mettapedia` run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureAffine
lake env python3 -B ../../tools/witness-rigidity/replay.py OrderDisclosureAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```
