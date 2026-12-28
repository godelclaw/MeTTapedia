# Which prices detect a loss of decision quality?

With zero loss, [at most one nonzero price per action](../exact) is enough
to witness failure. With positive tolerances, even two actions may require
all requests at once. There is also an exact count of the price directions
needed by a *fixed finite menu* that serves every vector of tolerances.

## From decisions to weighted hypergraphs

Take requests $i$ and weighted groups $e$ of requests. Action $a$ names
one endpoint $r(e,a)$. Repetitions are allowed. Each group with positive
weight has at least two distinct endpoints, and all weights are nonnegative.
All sets here are finite and there is at least one action.

A fine history $(e,j)$ charges $w_e$ against request $i$ only if
$j=i=r(e,a)$. The fine policy can avoid every charge. The observer retains
$e$ and forgets $j$. A coarse action must place the charge somewhere.
At prices $p\ge0$ the difference in optimal values becomes

$$D(p)=\sum_e w_e\min_a p_{r(e,a)}.$$

Write $W(S)$ for the total weight of groups contained in $S$. To preserve
every attainable profile with additive tolerances $\varepsilon_i$ it is
necessary and sufficient that

$$W(S)\le\sum_{i\in S}\varepsilon_i\qquad\text{for every }S.$$

The fine and coarse arrays, including their observation map, are defined
in `ObserverDensityModel`. The proof uses the decision price dual and
`price_test`. Indicator prices give necessity. Sufficiency follows by peeling
off the minimum positive price layer, which contributes that height times
$W(S)$ on its support. The same proof works on any downward closed family
of permitted supports (`sum_layers`, `checks_iff`, `transfer`).
Uniform tolerance must be at least the maximum induced weight per vertex
over nonempty sets (`density`). An empty request space imposes no conditions.

## Exact minimum for arbitrary finite menus

A menu is a **finite** set of fixed nonnegative vectors. Accept a budget
when $D(p)\le p\cdot\varepsilon$ for every vector in the menu.
It is complete if this agrees with actual policy transfer for all
nonnegative budgets.

**Theorem** (`basis`, `minimum`). A menu is complete exactly when it
contains a positive multiple of the indicator of each connected set of
size at least two. Thus the number of these sets is the least possible
size. Here a set is connected if every nontrivial split is crossed by
a positive edge entirely inside it.

* A disconnected inequality splits into two smaller ones. Empty and
  singleton inequalities are automatic.
* To isolate a connected set $S$, split each internal weight equally among
  the actions naming its endpoints. Give every outside vertex more than
  the total weight. The resulting strictly positive budget makes $S$
  tight and every other nonempty set slack. A proper part of $S$ receives
  a positive share from a crossing edge (`exposed`).
* Equality for a nonzero price first forces its positive support to be
  $S$. Subtract the smallest positive layer. A nonzero remainder would
  have a smaller tight support, which is impossible (`Exposes.ray`).
* If the required ray is missing, every nonzero menu test has room to
  spare. Scale the budget down slightly to pass them all while failing
  on $S$ (`discount`, `required`). The separating budget remains strictly
  positive. This last step uses finiteness of the menu.

## One binary observer

Use all ordered pairs of distinct requests with weight one and the two
actions that choose either endpoint. Then $W(S)=|S|(|S|-1)$.
For $n\ge3$, tolerance $n-2$ passes all tests on at most $n-1$ coordinates
and fails the full test (`pairs_test`, `pairs_fail`). Every nonsingleton
set is connected, so the exact minimum menu size is

$$2^n-n-1.$$

This is `exponential` in Lean. The observer has only two actions and a
polynomial size array. The bound counts inequalities in a preselected
menu of prices. It leaves open adaptive testing, other encodings and
arbitrary computation on the budgets. For instance, for this example it
suffices to sort the tolerances and check each initial segment, since
that segment has the smallest sum among sets of its size.

## Prior mathematics and verification

The induced weight is supermodular. The layer argument is the finite
level-set representation underlying density relaxations. See
[Chekuri, Quanrud and Torres](https://chekuri.cs.illinois.edu/papers/densest-subgraph-soda22.pdf).
The connected-set criterion is related to inseparability in supermodular
polyhedra, as discussed by [Queyranne and Schulz](https://web.mit.edu/schulz/www/epapers/queyranne-schulz.pdf#page=6).
Our feasible set is upward closed, with no total-sum equality. The
contribution here is the explicit realization by a deterministic
observation, the comparison with the zero-loss support bound, and the
formal necessity proof against arbitrary finite price menus.

Run `python3 -B check.py` here. Direct orientations agree with both
inequality tests on 10,125 small integer cases. Integer orientations are
only a control, since fractional budgets can require mixing. The script
checks all 2,048 simple hypergraphs on four vertices with edges of size
at least two, their 14,278 connected sets of size at least two, every
nonzero ternary price, and the ordered-pair examples through 12 requests.

From `lean/mettapedia` run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ObserverDensityMinimum
lake env python3 -B ../../tools/witness-rigidity/replay.py ObserverDensityAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```
