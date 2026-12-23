# Can we reuse the same strategy?

Imagine replacing a system under a working controller. The replacement can have different hidden states, nondeterministic responses and prices. The controller still issues the same actions, reads the same reports and finishes with the same answers. When will **every successful controller still work**?

Four comparisons come apart.

| Observation | What it preserves | What it can miss |
|---|---|---|
| An answer is attainable | Some path can produce it | A strategy must handle all possible responses |
| An action is enabled | It can start a play | Some enabled actions lead only to losing plays |
| The possible costs and outcomes separately | Each individual range | Which outcome incurs which cost |
| An upper price bound on the identical path | All downward price tests on that path | An indistinguishable path may already cover the same liability |

The [strategy model](../contingent) counts actions. The results here also record hidden costs, including ordered, noncommutative products. The word “every” quantifies over finite horizons and plans at those horizons. A plan branches on reports and does not have access to hidden costs.

## A history test for strategy reuse

At a fixed deadline call an action **usable** if some winning plan starts with it. When a plan issues an action, all its continuations must win under the corresponding reports. [Splicing](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PolicyTransfer.lean) replaces a single continuation by any successful one for that report.

Record the public histories of action and report pairs along which each action is usable with the time remaining. At each history record all currently acceptable answers and all usable next actions. A possible action with an impossible report leaves an empty population, which imposes no constraints on its continuation.

**[Exact criterion](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PolicyHistory.lean).** Every winning source plan works on the target if and only if every such source record occurs on the target. For instance, any difference in successful strategies has a witness consisting of one history and one final answer or action. Establishing usability may itself require reasoning about an entire tree.

If the interface includes a neutral exit that always succeeds, every uniformly enabled action is usable. A [single-branch plan](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PolicyProbe.lean) can then test any record by ending immediately on all other reports. Without the exit, a [two-state example](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PolicyGuard.lean) shows why the guard matters. One machine offers a move to a dead end with no answer. The other disables it. Both permit the same successful plans at every deadline. Giving both a neutral exit separates them.

## Which costs must survive?

Attach an ordered view to each hidden state. An outcome and a price form such a view when two records are comparable only at the same outcome, and then by price. A terminal test is downward if passing it at a given view entails passing it at every smaller view. This includes outcome-dependent budgets.

The [monitor theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PolicyMonitor.lean) gives exactly two conditions for transferring every plan under **every downward test**. For each history of uniformly enabled source moves up to the deadline,

1. Each target endpoint must be covered by some source endpoint at the same history whose view is at least as large.
2. While time remains, each action enabled at every remaining source state must be enabled at every remaining target state.

If coverage fails at a view $v$, reject precisely the views above or equal to $v$. With the neutral exit, this single threshold at a single branch suffices. The criterion works without assuming maxima are attained and without a total order.

A one-step adversary can choose any of $m$ outcomes, all with the same public report. Give the outcomes the distinct prices $0,\ldots,m-1$. [All $m!$ assignments](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PolicyPermutation.lean) agree under every price-only test. For outcome-dependent tests, no two distinct assignments even permit one-way transfer. Pointwise domination at equal total price would force equality.

## Execution paths and amortized costs

For a GSLT, each actual step has an action, report and private price. The [path correspondence](../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/StrategicObservation.lean) identifies the residual population with all paths with precisely that public history. Prices multiply in order. The [distinction observer](../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/StrategicPaths.lean) identifies two populations exactly when path coverage and action availability hold in both directions. The choice of a covering path may depend on the whole public history.

A [local sufficient condition](../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/StrategicCredit.lean) uses a carried bisimulation. Its forward match preserves the action. Its backward match preserves both action and report. Every related pair agrees on the terminal outcome. Let $v(r)$ be a potential at relation witness $r$, with $1\le v(r)$. For a target price $g$, matching source price $f$ and successor witness $r'$ require

$$g\,v(r')\le v(r)\,f.$$

The multiplier order matters. Composing two [certificates](../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/StrategicComposition.lean) multiplies the potential of the second comparison by that of the first, in that order. This works over any preordered monoid with monotone multiplication on both sides.

For natural prices, fix one initial term, use the same dynamics and public labels, and suppose the current term and public action–report pair determine the next term. Reports can still be adversarial. Then [transfer at every finite horizon](../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/StrategicAllowance.lean) with an initial source allowance $k$ is equivalent to agreement of all reachable outcomes and the existence of a natural potential satisfying

$$v(\mathrm{start})\le k,\qquad g(x,y)+v(y)\le v(x)+f(x,y)$$

on every reachable edge. The [greatest such potential](../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/StrategicPotential.lean) at a reachable term is the least unused allowance over all paths from the start to that term. This includes systems with arbitrarily many paths and terms.

**Sharp limit.** On a one-action star with constant report and outcome label $b_i$ at leaf $i$, [strategic transfer](../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/StrategicHidden.lean) requires each target charge $g_i$ to be at most $k+f_j$ for some $j$ with $b_j=b_i$. A potential on the identical edges insists on $j=i$. [Those tests coincide for all prices exactly when the labels are injective](../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/StrategicGap.lean). With a single collision, strategic transfer can need zero allowance while the identical-edge certificate needs any prescribed amount.

## Scope and related work

The arguments use established ideas from [alternating and trace-based refinement](https://arxiv.org/abs/1909.13604) and [amortised bisimulation](https://www.cse.iitd.ac.in/~sak/reports/forte2005.pdf). The precise interface here is a finite contingent plan with uniform action availability and adversarial reports. The proofs relate guarded histories, single-branch tests, ordered terminal views and the existing GSLT execution and distinction-calculus definitions. Execution prices are supplied on labeled steps. A syntactic transformation of the language alone does not supply these prices.

Strategy transfer preserves the success of the original plan. It does not construct an optimal strategy, bound the time to find the potential, or establish a complexity-class separation.

## Checks

The [core audit](../../PolicyAudit.lean) lists 44 exports and the [GSLT audit](Bridge.lean) lists 33. From the repository root, run `python3 -B tools/witness-rigidity/compatible/policies/checks.py`. It computes all 38 depth-two plans for each of 12,288 small initial games, compares 119,025 pairs of distinct guarded profiles including self-comparisons and 7,744 pairs with a neutral exit, checks 768 graph and allowance pairs, and exhibits 5,040 incomparable joint price profiles.

From `lean/mettapedia`, run `lake env python3 -B ../../tools/witness-rigidity/replay.py PolicyAudit` for isolated compilation and fresh kernel replay. For the GSLT bridge, build `Mettapedia.GSLT.Dynamics.StrategicGap`, then run `lake env lean ../../tools/witness-rigidity/compatible/policies/Bridge.lean`.
