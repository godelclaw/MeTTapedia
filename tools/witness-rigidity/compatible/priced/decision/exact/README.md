# Which histories can one decision state replace?

Suppose a policy sees a history and chooses one action. The same policy has to
meet several expected rewards at once. How many memory states does it need in
order to keep *every* attainable profile of guarantees?

In Lean, `DecisionObserver` fixes an array $B_i(x,a)$ including any weights on
histories. There are finitely many histories $x$ and actions $a$, at least
one action, and arbitrarily many requests $i$. Policies may randomize over
all functions from histories to actions. A profile $t$ is attainable if some
such law guarantees expected payoff at least $t_i$ for each request. The
payoff of a pure policy $f$ is $\sum_x B_i(x,f(x))$.

## Exact price test

For nonnegative, finitely supported prices $p$ put

$$V_B(p)=\sum_x\max_a\sum_i p_i B_i(x,a).$$

By `meets_iff`, $t$ is attainable exactly when $p\cdot t\le V_B(p)$ for all
such prices. The independent maximizations evaluate the support function.
The converse uses `JointTest.law_iff` on the finite policy set.
By `transfer_iff`, every attainable profile for $B$ can be attained up to
coordinate losses $\varepsilon$ for $C$ exactly when

$$V_B(p)\le V_C(p)+p\cdot\varepsilon$$

for every such price. The replacement policy can depend on the target profile.

A stochastic observer $K$ sends histories to states $y$. Its new payoff array
is $C_i(y,a)=\sum_x K(x,y)B_i(x,a)$. Transfers compose with additive losses.
A chain of two observations is lossless exactly when both steps are lossless
on their respective arrays (`lossless_compose`).

## A sharp local obstruction

For zero loss, every output support $\{x:K(x,y)>0\}$ must have a common optimal
action at each price. Otherwise, for each action $a$ choose a history $x_a$
in that support and a better action $b_a$. These strict inequalities can all
be retained by matching just the vector of their gaps. Conic elimination leaves
at most $m$ prices for $m$ actions (`Dispute.shrink`, `failure_iff`, `local_test`).

Use the sets $\{x_a:a\in A\}$ of all such conflicts as hyperedges.
Then the minimum number of memory states is the chromatic number of this
hypergraph (`support_test`, `coloring`, `memory`). A color class must contain
no whole edge. Any choice of a positive output per input purifies a lossless
randomized observer. Its actual positive probabilities are immaterial.

Both bounds are sharp simultaneously. Take $m\ge 2$, identify requests and
histories with the actions, charge a unit penalty only for $x=i=a$, and erase
all histories. Every conflict needs all $m$ histories and positive price on
every request (`necessary`, `sharp`).

## Two actions and two requests already suffice for unbounded memory

Let $d_x$ be the vector of differences between the two action rewards at
history $x$. Two histories are compatible precisely when one difference
vanishes, both are nonnegative, both are nonpositive, or they lie on the same
positive ray (`compatible_iff`, `binary_iff`). In the mixed case one compares
prices at which the sum of the two differences has zero weighted score.

For $d_x=(1,-r_x)$ with distinct positive odds, every request taken alone
keeps its full value under *any* observation. Yet every lossless observer
needs at least as many states as histories (`single`, `wager_memory`).
This separates recognizing which action wins for each request alone from
retaining all attainable tradeoffs. It gives no running time bound for a
computation that can revisit its input.

## Relation to prior work and checks

Compare the classical comparison of experiments and its approximate forms
in [Raginsky](https://maxim.ece.illinois.edu/pubs/raginsky_ISIT11.pdf) and
the action restrictions in [Bertschinger and Rauh](https://arxiv.org/abs/1401.3146).
Here the reward array is fixed. The focus is the sharp joint support bound
for its named guarantees, purification and the resulting memory invariant.
The proof uses standard separation and conic sparsification.

Run `python3 -B check.py` here. Direct domination by convex combinations of
coarse policies agrees with the price test on 8,192 binary reward systems
(3,488 lossless). The script also compares 15,625 pairs of signed columns
with sparse price probes and tests 5,456 restrictions of the sharp examples.

From `lean/mettapedia` run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverOdds Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverPaths Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py DecisionObserverAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```
