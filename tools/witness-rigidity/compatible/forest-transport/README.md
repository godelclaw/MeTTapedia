# A third observation prevents uniform approximation by small populations

A population is a probability law on a finite state space. A plan couples two populations. For reading $i$ let $d_i(x,y)$ be one if the readings differ and zero otherwise. For fixed populations, $W_d$ is the least mean cost among plans. Write

$$
P = W_{\sum_i d_i} - \sum_i W_{d_i}.
$$

This compares fixing one plan in advance with learning which reading matters before choosing the plan. With $k$ equally likely readings the expected saving is $P/k$.

**For every test size $M$ there are three readings on one finite space with maximum $P=2$, yet $P<4/3$ whenever either population has support size at most $M$.** The small test may use arbitrary real probabilities and an arbitrarily large population on the other side. Every cell of each reading has exactly two states. A reading can have many cells.

For two readings, [small uniform tests](../uniform-transport) of size at most $m$ recover the maximum to within $1/m$. With three readings, the additive error can stay above $2/3$ no matter how large a fixed test size one chooses. The example depends on that size.

## General form

For each $k\ge2$ and $M$ a single example satisfies both of the following.

* Opposite uniform populations attain $P=k-1$, the largest possible value.
* For every $1\le m\le M$ and all populations with smaller support size at most $m$,

$$
kP\ \le\ (k-1)(2-1/m).
$$

For arbitrary readings, $P=k-1$ holds exactly when every single reading has the same distribution in both populations and each pair of positive-mass states, one from each population, agrees in at most one reading. Necessity uses a plan agreeing everywhere on one reading and placing positive mass on a prescribed pair that agrees on it. If that pair also agrees on another reading, this plan beats $k-1$.

## Construction and proof

Take two copies of a finite set and $k$ perfect matchings between them. Each matching is a partition into pairs. Arrange that any collection of at most $kM+2$ edges is a forest. For the proof a forest means that one may assign every edge to an incident vertex, using each vertex at most once and avoiding any one prescribed vertex. This prevents parallel edges. Uniform populations on opposite copies agree perfectly under each reading, and each cross pair agrees under at most one.

The construction adds a binary coordinate for each old edge and toggles just that bit on crossing it. Any small set of new edges that projects to a forest inherits an assignment. If it projects injectively, a bit cut isolates one crossing edge. Root the two parts separately, reserving the endpoint on the side away from the original root for that crossing. This increases the assured size by one at every finite step. The construction is an existence proof and can generate very large graphs.

For the upper bound on small tests, first cancel the mass common to the two laws, then renormalize. This never decreases a positive saving and never enlarges a support. The formal cancellation lemma works for **directed** costs with zero diagonal and triangle inequality. Among optimal plans take one maximizing diagonal mass. An incoming and outgoing shipment at the same vertex can be spliced without increasing price, so all common mass can stay put.

After cancellation, only off-diagonal pairs matter. Each vertex of either population has one possible partner per reading. Even when the populations mix the two copies, their graph of possible agreements is covered by the same forest argument. There are at most $km$ active edges. Let $A$ be the sum of the separately optimal probabilities of agreement. A matched edge contributes at most the smaller endpoint mass. Assign the edges to different endpoints and leave out a heaviest state of the smaller support. Therefore $A\le 2-1/m$. A single plan chosen for the best individual reading already earns at least $A/k$ agreements in total. Subtraction gives the claimed inequality.

## Checks and background

The [independent assignment check](checks.py) runs 9,849 pairs of empirical laws on six states, verifying cancellation and the full-saving criterion. On the 14-state Heawood graph, direct enumeration gives maxima $0,1/2,1$ on equal uniform sizes $1,2,3$ and a value of $2$ on the two whole sides.

The graph construction uses classical binary covers. See the discussion of homology covers and walls in [Arzhantseva, Guentner and Špakula](https://www.mat.univie.ac.at/~arjantseva/Abs/CE-not-A.pdf#page=6). Keeping a bit for every edge permits disconnected covers. For the usual metric transport setting see [Villani](https://www.math.ucla.edu/~wgangbo/Cedric-Villani.pdf#page=49). The comparison here concerns simultaneous observation and the support size of witnesses. No priority claim is intended.

The [Lean audit](../../ForestTransportAudit.lean) covers the [ForestTransport modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). Main results are `full_saving`, `cancel_value`, `disjoint_witness`, `arbitrarily_high`, `common_bound`, `obstruction` and `three`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ForestTransportObstruction
lake env python3 -B ../../tools/witness-rigidity/replay.py ForestTransportAudit
python3 -B ../../tools/witness-rigidity/compatible/forest-transport/checks.py
```
