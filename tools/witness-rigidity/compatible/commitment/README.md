# Tests for the cost of committing early

Let $k$ observers use real prices $d_i(x,y)$. For populations $p,q$ on two finite spaces let $W_d$ minimize expected price over plans with those marginals. The penalty for choosing one common plan before learning which observer will judge it is

$$
P(p,q)=W_{\sum_i d_i}(p,q)-\sum_i W_{d_i}(p,q).
$$

A suite of population pairs is complete if it attains the largest possible penalty for every family of prices. The common price here is required to equal the sum of the others.

## The exact least suite

Suppose there are at least two observers and at least two states on each side. The unique least suite consists of [pinned pairs](../rational-transport) **except pairs of point masses**. Recall that $k$ categorical readings pin a pair when it is the only pair of probability laws making each reading's label distribution agree across the two sides. Pairs of point masses have penalty zero for every family of prices.

For two observers the essential pairs are precisely **two uniform subsets of the same size, at least two**. On $a$ and $b$ states the number of required tests is therefore

$$
\sum_{j=2}^{\min(a,b)} {a\choose j}{b\choose j}.
$$

The [two-price uniform witness theorem](../uniform-transport) gives one direction. For the other, choose two matchings between the subsets differing by a cyclic shift. Any family of plans on just those edges with common marginals forces equal weights all the way around the cycle. The result `covers_iff` also characterizes the suite for independently chosen common prices by preservation of arbitrary feasible plan supports.

If the two spaces are nonempty but one is a singleton, or if there is just one observer, every penalty vanishes. A single arbitrary test then suffices. The formal `tests_iff` keeps a nonemptiness condition, and `least` discharges it in the nontrivial case.

## The exposing prices

Take readings that pin an essential pair. On every left-right edge some reading must disagree. A fully agreeing edge would itself give an agreeing pair of point masses. **Divide a unit charge equally among exactly the disagreeing observers on that edge.** Every common plan now costs one. The individual plans can all cost zero precisely when the label distributions agree for each reading. Thus the original pair uniquely maximizes the penalty, with value one.

This proves necessity even for nonnegative prices summing pointwise to one, with entries drawn from $0,1,1/2,\ldots,1/k$. Sufficiency holds for arbitrary real prices by the support-preserving reduction for independently chosen common prices. An equivalent test of completeness uses just the existence of solutions to categorical agreements with no fully agreeing edge.

## Sharp resolution for finite lists

Suppose both populations are represented by equally weighted lists of the same length at most $m$. For the prices above any pair different from the pinned one has

$$
1-P \ge \frac1{km}.
$$

Some label distribution differs by at least one entry. Disagreement in that reading costs at least $1/k$ per unit. More generally, if such a suite comes within **strictly** less than $1/(km)$ of one for every feasible system of separated readings with these prices, it is complete for all real prices.

For every $k,m\ge2$ the threshold is sharp for a single exposed pair. Use $m+1$ states on each side. One observer asks for the cyclic shift by one. The other $k-1$ observers ask for the identity. Perfect individual agreement forces uniformity on the full cycle. Retain the first $m$ states with equal weights on both sides. The identity still works. For the shift, the wraparound jump is the only mismatch. Every observer disagrees on that jump, so the shift observer pays just $1/k$ there. The total loss is exactly $1/(km)$.

## Checks

The [integer assignment check](checks.py) isolates every one of the 22 essential uniform pairs on 4 by 3 states among uniform tests. It also checks 111,000 list pairs on cycles of three through six states, with two, three, five and eleven observers.

See the [Lean audit](../../CommitmentAudit.lean) and [Commitment modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). Main results are `single_out`, `tests_iff`, `least`, `restricted`, `covers_iff`, `two_tests`, `unavoidable`, `every_test`, `Ring.lower` and `Ring.sharp`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.CommitmentSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py CommitmentAudit
python3 -B ../../tools/witness-rigidity/compatible/commitment/checks.py
```
