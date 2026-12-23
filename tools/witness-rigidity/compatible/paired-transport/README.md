# Exactly how much a small test can certify for pair observations

Take $k\ge2$ readings on the same finite state space. Each reading partitions the states into cells of size **at most two**. For two laws $p,q$, a plan is a coupling of them and $W_d$ is its minimum possible mean cost for price $d$. For unit disagreement prices $d_i$ write

$$
P = W_{\sum_i d_i} - \sum_i W_{d_i}.
$$

The quantity is summed over readings. We consider systems in which some pair of laws attains the largest possible saving $k-1$.

## Exact guarantee

For every real $c$, the following are equivalent.

1. There is a bound $M$ depending only on $k,c$ such that **every** such system admits a test with $P\ge c$ on equally sized uniform subsets of size at most $M$.
2. There is such a guarantee with arbitrary real weights, even if only the smaller support needs to have size at most $M$.
3. $c<2(k-1)/k$.

For three readings the threshold is $4/3$, for four it is $3/2$. In each case the inequality is strict. The [high-girth examples](../forest-transport) give the obstruction even to the weighted guarantee. This page gives the matching positive result.

## Why the example captures the full class

Full saving holds exactly when every single reading has identical laws and no positive cross pair agrees twice. Thus the supports are disjoint. Every positive point on the first side has a partner on the second side with the same reading. The two-state cell bound forces this partner to be unique in both directions. Each reading induces a perfect matching of the two supports, and these matchings have no edge in common.

Conversely, an embedded family of $k$ disjoint perfect matchings suffices. For each reading its matched pairs must be precisely the nonsingleton cells on the embedded states. Uniform laws on the two sides already achieve full saving. The embedding lemma verifies that all uniform tests retain their costs when placed in a larger space.

## A quantitative construction

For an integer $r\ge1$, put $m=kr+1$ and $\ell=(k-1)r+1$. There is a uniform test of size at most

$$
B=\max\{m,\;rk\ell+r,\;2\ell\}
$$

per side with $P\ge 2r(k-1)/m$. For a matching model with at least $B$ vertices per side, one can take **exactly** $m$ states per side. In smaller models use both entire sides.

* Choose $r$ centers on the left. From one left vertex, follow the first matching across and the second one back. Choose centers closed under this permutation except for at most one possible exit. Their $kr$ incident edges have at most $\ell$ distinct right endpoints. Complete those endpoints to a set of $\ell$ leaves.
* Repeat on the left, avoiding all centers adjacent to the first set of leaves. At most $k\ell$ starts are forbidden in one step and at most $rk\ell$ are forbidden for a run of length $r$. There is room for the second batch. The leaf sets can be made disjoint.
* Put the first centers with the second leaves in one test population, and the second centers with the first leaves in the other. Each reading separately can match all $2r$ centers. In a common plan every agreement uses a center, and a cross pair agrees at most once. Thus at least $2r(k-1)$ agreements are lost per $m$ shipments.

The proof also gives **exact worst examples at the specified size**. For each $k,r$ there is a system with full saving whose largest saving on uniform tests of exactly $kr+1$ states per side is $2r(k-1)/(kr+1)$. Indeed $mP$ is integral by the [uniform assignment argument](../uniform-transport). The forest bound gives $kmP\le(k-1)(2m-1)$, so rounding down proves equality with the constructed test. This statement concerns one exact size. The bound $B$ for variable sizes is sufficient and can be quite loose.

## Scope and checks

The proof combines the elementary decomposition of two perfect matchings into alternating cycles with finite assignment integrality, a dual price on centers and the binary covers in the [preceding result](../forest-transport). The threshold concerns systems attaining full saving. It does not assert a similar threshold when the maximum is smaller, or when cells can have more than two points.

The [independent check](checks.py) compares a graph check with direct enumeration of disjoint uniform witnesses on all 3,375 ordered triples of perfect matchings of six vertices. Both find 120 triples with full saving. A second check computes common assignments directly in 68 seeded examples with two to six readings and up to 13 shipments.

See the [Lean audit](../../PairedTransportAudit.lean) and [PairedTransport modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). Main results are `full_iff_model`, `pairs_lower`, `uniform_iff`, `weighted_iff`, `large` and `fixed_size`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PairedTransportStructure
lake env python3 -B ../../tools/witness-rigidity/replay.py PairedTransportAudit
python3 -B ../../tools/witness-rigidity/compatible/paired-transport/checks.py
```
