# Returning a violated vertex

In the [same game](..) let the output consist of a **vertex alone**. For every odd charge the exact worst case is **seven bits**. A disjoint rectangle partition requires at least 117 parts and at most 128. Lean proves the depth exactly using a small certificate that already forces 70 parts. The stronger lower bound has a separate integer check below. The exact partition minimum remains open here.

[davidmacro](https://opengoat.com/c/pnp/t/416723d8ed02a301fe942ecc90a594b97eb2ccc912e3b5bd8aaa33c5407fa041) gave the protocol and the critical block sensitivity value five. [ChihweiLHBird](https://opengoat.com/c/pnp/t/21c4b855943c8f655117f33131208f304911043140f6c5423fec5a46b6d93240) obtained depth seven by forced rectangles. We give signed weights and an explicit bound for arbitrary disjoint partitions, including ones with no recursive protocol structure. The comparison quantity $\mathrm{cbs}\log_2(2)/2$ is $5/2$.

Alice sends her four selectors across a balanced cut. Bob can tell which pair contains an odd number of violated vertices. Its internal edge counts twice in the parity test. Bob names that pair, Alice sends its internal selector and Bob names the violated endpoint. This also gives a five-query upper bound for the unlifted search.

## A small certificate in Lean

Write $t$ for the six slopes on Bob's side and $T$ for the set of violations. Use the following scores, zero in every unlisted case.

| Slope support | Singleton $T$ | Triple $T$ |
|---|---:|---:|
| Triangle containing $T$ | 2 | −2 |
| Four-cycle | 4 | −2 |
| Full graph | 4 | −1 |

Each $(t,T)$ occurs 512 times. Fixing Alice's row and the first bits of Bob on one triangle leaves the other three first bits in bijection with odd $T$. The total score is $512\cdot52=26624$.

Project a legal rectangle onto the three edges at its output vertex. For each fixed star row $i$ and star column (slope $s$, first bits adjusted for the charge), the remaining rectangle lives on the opposite triangle. Index each edge by the opposite vertex of the triangle. The triangle boundary sends an even triple to itself and complements an odd triple. The residual charge is even by legality, so adding it to the triangle's first bits absorbs the shift. Only triangle slopes $s$ and its complement can contribute.

For each of 256 row sets on the triangle, sum the positive column subtotals. The result is at most 24 for star slope weight three, 16 for weight two and zero otherwise. For the original star row set $P$, sum these prices over the star columns legal for **all** of $P$ and multiply by $|P|$. The 256 choices of $P$ give a maximum of 384. Thus 69 parts are insufficient and binary depth six is impossible. The general projection lemma allows an arbitrary relation on the projected inputs and a nonnegative price for each projected column.

## A larger certificate in integers

[The check](check.py) specifies 15 orbit weights in lexicographic edge order. Vertex permutations preserve them. Normalize the output vertex to zero and the charge to the singleton zero by flipping both of Bob's bits on a fixed set of edges. Such a set realizes any prescribed even change of charge, preserving violations and slopes. Translate Alice's selector strings so the star projection includes zero, swapping Bob's two bits on translated coordinates.

Let $U$ be the binary linear span of the star projections. The first bits on the star must have even parity, and precisely the slopes in $U^\perp$ pass the common legality test. The script generates all 16 possible subspaces. For dimension zero or one it enumerates all subsets of the $8|U|$ rows and sums positive subtotals over legal columns. For larger spans it allows Bob an independent choice of columns for each star selector, an upper bound even for signed weights. This gives
$$
\frac{\text{total score}}{\text{upper bound per rectangle}}
=\frac{255496192}{2187264}=\frac{62377}{534}>116.
$$

These bounds apply to vertex-labelled partitions. The [clause game](..) requires disclosure of local data as well, increasing the exact depth to nine. Neither result bounds unrestricted circuits.

## Verification

The [Lean modules](../../../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) run from `VertexLiftProjection` through `VertexLiftExact`. The main declarations are `VertexLift.rectangles` and `VertexLift.minimum`. From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.VertexLiftExact
lake env python3 -B ../../tools/witness-rigidity/replay.py VertexLiftAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/networks/shared/budgets/protocols/search/vertex/check.py
```
