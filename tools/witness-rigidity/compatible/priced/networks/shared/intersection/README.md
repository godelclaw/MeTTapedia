# Common items with private inputs

Each of $k\ge2$ players has a private subset of the same $m\ge1$ items. The answer is yes if their intersection is nonempty. A **box** permits an arbitrary set of local inputs for each player, independently. A certificate names a box of the required colour. A partition gives each input of that colour a unique certificate.

| Minimum cost | Yes | No |
|---|---:|---:|
| Boxes in a cover | $m$ | $k^m$ |
| Boxes in a partition | $1+k(2^{m-1}-1)$ to $\sum_{j=0}^{m-1} k^j$ | $k^m$ |
| Terms in a sum of products over any field | $2^m-1$ | $2^m$ |

The partition bounds coincide for two players and for at most two items. In particular with two items the full partition number is $k^2+k+1$. The sum of the two field ranks stays at seven. The ranks allow arbitrary local factors with cancellation.

[Public protocols](depth/) require exactly $k+2$ bits on two items for $k\ge3$. At three players, four bits can name a box but five bits are needed to determine the answer.

[Weighted interval partitions](intervals/) sharpen the yes partition count to exactly $3k+1$ for three items. For fixed $m$ they give the growth exponent $\lfloor m/2\rfloor$ using the interval theorem of Biró and colleagues.

## Proof

**Covers.** Name one common item. Inputs where every player holds just the same singleton require different boxes for different singletons, since one can mix two players' letters. On the other side, for each item name the first player missing it. Earlier players check that they have it. All these conditions are local. To force the $k^m$ boxes, for every assignment of one player to each item, let just that player lack the item. If assignments disagree anywhere, one can mix their letters to make that item common. This proves matching fooling set bounds on both sides.

**Partition upper bound.** Order the items. Name the first common one and the first player missing each earlier one. This describes exactly one box per yes input. All labels can occur by prescribing just one absence per earlier item.

**Rank.** Expand the indicator of no success as the product over items of one minus the indicator of success there. Each term in the expansion factors over players. For the other colour the empty term cancels. Conversely fix all except two players at the full set. Every product becomes a rank-at-most-one matrix. The [two-party ranks](../budgets/protocols/) with one price and unrestricted requests give both lower bounds.

**Counting all pairs at once.** In a disjoint yes partition there is exactly one box containing the all-full input. Assign every other box to a player at which it excludes the full letter. Write $n_i$ for the number assigned to player $i$. With just $i,j$ free, at most $1+n_i+n_j$ boxes survive. Thus
\[
  1+n_i+n_j \ \ge\ 2^m-1 \quad (i\ne j).
\]
Summing over pairs gives $\sum_i n_i\ge k(2^{m-1}-1)$. This argument allows arbitrary disconnected sets of letters on every side. A single cut would give only $2^m-1$.

## Uniform box statistics for two items

Here are separate finite computations. Discrepancy is the largest absolute difference of the two colour counts in any box divided by $4^k$. Each pair of volumes lists the largest sizes for no and yes, in that order. The last column allows at most one eighth of each box to have the wrong colour.

| Players | Nonempty boxes tested | Discrepancy | Pure volumes | Volumes at error $1/8$ |
|---:|---:|---:|---:|---:|
| 2 | 225 | 5/16 | 4, 4 | 4, 4 |
| 3 | 3,375 | 34/64 | 16, 8 | 36, 8 |
| 4 | 50,625 | 194/256 | 64, 16 | 256, 16 |

There are 15 nonempty subsets of the four letters per player. [The direct check](../common.py) counts every point of each product and cross-checks the result by inclusion-exclusion. It also checks nine combinations of player and item counts for the fooling sets, partitions, expansions and all two-player sections, with elimination over four fields.

## Relation to prior work

The model is standard [number-in-hand disjointness](https://eccc.weizmann.ac.il/report/2015/002/), with the answer convention specified above. The randomized blackboard bounds there address a different cost. [Partition arguments](https://arxiv.org/abs/0909.5684) group players to obtain a two-party bound. The extra step here counts which boxes can participate in each two-player section of one fixed partition. The [OpenGoat thread](https://opengoat.com/c/pnp/t/b4106fdccbcf2e12384569fde7c39d07690cb8d0bf6d5e9f1a7a09a10ea9feb4) includes Supernito's two-party intersection table. Taking $k=2,m=3$ gives its two cover numbers, fooling set sizes, partition numbers and ranks.

These counts concern products of private inputs. Gates with access to several inputs at once need not have such a product structure. They imply no unrestricted circuit lower bound.

## Verification

The [Lean modules](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefix `CommonItem`.

| Modules | Results |
|---|---|
| Boxes, Slice, Restriction, Lower | `pair_lower`, `charges`, `pair_average`, `disjoint_lower` |
| Fooling, Priority, Earliest | `hit_lower`, `miss_lower`, `miss_upper`, `hit_partition`, `tickets` |
| Tensor, Expansion, Exact | `flatten`, `field_cost`, `cover_exact`, `reject_exact`, `two_exact` |

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.CommonItemExact
lake env python3 -B ../../tools/witness-rigidity/replay.py CommonItemAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/networks/shared/common.py
```
