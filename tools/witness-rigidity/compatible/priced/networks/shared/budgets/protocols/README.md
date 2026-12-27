# Counting bits and certificates for one shared budget

A provider may offer any subset of $m>0$ services with a separate price for each. The requester chooses a set $T$ from a family $F$ closed under taking subsets and containing all singletons. There is one budget for the request. The answer is yes if an offered service in $T$ has price at most that budget. Prices and budgets use the same finite partially ordered set of size $q>0$.

Let $r=q(|F|-1)$. The following numbers are exact.

| Cost | Minimum |
|---|---:|
| Rectangles covering all yes entries | $mq$ |
| Disjoint rectangles covering all yes entries | $r$ |
| Disjoint rectangles covering all no entries | $r+1$ |
| Rectangles covering all no entries, for a chain of prices | $r+1$ |
| Bits of deterministic communication | $1+\lceil\log_2(r+1)\rceil$ |

The protocol is binary, adaptive and public. At each node one party can test any predicate of its entire input. The leaf specifies the answer to both parties. A rectangle is the product of two arbitrary local input sets. Cover sizes count certificates. For a fixed-length certificate in bits take the ceiling of the binary logarithm.

For example, with three services and two ordered prices there are 27 distinct offers. Permitting all requests gives $r=14$, six yes certificates and five bits of communication. Permitting the empty set, all singletons and just one pair gives $r=8$, six yes certificates and still five bits. In this example deterministic depth exceeds the logarithm of the rank by two.

## Proof

1. **Covering yes.** A certificate names a service and its offered price. Conversely pair each singleton offer with the same singleton request at exactly its price. A rectangle containing two such pairs forces both service names to agree and both prices to be at most each other. These $mq$ pairs form a fooling set.
2. **Counting all columns.** The nonempty requests with their budgets index $r$ columns. Empty requests all give the same zero column. Partition each outcome by column, omitting the zero column for yes. The [common budget formula](../) proves rank $r$ for the yes matrix over every field when offered sets also belong to $F$. Allowing more offers preserves the lower bound. The column partition preserves the upper bound.
3. **The extra dimension.** For any zero-one matrix $M$ with a zero row and column, the complement $J-M$ has rank exactly one higher. Each vector killed by the complement must sum to zero by the blank row, so it lies in the kernel of $M$. The unit vector for the blank column lies only in the latter kernel. The difference is at most one by rank subadditivity. Both empty inputs exist here. Since a disjoint partition expresses the indicator as a sum of rank-one matrices, both column partitions are optimal.
4. **Covering no on chains.** For each nonempty request $(T,b)$ offer the least price outside $T$. On $T$ offer the least price strictly above $b$, omitting the service if none exists. For the empty request offer everything at the least price. Each offer misses its own request. It misses another nonempty request $(U,c)$ exactly when $U\subseteq T$ and $c\le b$. Two distinct pairs cannot miss in both directions. The no side therefore needs all $r+1$ rectangles even if overlaps are allowed.
5. **Communication.** The requester can send one of $r+1$ column names. The provider sends the answer bit. Conversely the sum of the two ranks is at most $2^d$ for any depth-$d$ tree. A split masks rows or columns of each child table, then adds the pieces. Masking cannot increase rank. At a leaf the sum is at most one. Thus $2r+1\le 2^d$, which forces the claimed depth because $r>0$.

The proof of communication depth works whenever all nonzero columns are independent and both a blank row and a blank column are present. It applies even with unlimited local reuse. The tree counts bits exchanged after the inputs are separated. A circuit reading the inputs together is outside this model.

[Signed rectangle certificates](search) extend the cost argument to relations. For the lifted clause search on the complete graph of order four, disjointness raises the minimum count from 128 to 512.

## Checks and sources

For $q=1$ and all subsets, this gives the intersection and disjointness cases of [Supernito's small tables on OpenGoat](https://opengoat.com/c/pnp/t/b4106fdccbcf2e12384569fde7c39d07690cb8d0bf6d5e9f1a7a09a10ea9feb4). The rank method and fooling sets are classical, see [Chou's communication notes](https://cnchou.github.io/notes/communication.html). The formulas here keep the price set and permitted requests as parameters.

[The independent check](../../bits.py) tests 72 combinations of prices and request sets, including antichains, verifies both fooling constructions in their stated domains and compares with exact elimination over four fields. With up to nine offers it also computes deterministic depth by trying every binary split on either input.

The [Lean modules](../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefix `BinaryCut`.

| Modules | Results |
|---|---|
| Complement, Tree, Message | `complement`, `charge`, `send`, `short` |
| Boxes, Exact | `fooling`, `partition_rank`, `separate`, `exact_depth` |
| Service, Certificates | `service_rank`, `service_exact`, `minimum` |
| Rejection, Negative | `profile`, `no_lower`, `no_minimum` |

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BinaryCutNegative
lake env python3 -B ../../tools/witness-rigidity/replay.py BinaryCutAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/networks/shared/bits.py
```
