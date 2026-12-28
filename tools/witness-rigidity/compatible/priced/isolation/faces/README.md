# Priced representatives and memory for coordinate observations

Take all words of length $a$ over a finite alphabet of size $q\ge1$. A continuation chooses a set $S$ from a prescribed family $H$ and fixes the coordinates outside $S$. The words it accepts form a face. Different continuations may leave very different subsets free. Fix a reference word $b$. Write

$$
B_b=\{y:\exists S\in H,\ y|_S=b|_S\},\qquad B=|B_b|.
$$

The same number answers two questions. It is the largest representative width attained by a fixed linearly ordered price per word. It is also the number of group elements needed for lossless information about all observable marginal sums, for any nontrivial finite abelian group. The memory assertion counts attainable states. There is no assumption of linear storage.

### A square

Take the four binary pairs. A continuation can inspect either bit. The reference word $00$ gives $B_b=\{00,01,10\}$. With a constant price, at most two words in any submenu are needed to preserve all answers. Any three corners contain an opposite pair, which already covers both values on both coordinates. Two opposite corners themselves require two representatives.

Now price each word by its distance from $00$. The full menu needs $00$ for a zero bit at budget zero. It needs $01$ and $10$ for the two possible one bits at budget one. Thus three representatives are necessary. For group-valued weights on the square, the total and the two sums on a one bit determine all one-coordinate sums. Every triple of values occurs. In particular, storing the observable parity data needs exactly three bits.

## Why these counts agree

Call a set of fixed coordinates observable if it is disjoint from some $S\in H$. For each $y\in B_b$ store the sum of weights on words agreeing with $y$ at every position where $y$ differs from $b$. This is an observable marginal. Conversely, every observable marginal specifying only nonreference symbols is already one of these entries. To recover a marginal specifying a reference symbol, erase that coordinate and subtract the sum for its other values. Induction on the number of specified reference symbols recovers the full family.

Suppose a set of words is [private at the given prices](../../README.md). Each word has a continuation accepting it but no other word of that set at a weakly lower price. Then its weights can be recovered uniquely. For two distinct tables choose a highest priced word where they differ. Every other accepted word in that continuation has strictly higher price, so the two marginal sums differ. Using weights modulo two shows that a private set has at most $B$ members. This works over any finite alphabet and every linearly ordered price assignment independent of the continuation.

The Hamming distance from $b$ attains the bound. On every face, setting all free positions to their reference symbols gives the unique cheapest word. These cheapest words are precisely $B_b$. Every representative family for the full menu must contain them and they suffice. This proves the stronger inclusion statement and shows that $B$ is independent of the reference word. Grouping by distance also gives

$$
W\le B\le(a+1)W
$$

for the unpriced width $W$. Every distance layer of $B_b$ is private even at constant price.

For weights in a finite abelian group $R$, the summary on tables supported on $B_b$ is an injection from $R^{B_b}$ to itself. It is therefore onto. Arbitrary full tables need exactly $|R|^B$ states to preserve all observable marginal sums. Two tables have the same summary precisely when all their observable marginals agree after **every common additive update**. Zero is an allowed update. The result uses cancellation and allows every group-valued table. Restrictions such as nonnegative counts with a fixed total or histories that change the family of allowed observations require separate arguments.

### Relation to earlier work

The coordinate description is the baseline parametrization familiar from hierarchical contingency tables. See [Massam, Liu and Dobra](https://arxiv.org/abs/0711.1609). In ordinary real vector spaces the count including the total is the dimension of the marginal row space. For binary words and all free sets of a fixed size, the private families at constant price are exactly private vertices of irredundant subcubes. [Ellis](https://arxiv.org/abs/1003.2960) treats sharper bounds for that extremal question. The statements here relate the ordered-price optimum for arbitrary allowed directions to the full-menu cover and to exact finite-group memory. The factor $a+1$ does not determine the exact unpriced extremum.

### Proof map and verification

[PrivateMarginal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateMarginal.lean) and [PrivateBasis](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateBasis.lean) prove recovery for weights in an additive commutative group.
[PrivateWidth](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateWidth.lean) proves the ordered upper bound and equality.
[PrivateCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateCover.lean) proves the inclusion characterization, the minimum for a single full menu and the comparison with constant prices.
[PrivateMemory](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrivateMemory.lean) proves the exact storage result and the additive update law.

Run from the Lean project.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PrivateMemory
lake env python3 -B ../../tools/witness-rigidity/replay.py PrivateMemoryAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/faces/memory.py
~~~

The control checks 294 choices of directions and 77,844 weight tables. It computes the largest triangular pattern by adding a word whenever it has a continuation missing all earlier words. It separately checks unpriced privacy, unique cheapest points and complete marginal signatures over cyclic groups of order two and four.
