# The cost of keeping every row distinction

Let $H$ have $N$ vertices. Put $H$ on the right and give each vertex its own leaf on the left. Consider the cut between $H$ and its leaves in the proper three-colouring compatibility matrix. Write $D$ for the number of distinct nonzero rows, $r_K$ for rank over a field $K$, and $W_0$ for the largest induced matching. Equivalently, $W_0$ is the worst-case minimum representative size at constant price.

**Insisting on $D=3^N$ imposes an exponential penalty on the attainable ratio $D/r_K$.** This happens even when compared with sequences having the largest possible exponential growth rate of $D$.

| Requirement for this family of cuts | Consequence for every field |
|---|---|
| Exactly $D=3^N$, $N>0$ | $D/r_K < 1.27^{2N}$ |
| $D^{1/N}\to 3$ | A single sequence achieves $D/r_K \ge 1.28558^{2N}$ for all sufficiently large $N$ |

The factor in the second row can be **any** fixed $1\le x<(3/2)^{57/92}$ with a threshold depending on $x$. The graphs at each size work simultaneously over all fields. These statements compare cuts on the same number $2N$ of vertices with matching crossing edges. No unmatched vertices are required. The exact largest ratio in the [OpenGoat question](https://opengoat.com/c/pnp/t/6c6d1779a01cdee1298eacb0652e41758447cdd13517201a4f23ebd21b29aa0f) remains open.

The convergence condition says $\log D=N\log 3-o(N)$. It permits $D/3^N$ to tend to zero. The [limit theorem](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NearlyFullLimit.lean) proves convergence of roots, with no claim about that fraction.

## What exact recovery forces

By the [list recovery theorem](../recovery), $H$ must be a bipartite pseudoforest. We prove the stronger inequalities

$$
12^N \le W_0^4 \le r_K^4,\qquad
2^N\le r_K\quad\text{if } \operatorname{char} K\ne 2 .
$$

Since $3^4<12(127/100)^8$, these imply the first row of the table. The witness bound holds for every price assignment too, since an identity minor retains all its witnesses at any prices.

The [local observation relation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CycleVolumeObservation.lean) takes one test and one letter. Use inequality for a leaf test, or equality to count the words themselves. Both relations can distinguish either of two letters when the third is already ruled out. For inequality use the opposite letter as the exclusion. For equality specify the desired letter.

* Adding a vertex of degree at most one doubles the isolated family. For each old word choose two colours avoiding the neighbour's colour. Old tests separate different old words. The new test tells the two extensions apart.
* Independent components multiply the size of the family.
* On an even cycle of length $m$, select $k$ initial colours, where $k=2$ for exclusions and $k=3$ for equality. Continue along the path through every proper next choice, closing only at a colour different from the first. Two resulting words are distinguished by a test at their first differing site. The initial test distinguishes the selected starting letters. All later tests know the previous colour from the target word.

The number of returns in $m$ steps to a particular starting colour is $(2^m+2)/3$. Indeed, if the counts from a fixed colour to itself and to one other particular colour are $A,B$, one more step sends them to $2B,A+B$. Their weighted sum $A+2B$ doubles and the difference changes sign. There are thus $k(2^m+2)/3$ isolated words on the cycle.

For $k=2$ the fourth power of this count is at least $12^m$. At $m=4$ the construction gives 12 words. From $m=6$ onwards even $(2\cdot 2^m/3)^4$ suffices, since $12^6 3^4\le (2\cdot 2^6)^4$ and $16\ge12$. For $k=3$ the count exceeds $2^m$. The [general induction](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CycleVolumeInduction.lean) combines the three operations. [Rank transfer](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CycleVolumeRank.lean) uses an identity minor for the first bound and the [inverse of the unrestricted ternary table](../forests) off characteristic two for the second.

## How to approach maximal growth while passing the ceiling

Use the [weighted lifts](../lifts) with $d=46$ vertices and $e=57$ edges in the base. Fix $0\le z<3$ and $x^{92} <(3/2)^{57}$ with $x>1.27$. Two distinct estimates apply to the **same** lift.

1. Choose $q$ strictly between $x^{92}$ and $(3/2)^{57}$. The growth and colour-count estimates give at least $q^h$ rows per unit of rank for fibre size $h$.
2. Independently choose $\rho<1$ so close to one that $3\rho>z$ and $\rho>(2/3)a$, where $a=1.4999$ bounds weighted walk growth. The list propagation estimate gives at least $(3\rho)^{46h}$ assignments in which both allowed colours at every site extend. These assignments have different nonempty rows.

Increase the girth to meet both sets of requirements. The lift exists for every positive multiple $h$ of a fixed integer $l$. Choose the largest such multiple fitting $46h\le N$. Add $N-46h$ isolated vertices to the right graph **before** attaching the leaves. Every added vertex triples the number of assignments in the second estimate, and triples the number of proper right words used to bound rank in the first. The remaining vertices number less than $46l$, so $q^h\ge x^{2N}$ eventually. See the [extension identities](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NearlyFullExtension.lean) and [simultaneous bounds](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NearlyFullAbundance.lean).

To obtain one sequence take $z_k=3-1/(k+1)$ and $x_k=\max(1.27,(3/2)^{57/92}-1/(k+1))$. At size $N$ choose the largest $k\le N$ for which a graph satisfies both inequalities, using any fixed default when the set is empty. The proof works at $x=1.27$ as well. Each fixed $k$ eventually works, so the chosen indices tend to infinity. The squeeze $z_k^N\le D\le 3^N$ proves convergence of the roots. This is an existence argument. It gives no efficient way to find an optimal graph at a specified size.

## Scope and comparison

[Groenland, Mannens, Nederlof and Szilágyi](https://drops.dagstuhl.de/storage/00lipics/lipics-vol219-stacs2022/LIPIcs.STACS.2022.36/LIPIcs.STACS.2022.36.pdf#page=6) analyse the rank of the crossing compatibility table and its attainment on a matching. Here the crossing matching stays fixed. Changing the internal edges of $H$ restricts the columns, and the recovery requirement limits those changes. The structural restriction is on the set of whole rows. Many lists in a recoverable graph may still fail to realize both colours at every site. The latter condition is only a sufficient lower-bound device on the lift side.

These results concern the information preserved at a specified cut. They place no restriction on an arbitrary circuit's order of observation, shared computation or representation.

## Exact maxima through nine vertices for arbitrary cuts

Here we drop the matching requirement. Take all simple graphs with a specified cut, **including** edges inside either part. Use both orientations, retain only positive ranks, and maximize $D/r_K$. For $n$ total vertices the following are exact computational results.

| $n$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Characteristic two | $3/2$ | 2 | $9/4$ | 3 | 4 | $9/2$ | 6 | 8 |
| All other characteristics | 1 | 2 | 2 | 3 | 4 | $9/2$ | 6 | 8 |

The [all-field census](allcuts.py) checks these upper bounds using only integer and set operations. This is separate from the Lean proofs of the asymptotic results. The [labelled census](smallcuts.py) independently evaluates every graph at each split through six vertices over the rationals and modulo two and three. These numbers agree with Finn-Fengming's small-size findings in [E3446068](https://opengoat.com/c/pnp/t/6c6d1779a01cdee1298eacb0652e41758447cdd13517201a4f23ebd21b29aa0f). In characteristic two at size six the balanced maximum is $27/8$. The unrestricted maximum of four occurs at a four-by-two split. The [separate 24-vertex check](../lifts#verification) also reproduces the example in that finding.

### Coverage

At split $a\le b$ sort the $b$ crossing neighbourhoods, each a subset of the $a$ sites. Retain the lexicographically least list under the $a!$ permutations on the other side. The sum of orbit sizes is checked against $2^{ab}$. Every internal graph is still allowed after this relabelling. Begin with all words on a side and for each potential internal edge retain the current masks as well as their intersections with the edge inequality. Induction gives exactly the possible sets of proper words, including any repetitions removed by the set operation.

A crossing row is a set of words on the other side. Merge equal crossing rows before applying the internal restrictions, keeping a group if at least one member survives the restriction on its own side. Intersect the group's support with the other restriction. Drop zero and repeated rows. These operations preserve rank, the number of distinct nonzero rows and the number of distinct nonzero columns. Empty masks cannot contribute positive rank. At the four-by-five split, 1,053 crossing types give 2,249,996 nonempty restrictions. Caching equal tables within one crossing type leaves 537,980 checks.

### Field-independent certificates

Let $d$ be the larger number of distinct nonzero rows or columns and let $p/q$ be the proposed upper bound. It suffices to certify rank at least $\lceil dq/p\rceil$. Three tests are available.

1. For a zero-one matrix of rank $r$, projection to $r$ basis columns distinguishes the rows. Hence $d\le 2^r-1$ by also using the transpose. The bit length of $d$ lower bounds rank.
2. Select a row meeting the unused columns and remove its support from those columns. After $k$ steps choose one newly hit column per step. The square submatrix on those rows and columns is triangular with diagonal one. Choosing a smallest positive support first is just a heuristic. Every successful certificate works over any field. Early termination can use an upper bound on $d$ from counting all live columns together with a rank lower bound from just the rows.
3. For the stronger claims outside characteristic two at sizes two and four, the additional elimination test uses only signed powers of two as pivots. Multiplying another row by the pivot before subtracting the appropriate multiple of the pivot row is invertible over each such field.

When $a=1$ and the proposed bound is at least three, or $a=2$ and $n=9$, counting alone suffices. There are at most $3^a$ words on the small side and at most $6^a$ different nonempty rows on the large side. At each small-side site the neighbours leave a one- or two-element list, or the site is inactive and fixed to the whole palette. Combine the two bounds with $2^r-1$ for every integer $1\le r\le 3^a$. An empty part gives ratio one at positive rank.

### Attainment

For two and four vertices take a matching in characteristic two. Its single-edge table has rank two, giving ratios $3/2$ and $9/4$. Outside characteristic two take one edge at order two, and a two-leaf star plus one isolated vertex at order four. For the other sizes it suffices to count distinct rows and bound rank above by the number of proper right words.

| $n$ | Right graph | Numbers of attached left leaves | $D$ | Proper right words |
|---|---|---|---:|---:|
| 3 | One vertex | 2 | 6 | 3 |
| 5 | One edge | 2, 1 | 18 | 6 |
| 6 | Two isolated vertices | 2, 2 | 36 | 9 |
| 7 | Path | 2, 1, 1 | 54 | 12 |
| 8 | Isolated vertex and edge | 2, 2, 1 | 108 | 18 |
| 9 | Three isolated vertices | 2, 2, 2 | 216 | 27 |

Each tree has one marked vertex with two leaves. Their colours specify any of six nonempty lists of size at most two at that vertex. Every other site gets a two-element list. Start at the mark and add leaves. The [leaf extension argument](../recovery) makes the solution sets nonempty and keeps all list assignments distinct. Independent components multiply the counts. The script also counts these sets directly.

## Verification

The [independent census](gap.py) constructs matrices directly on every labelled graph through six right vertices. At full $D$, the smallest binary ranks for $N=1,\ldots,6$ are $2,4,8,15,30,60$. Without full $D$ the triangle already has binary rank $5$ with $5^4<12^3$. The square shows why the $2^N$ bound needs the field hypothesis. The code checks every entry in the constructed identity minors on cycles of lengths 4, 6, 8 and 10. Their sizes are 12, 44, 172 and 684. These are lower bounds. For example, the [exact induced matching](../forests) on the square has size 13.

Run from the Lean project directory. The [volume audit](../../../../CycleVolumeAudit.lean) names 27 results and the [growth audit](../../../../NearlyFullAudit.lean) names 26.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.NearlyFullLimit
lake env python3 -B ../../tools/witness-rigidity/replay.py CycleVolumeAudit NearlyFullAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/profiles/gap/gap.py
python3 -B ../../tools/witness-rigidity/compatible/priced/profiles/gap/smallcuts.py
python3 -B ../../tools/witness-rigidity/compatible/priced/profiles/gap/allcuts.py
python3 -B ../../tools/witness-rigidity/compatible/priced/profiles/lifts/lifts.py
```
