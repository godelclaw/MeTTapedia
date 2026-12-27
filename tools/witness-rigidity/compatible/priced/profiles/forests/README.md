# When do private leaves give full witness width?

Let $H$ be a finite simple graph on $N$ right vertices. Attach one private left leaf at each vertex. A left word $x$ and a right word $y$ are compatible if $y$ is a proper three-colouring of $H$ and $y_i\ne x_i$ at every site. One may pad either side with isolated vertices. Write $Z$ for the number of proper right words before padding.

For a fixed price assignment to left words, let $W_p$ be the worst, over all offers of words, of the minimum number that must be retained to preserve **every** right continuation and budget. Write $W_0$ when all prices are equal. Write $r_K$ for ordinary rank of the zero-one compatibility matrix over a field $K$.

## Exact criterion

For any linearly ordered prices $p$ fixed independently of the right word, and any $K$ of characteristic two,

$$
W_0\le W_p\le r_K\le 2^N .
$$

**Each of the three quantities reaches $2^N$ if and only if $H$ is a forest.** The same criterion applies to the size of the largest induced matching and of the largest triangular pattern. The [Lean classification](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ForestCutClassification.lean) proves both directions, including equivalence of the leaf and cycle definitions of a forest.

For **every** field of characteristic different from two, $r_K=Z$. For **every** field and $c$ connected components,

$$
(2/3)^c Z \ \le W_0\le W_p\le r_K\le Z .
$$

The component factor is sharp even on edgeless graphs. Thus for connected graphs, changing ordered prices can cost at most a factor of $3/2$. Allowing a different price at every continuation falls outside this statement.

## Why the bounds work

### Keep two choices at each seed

The [exposure lemma](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/MenuForceExpose.lean) works on arbitrary finite menus of ternary words. Choose a set of seed coordinates. Suppose that for each target word and every set of exposed sites containing the seed but short of all sites, one further site has at most two values among words agreeing with the target so far. The choice of site may depend on the target.

At every seed site discard a lightest letter class among the remaining words. With nonnegative integer weights, this keeps at least $(2/3)^c$ of the total weight for $c$ seed sites. For any surviving target, one exclusion at each seed site now specifies the target letters there. Continue exposing coordinates. Each new site has at most one competing letter to exclude. At the end, the chosen exclusions admit this target and no other survivor. The order can depend on the word because the resulting test is one fixed vector of exclusions.

On a graph put one seed in each component. A neighbour of an exposed vertex has at most two colours left. The surviving words therefore yield an identity minor. The [formal inequality](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/MenuForceCorona.lean) accepts any set from which all vertices are reachable. The [representative theorem](../../) converts this into a lower bound for $W_0$. An identity minor works for every price assignment. A private family sorted by fixed increasing price gives a triangular minor, hence $W_p\le r_K$.

### What changes in characteristic two?

The unrestricted single-site table is $J-I$, where $J$ is the all-ones matrix of size three. Off characteristic two it has inverse $J/2-I$. Multiplying these inverses across coordinates gives a [left inverse](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/MenuForceInvert.lean) after restricting columns to any chosen menu. Thus the rank equals its size, even if the remaining columns are repeated in padding.

In characteristic two consider functions of the right word satisfying this law in every coordinate with the others held fixed,

$$
f(\ldots,2,\ldots)= f(\ldots,0,\ldots)+f(\ldots,1,\ldots).
$$

Values on the binary cube determine such a function. Its basis functions are the tests indexed by binary words $b$ that permit $b_i$ or $2$ at site $i$. They are ordinary rows, and every unrestricted row obeys the law. Consequently the rank is the dimension of this function space after restriction to the proper words. [Full rank is equivalent](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BinaryGridDetermine.lean) to the menu determining every function satisfying the law. The criterion applies unchanged to arbitrary menus.

### Forests and cycles

In a forest, delete a vertex of degree at most one and proceed by induction. To restore it, give each earlier word two extensions avoiding the neighbour's colour, or two arbitrary choices if isolated. At the new leaf exclude the other extension. Old exclusions distinguish different old words. The resulting [identity minor](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ForestCutPack.lean) has size $2^N$.

Conversely, full rank implies that **every** two-list assignment admits a colouring. An unsatisfied assignment gives a nonzero unrestricted row vanishing on all proper columns. In particular there is a proper word using only $0,1$, so every cycle has even length.

On an even simple cycle take the two alternating perfect matchings $M,M'$. For either matching define

$$
F_M(y)=\prod_{ij\in M} [y_i\ne y_j] .
$$

Each matching uses each cycle site once, so $F_M$ satisfies the coordinate law there. Both functions equal one on every proper word. They differ somewhere else. For example, start with a proper binary colouring. Across the first edge of $M$ put colour $2$ at the first vertex and copy the third vertex's colour to the second. All $M$ edges still differ, but the first $M'$ edge is now monochromatic. The [difference](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ForestCutDifference.lean) is nonzero and vanishes on all proper words. Multiply by unary tests at the remaining sites which admit the example word. This preserves the difference and enforces the coordinate law everywhere. Full rank is impossible.

## Comparison and checks

[Groenland, Mannens, Nederlof and Szilágyi, Lemma 7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol219-stacs2022/LIPIcs.STACS.2022.36/LIPIcs.STACS.2022.36.pdf#page=6) prove the characteristic-dependent rank bound for crossing edges and its attainment on a matching. Our crossing edges always form a matching. The question here is what survives when internal right edges remove improper columns. The forest criterion, weighted exposure bound and restriction test address that extra operation. The result concerns a specified cut, with no inference about the best order of a circuit or unrestricted polynomial time.

The [independent census](forest.py) checks all 1,100 labelled graphs on zero through five vertices. Exactly 340 are forests and have full binary rank. It checks all 512 menus on two ternary coordinates as well. For the triangle and square it enumerates all subsets of proper columns. The equal-price test requires a private row per column. For the ordered test, repeatedly remove all columns having such a row. This is equivalent to triangularity since a private column can be put first in a triangular ordering, and deleting any number of columns preserves triangularity.

| Right cycle | Distinct nonempty rows | $Z$ | Binary rank | $W_0$ | Maximum $W_p$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 15 | 6 | 5 | 5 | 5 |
| 4 | 81 | 18 | 15 | 13 | 15 |

These small numbers are computational controls. In particular the square has all possible row distinctions, yet full rank fails and the two price regimes differ.

## Verification

Run from the Lean project directory. The [exposure](../../../../MenuForceAudit.lean), [binary cube](../../../../BinaryGridAudit.lean) and [forest](../../../../ForestCutAudit.lean) audits each list 27 results.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ForestCutClassification
lake env python3 -B ../../tools/witness-rigidity/replay.py MenuForceAudit BinaryGridAudit ForestCutAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/profiles/forests/forest.py
```
