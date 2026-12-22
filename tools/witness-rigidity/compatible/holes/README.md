# Which two words can be left out?

On a cube of $m=2r+1$ signs, with $r\ge 1$, let $S$ be the class of words carrying one label. We want to isolate any chosen member of $S$ from all the others. Four models that give the same elementary degree bound have different answers.

| Test available for each $x\in S$ | Largest class | At five sites |
|---|---:|---:|
| A polynomial of degree at most $2r$, unrestricted off $S$ | $2^m-1$ | 31 |
| Such a polynomial taking only zero and one on the whole cube | $2^m-2$ | 30 |
| $r$ ternary linear readings chosen at $x$, tested against their values at $x$ | $2^m-2$ | 30 |
| A common map of $r$ ternary linear readings on the squared coordinate differences | $2^{m-1}$ | 16 |

Even the middle two rows can be distinguished. Remove any two distinct words. The remaining set always admits Boolean polynomial indicators. For $m\ge5$ it admits the local linear readings **if and only if the removed words have opposite parity**, where parity is the product of the signs.

For example, at five sites, removing `+++++` and `-++++` works. Removing `+++++` and `--+++` fails. These two classes have identical cardinality, degree capacity and Boolean indicator capacity. At three sites all pairs work for local readings, as checked by finite enumeration.

## Model and scope

The field is $\mathbb F_3$. A polynomial indicator for $x$ equals one at $x$ and vanishes on $S\setminus\{x\}$. A private linear test uses a map $L_x$ into $r$ trits such that $L_x(s-x)=0$ for $s\in S$ forces $s=x$. Write
$$
u_i=(s_i-x_i)^2=\mathbf1_{s_i\ne x_i},\qquad s_i-x_i=x_i u_i.
$$
Thus the third row is equivalent to measuring $u$ by a different linear map for each $x$. In the fourth row the map on $u$ must be the same for every $x$. A single linear map applied directly to the signs would be a different model.

These tests arise in [local detection on quadratic levels](../measure). On the sign cube the diagonal quadratic $Q(h)_i=h_i^2$ gives exactly $u$. The table measures detection on actual differences **inside a class**. The pure-selector hypothesis in the OpenGoat projection question requires detection on all directions. In fact for diagonal squares that stronger requirement fails when $m>2r$. No witness construction or separation result for the full projection follows from the table.

## Proof

**One missing coefficient.** Every monomial of degree below $m$ misses a coordinate after reduction by $s_i^2=1$. Pairing the two signs at that coordinate gives
$$
\sum_s \chi(s) f(s) = 0,\qquad \chi(s)=\prod_i s_i.
$$
By the [grid dimension theorem](../labels), the degree $m-1$ space has dimension $2^m-1$, so this is its only constraint. Any one omitted word can absorb the alternating sum by taking the needed field value.

**A second omission.** If the only omitted word is $y$, choose $x$ differing from it in two positions. A point indicator at $x$ must take the value $-1$ at $y$. This is impossible for a Boolean test. Conversely, with two omitted words we can give value one to an omitted word of parity opposite to $x$ if available. If both have the same parity as $x$, give one to both. Three identical signs sum to zero in the field. Set all other unused values to zero. This proves the second row, including the classification of every class size.

**Private readings.** The product of $1-(L_x(s-x))_j^2$ over all $j$ is a Boolean polynomial of degree at most $2r$. For the reverse construction choose an omitted word $y$ of parity opposite to $x$. Their set $T$ of changed positions has odd size. We can make $T$ the unique nonempty support of a binary vector killed by the map. Choose $p\in T$. Pair the positions in $T\setminus\{p\}$ and separately pair the complement of $T$. Use one reading for each pair.

* Inside $T$, read $u_i+u_j+u_p$. Zero forces both bits to equal $u_p$.
* Outside $T$, read $u_i+u_j$. Zero forces both to vanish.

The $r$ readings therefore admit exactly $x$ and $y$ in the full cube. Opposite-parity omissions supply such a $y$ for every $x$.

**Why the parity condition is necessary.** Suppose $y,z$ are distinct omissions of the same parity. Leave one position where they differ untouched. Among the remaining positions choose two where they both agree or both differ. Flip those two bits in $y,z$ to produce $x,w$ respectively. Both are present, distinct and have the same parity as the omissions.

The indicator at $x$ must take value one at both $y$ and $z$ by the alternating sum. But the change mask from $x$ to $w$ is a sum or difference of the masks from $x$ to $y$ and $z$. A linear map vanishing on those two masks also admits $w$. This contradiction proves the claim. The proof uses only the availability of three positions after setting one aside.

**Shared readings.** If a single map killed no nonempty binary support, it would isolate every point on the entire cube. The degree bound precludes this. For any lost nonempty support $T$, flipping $T$ partitions the cube into pairs of which at most one member can be in $S$. To attain half, use the construction above with $T$ a singleton and fix the sign at that position.

The existence of a lost support is the classical zero-sum threshold for elementary abelian groups, the [Davenport constant](https://arxiv.org/pdf/0712.0331#page=2) $D(C_3^r)=2r+1$. Here we derive the obstruction by interpolation and also prescribe the unique nonempty support in the matching construction. The parity criterion uses the common linear relations among three change masks.

## Verification

The Lean namespace is `Mettapedia.Combinatorics.WitnessRigidity.Hole`. The [audit](../../HoleAudit.lean) includes the following results.

| Source | Statements |
|---|---|
| [HoleDegree](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/HoleDegree.lean) | The alternating kernel and arbitrary polynomial indicators |
| [HoleClassification](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/HoleClassification.lean) | Boolean criterion and the exact local parity test |
| [HoleSharp](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/HoleSharp.lean) | Maximum class for point-dependent readings |
| [HoleAttain](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/HoleAttain.lean) | Maximum class for common readings of squared differences |

[The independent calculation](checks.py) enumerates all linear maps at three and five sites by intersecting the zero sets of their individual rows. At five sites there are 873 distinct patterns of binary kernel points. Exactly 256 of 496 pairs of omissions permit private isolation. The calculation also checks the explicit construction for all 340 odd supports in dimensions three, five, seven and nine.

From `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py HoleAudit
```

From this directory run

```sh
python3 -B checks.py
python3 -B ../kernels/export.py holes > Holes.lean
```

The Mathlib-only export passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
