# Which affine stability steps can a Boolean indicator attain?

**Exactly the first three.** Let $f$ be a nonzero Boolean indicator on $n$ bits, viewed as a polynomial over the field of three elements. Put $m=n-\deg f$, $M=2^m$, and let $w$ be its number of witnesses. Write $m+r$ for the affine dimension of those witnesses over the same field. This counts the minimum number of scalar coordinates needed by any affine decoder, even with arbitrary encoding. A projection onto physical bits attains this minimum.

The [full interval theorem](interior) now gives the stronger uniform bound $r\le3$ below twice minimum. This page presents the earlier equality proof and its two-bit obstruction.

For every $r\ge 4$ we prove

$$ w > (2-2^{1-r}) M. $$

The [Lean proof](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BoundaryBoolean.lean) is in namespace `BoundaryRank`. The indicator hypothesis matters. Signed polynomials attain equality at every step from the second onward by [exchanging two monomials](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ExchangeScale.lean).

| Ratio | Extra dimensions in the sharp signed bound | Indicator conclusion |
| --- | ---: | --- |
| 5/4 | 1 | attainable |
| 3/2 | 2 | attainable |
| 7/4 | 3 | attainable |
| 15/8 | 4 | at most 3, attainable |
| 31/16 | 5 | at most 3 |
| $2-2^{1-r}$, $r\ge4$ | $r$ | at most 3 |
| 2 | unbounded | unbounded |

The fourth row is a useful distinction. **Thirty** witnesses with $m=4$ occur for both kinds of polynomial. On eight bits two disjoint four-bit monomials subtracted from each other need all eight bits. For a Boolean indicator with the same $m$ and weight, seven always suffice. Take the six five-bit words with integer codes 4, 11, 14, 23, 24 and 30, and append four bits whose sum is zero modulo three. This gives an example requiring seven. The finite calculations are in [controls.py](controls.py). The upper bound holds for every ambient dimension.

## Proof

Use the signed measure $F(x)=(-1)^{|x|}f(x)$. It has order $m$, meaning all marginal sums on fewer than $m$ coordinates vanish. Throughout the proof all linear algebra on readings uses the ternary field. The binary field appears when comparing signs.

### A split with equality

A pivot is a set of $m$ bits on which the marginal is nonzero. Its cells have a common nonzero mass up to the parity of the cell label. The conditional mean of any affine reading on a pivot cell is an affine function of the label. Subtract that mean and multiply by $F$. These centered tables form a space of dimension $r$ and have order at least $m-1$. Denote by $h$ and $l$ the dimensions remaining at orders $m$ and $m+1$.

Measure excess by $E=4(w/M-1)$. Write $P(0)=0$, $P(1)=1$ and $P(r)=4-8/2^r$ for $r\ge2$. The [general dimension bound](../../README.md#sharp-stability-all-the-way-up-to-twice-minimum) gives $E\ge P(r)$. We use three of its ingredients.

* If $r\le3$, then $E\ge r+h+2l$. If $h\le3$, we can replace $r$ on the right by $\min(r,3)$ by extending the high-order directions to a space of that dimension.
* Always $E\ge 2P(h)$. In particular equality $E=P(r)$ forces $h=0$.
* Restricting the centered space at a pivot bit gives the entire centered space of the child. Subtracting a conditional mean lifts any centered reading on the child. A direction that vanishes on one child keeps its order on the other.

Suppose equality occurs for an indicator at rank $r\ge4$, with $m$ as small as possible at that rank. Necessarily $m\ge4$. For order at least three, affine readings are totally isotropic for the diagonal pairing weighted by $F$. Their dimension $1+m+r$ cannot exceed $w/2$. Integrality excludes the smaller orders at these thresholds. See `two_samples` and `Tight.large_order`.

Every varying physical bit belongs to a pivot. Both children have order at least $m-1$, and the lighter one has weight below $M$, so it has a detecting marginal of size $m-1$. A pivot in the parent follows by adjoining the bit. Every child remains an indicator after undoing the parity twist on the original coordinates.

Let $s$ be the smaller child rank. If both ranks are $r$, both children must attain equality, contradicting minimality. Put $a=r-s$. The opposite child must pay for $a$ lost directions. For $a\ge3$ its excess is at least $2P(a)$. For $a=1,2$ and opposite rank at least three, its excess is at least $3+a$ by the filtered bound. Two ranks at most two force an excess of at least four on each side. Adding the two prices and comparing to $2P(r)$ leaves precisely the following candidates. The child of rank $s$ attains equality, and the other child has full rank since the first has no high-order direction.

* $s=0$.
* $s=r-1$.
* At $r=4$ only, $s=1$ or $2$.

See `BoundaryDivide` and `BoundaryFirst`. The third possibility is the delicate part.

### The two-cut argument

Take the candidate side $A$ of rank $s\le2$, and a second pivot bit. Take its light side $B$ of rank $t\le3$. Call the four cells $C=A\cap B$, $P=A\setminus B$, $Q=B\setminus A$ and $D$ the remaining cell. All have pivots of size $m-2$. In this paragraph measure weights in units of $M/16$, so the total is 30 and each weight is four plus its local excess.

Let $C$ have rank $c$ with $e$ high directions. Applying the filtered inequality to the children of $A$ and using equality in $A$ forces $C$ to weigh $4+c+e$, and $P$ to have $s-c$ high directions. The difference between rank and high dimension is the **same on all four cells**. Indeed, cancellation on one side at the next order is equivalent to cancellation on the other, since the two restrictions sum to the parent. Call this difference $v=c-e$.

Suppose $v>0$. Write $d$ for the rank in $D$, hence its high dimension is $d-v\le3$. Let $k,l$ be the dimensions of the sum and the intersection of the two kernels of restriction to $A$ and $B$. Three elementary inequalities will suffice.

$$ k+l=8-s-t,\qquad k\le4-c,\qquad 4+c\le d+s. $$

The second holds since the sum vanishes on $C$. For the third, restrict the full-rank complement of $B$ to $D$. Its losses fit inside the $s-c$ high directions on $P$. The intersection of the kernels survives two additional orders in $D$, so

$$ 4+\min(3,d)+d-v+2l \le w_D=18-2s-2t+c+e. $$

Together these give $\min(3,d)+d\le6$. Consequently $d=3$, $s=2$, $c=1$, $e=0$, $k=3$. The high dimension on $D$ is only two. Thus a nonzero element of the kernel sum vanishes on $D$. It has the form $F(u+z)$ with affine $u,z$ whose weighted readings vanish on $A,B$ respectively. It survives on $P$, since otherwise it vanishes on the full-rank complement of $B$. Its restriction there is $F_P z$ of order at least $m-2$.

Now $F(u+z)z=F_P z^2$ has order at least $m-2$. Its pivot sums either all vanish or are all nonzero. In the first case every cell has a spare point with $z=0$, since every nonzero ternary square is one. The support of $F_P z$ alone already needs four weight units. In the second case every cell needs at least two points by centering. Both give $w_P\ge8$, contradicting $w_P=7$. This proves $v=0$. See `BoundaryRectangle`, `BoundaryCross`, `BoundaryCount` and `BoundarySquare`.

This applies to every second bit of the pivot in $A$. Multiplying a residual by a pivot bit or by a predictor now preserves order $m-2$. Any nonzero residual has order exactly $m-2$ because $A$ is tight. Its detecting moment must avoid all pivot bits. In an optimal projection only $s\le2$ other bits remain, so the sole possibility is $m=4$ with both extra bits $i,j$ tested. For the residual of $i$, expand its moment against $x_i x_j$. Writing the two predictions as $p_i,p_j$, the identity

$$ (x_i-p_i)x_i x_j=(x_i-p_i)p_j x_i-(x_j-p_j)p_i x_i+(x_j-p_j)x_i $$

uses $x_i^2=x_i$. All three weighted terms sum to zero. Interchanging $i,j$ gives the same conclusion for the second extra bit. Thus the original pivot already suffices and $s=0$. See `Silent.repeat_bit`, `Silent.zero_rank` and `First.dichotomy`.

### A high-order direction creates two minimum events

For $s=r-1$ the opposite branch $G$ has order $b=m-1$ and weight $2N$ for $N=2^b$. Its affine dimension is $b+r$. A lost direction supplies a nonconstant affine multiplier $z$ with $Gz$ still of order $b$.

If $z$ takes three values, each slice has order at least $b-1$ by quadratic interpolation and therefore at least $N/2$ witnesses. Each complement, weighted by $z-a$ for its omitted value $a$, has order at least $b$ and weight at most $3N/2$. Its affine dimension is at most $b+2$ and at most $b+1$ below this threshold. Two strict complements are impossible. Their union has dimension at most $2(b+1)-(b-1)=b+3$ by the dimension of their common slice. Hence two slices have weight $N/2$, leaving a third of weight $N$. Its complement has dimension $b$ and combining it with either other complement gives the same contradiction.

The two remaining values can be translated to zero and one while keeping the multiplier zero off $G$. Both pieces have order $b$ and weight $N$. Each physical bit, up to complement, is therefore a sum of at most two Boolean affine readings with weight at most $N$. Use these readings as a new binary representation. The old bits are affine on its support, so we preserve order and the possibility of reproducing the signs. See `two_values`, `First.wide` and `First.recode`.

### One missing vertex decides the signs

In the new representation each positive bit is used by at most $M/2$ witnesses. Take any pivot of size $m$. Every nonempty pivot label has exactly one witness since a positive pivot bit must cover all $M/2$ corresponding labels. The affine predictors recover every witness on these cells. Each predictor stays Boolean at the missing label as well. A quadratic vanishing away from one vertex vanishes everywhere when $m\ge3$.

Complete this cube with the signs fixed by the pivot. Subtraction leaves a nonzero table of order $m$ and weight at most $w-M+2\le M+1$. The first weight gap forces a minimum cube. Both cubes pass through the completed vertex. Any legal affine reading extends there and is binary affine on each cube. Hence a realizable parity assignment agrees with each prediction even at the exceptional vertex. If that vertex was present, subtraction would cancel it and leave too few points. If it was absent, the cubes require opposite signs there. Either case is impossible. See `BoundaryForce`, `BoundarySubtract`, `conflict` and `sparse_gap`.

## Scope and reproducibility

The earlier obstruction for the signed two-face family used a parity inconsistency on six points. The extension here derives a shared missing vertex from equality itself, without assuming that family. The split and dimension arguments use our previous [filtered estimates and sign criterion](../../README.md). Related results for [trades and binary affine rank](https://arxiv.org/abs/1810.02296) and [trade volumes](https://arxiv.org/abs/1811.00015) have different coefficient and cancellation hypotheses. No priority claim is needed for the comparison.

The result gives an extra bit of exact affine compression at the boundary. It neither gives an efficient algorithm to find the pivot from succinct input nor bounds the size of an unrestricted circuit. The independent program checks the low-rank examples, signed and indicator controls, and the finite numerical implications in the two-cut argument. The proof uses no enumeration of possible witness sets.

Run the following from the Lean project.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BoundaryBoolean
lake env python3 -B ../../tools/witness-rigidity/replay.py BoundaryAudit
python3 -B ../../tools/witness-rigidity/nonlinear/boolean/controls.py
```
