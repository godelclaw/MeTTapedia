# How many independent tuples can a product of linear tests cover?

Let $V$ be $n$-dimensional over a field with $q$ elements. A frame is an ordered independent tuple $(x_1,\ldots,x_k)$, with $0\le k\le n$. Choose linear forms $f_i:V\to\mathbb F_q$ and accept a frame when $f_i(x_i)\ne0$ for every $i$. Write $A_V(f)$ for the number accepted.

**Sharp bound.** The maximum $P(n,k)$ occurs exactly when the tests are jointly surjective, meaning that a **single** $v\in V$ can realize any prescribed list $(f_i(v))_i$. Equivalently the forms are linearly independent. In Lean we state the condition directly as joint surjectivity. The maximum is determined by
\[
 P(n,0)=1,\qquad
 qP(n,k+1)=(q-1)\big[(q^n-q^k)P(n,k)+q^kP(n-1,k)\big].
\]
The lower bound for covers permits reuse of tests and arbitrary overlap. For binary bases, any cover by products of this form requires at least $2^n-n$ products.

The [integer permanent theorem](integer/) uses the cover bound, proves its attainment and gives the exact product count for all odd scales.

## Proof by extending one frame

Fix a new nonzero test $g$ and put $H=\ker g$. Each passing $k$-frame spans a space $W$ of size $q^k$. There are $(q-1)q^{n-1}$ choices of the new vector outside $H$. Of these, the forbidden vectors in $W$ number $(q-1)q^{k-1}$ if $W$ is not contained in $H$, and zero otherwise. Counting the exceptional frames inside $H$ gives an exact recurrence before taking any maximum.

\[
 q A_V(g,f)=(q-1)\big[(q^n-q^k)A_V(f)+q^k A_H(f|_H)\big].
\]

Both coefficients are positive for $k<n$. The empty family passes once. A zero new test accepts nothing. Otherwise attaining the upper bound requires equality in both smaller problems. In fact, prescribing $g=0$ on a common input shows why independence after restriction is necessary. It is also sufficient. First set the desired value of $g$ on a vector $w$, then correct the remaining values by adding a vector of $H$. This implies joint surjectivity of the shorter list on $V$ too. Coordinate projections attain the bound.

For instance over the binary field in dimension four the maxima at lengths zero through four are $1,8,60,388,1688$. The total frame counts are $1,15,210,2520,20160$. Thus $11\cdot1688<20160$ excludes a cover of the bases by eleven products.

## A uniform inequality

Divide $P(n,k)$ by the number $U(n,k)=\prod_{i<k}(q^n-q^i)$ of frames, then divide by $((q-1)/q)^k$, the passing probability of $k$ nonzero tests on unrestricted independent samples. The result $B(n,k)$ satisfies
\[
 B(n,0)=1,\qquad B(n,k+1)=B(n,k)+\frac{B(n-1,k)}{q^n-1}.
\]
It increases in $k$. Consequently
\[
 B(n+1,n+1)\le 1+\frac{(n+1)B(n,n)}{q^{n+1}-1}.
\]
For $q=2$ this gives $(2^n-n-1) B(n,n)<2^n$ by induction. Check $n\le5$ directly. For $n\ge5$ write $t=2^n$. After substitution and clearing positive denominators the required slack is
\[
 2t^2-(n+2)^2t+(n+1)(n+2)>0,
\]
which follows from $(n+2)^2\le2t$. Restoring the normalization gives $(2^n-n-1)P(n,n)<U(n,n)$. The union bound proves the claim for covers.

## Scope and comparison

[Ragel](https://arxiv.org/abs/2612.14642) proves the binary determinant rank by covering invertible matrices with supports of products. That proof evaluates character sums according to the ranks of subfamilies. We use the same test space. The hyperplane recurrence gives the exact maximum and equality criterion for all finite fields and all frame lengths. The argument here is elementary and independent of the character sum evaluation. We make no priority claim. In particular a bound for binary linear tests does not apply to tests linear over an extension field evaluated on inputs from the binary subfield. A cover with arbitrary local predicates could accept every frame with a single product.

## Verification

The [Lean modules](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use prefix `FrameCount`.

| Modules | Results |
|---|---|
| Hyperplane, Extension, Tuples, Recurrence | Counting on the kernel and the exact recurrence |
| Independence, Maximum, Sharp | Sharp bound with equality and coordinate example |
| Profile, Ratio, Binary | Relative probability, monotonicity and induction |
| Cover, Threshold | Union bound, binary lower bound and size-four counts |

[Independent checks](check.py) count incidences directly for every test family including zero tests over $(q,n)=(2,4),(3,3),(5,2)$ at every length. They also compare with the independent-tests case of the binary character formula through dimension thirty.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FrameCountThreshold
lake env python3 -B ../../tools/witness-rigidity/replay.py FrameCountAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/frames/check.py
```
