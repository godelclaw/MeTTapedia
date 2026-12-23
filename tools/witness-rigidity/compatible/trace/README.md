# Symmetry at the minimum output dimension

Consider the [OpenGoat ternary pair question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2). For $m$ pairs over $\mathbb F_3$, let a word be legal when it contains neither $(1,2)$ nor $(2,1)$. A quadratic observation
$$
P(x)=b+Lx+B(x,x)
$$
separates legal from illegal words. The map $B$ can have arbitrary cross terms.

**If the output has at most $m$ trits, it has exactly $m$, the linear map $L$ is zero, and $P$ is onto.** Thus $P(-x)=P(x)$ everywhere. All output classes have the same nonzero size modulo three. Every class has vector sum zero over the field.

[Trace.pairs](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TracePairs.lean) uses the original coordinates and separation hypothesis. The [counts](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TraceCounts.lean) and [first moments](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TraceBalanced.lean) are stated after an invertible linear change at each site.

The symmetry is a restriction on the encoder itself. A quadratic map that permits the required decoding cannot even use a nonzero linear term at this dimension. The subsequent [classification](../minimum) uses this symmetry to prove that exactly $2^m$ legal outputs occur at minimum dimension. The [unconditional bound](../kernels) still applies with any output dimension.

## A general summation rule

For $P:\mathbb F_3^n\to\mathbb F_3^r$ of degree at most $e>0$ per coordinate and a polynomial $f$ of degree at most $d$, form
$$
T_P f(y)=\sum_{P(x)=y} f(x).
$$
All sums here are in $\mathbb F_3$. The [degree theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TraceSum.lean) gives
$$
\deg T_P f \le \left\lfloor \frac{d+2re-2n}{e}\right\rfloor.
$$
A negative bound means that the function vanishes. For quadratics with twice as many inputs as outputs, summing over a class at least halves the degree. In particular constants and linear functions both give constant sums.

Expand the indicator of an output as
$$
\prod_{j=1}^r\big(1-P_j(x)^2-P_j(x)y_j-y_j^2\big).
$$
The coefficient of $y^a$ has input degree at most $e(2r-|a|)$. After multiplying by $f$, the sum over the input grid vanishes whenever $d+e(2r-|a|)<2n$. Indeed some variable in each monomial then has exponent zero or one and its trit sum is zero. This argument uses the classical grid sum in [Serre's proof of Chevalley–Warning](https://www.math.purdue.edu/~jlipman/MA598/Serre-Course%20in%20Arithmetic.pdf#page=15). Keeping the output variables gives the entire degree profile at once.

Related calculations include the [degree bound on the number of outputs](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PaletteDimension.lean) and the legal-flat rank test in OpenGoat contribution `617c0689861f` on the [parent thread](https://opengoat.com/c/pnp/t/bc4708d0085543ff8b643573a64009fc47355fb1824a7334ad85d9600a9d9f58). Our argument sums over the entire input grid and then uses the legal union of output classes to determine the constants.

## Why the whole linear part vanishes

Let $G$ be the legal words and $A=P(G)$. The legal set has size $7^m=1$ in the field. Its vector sum is zero by symmetry. Since it is a union of entire fibres, the common count $c$ and common vector sum $v$ obey
$$
|A|c=1,\qquad |A|v=0.
$$
So $c\ne0$, every output occurs and $v=0$. Fewer than $m$ output trits would give $c=0$ by the degree theorem. For every scalar function $h$ on the outputs and every input coordinate $u$ we now have
$$
\sum_{x\in G} u(x)h(P(x))=0.
$$

At site $i$ use $t_i=a_i+b_i$ and $y_i=a_i$. Legality says $t_i=0\Rightarrow y_i=0$. Write $e_i,v_i$ for the unit directions of $t_i,y_i$ respectively. For any linear reading $\lambda$ put $\ell=\lambda L$, $q(x)=\lambda B(x,x)$.

1. Choose $u=y_i$ and $h(P)=\lambda(P-b)$. The even part $q$ disappears after multiplication by $y_i$ and summation over opposite words. The remaining sum is $\ell(v_i)$ because over one legal letter the sum of $y^2$ is one and the sums of $y,ty$ are zero. Hence $Lv_i=0$.
2. The origin is legal and $v_i$ is illegal, so $B(v_i,v_i)\ne0$.
3. Choose $u=t_i$ and $h(P)=\lambda(P-b)^2$. Opposite words leave only the mixed term, giving $\sum_G t_i\ell(x)q(x)=0$. For fixed other letters $\ell(x)=a+t_i\ell(e_i)$. The factor $t_i$ lets us sum over all nine letters, since excluded letters have $t_i=0$. Summing first in $y_i$ kills the constant and linear terms of $q$ in $y_i$ and returns $-q(v_i)$. Summing in $t_i$ then gives $\ell(e_i)q(v_i)$. The remaining letters have total mass one.
4. Thus $\lambda(Le_i)\lambda(B(v_i,v_i))=0$ for every $\lambda$. A linear reading can be nonzero on any two given nonzero vectors. Consequently $Le_i=0$. Together the $e_i,v_i$ form a basis, proving $L=0$.

The [one-letter identities](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TraceLetter.lean) and [symmetry proof](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TraceHomogeneous.lean) work with general bilinear presentations.

## Boundary and independent checks

One extra output trit can carry any linear measurement alongside the separating marks $y_i^2-t_i^2$. For instance, outputting $y_1$ as well destroys symmetry for every positive length. The degree bound at $m+s$ outputs allows first moments up to degree $2s$.

[The independent calculation](checks.py) finds all six separating one-site scalar maps up to constant translation. For two sites and two outputs the theorem removes eight scalar linear coefficients. There are ten quadratic monomials per output, giving $(3^{10}-1)/2=29,524$ nonzero scalar forms up to scaling. The calculation considers every pair of distinct lines. For each cross-pair of a legal and an illegal input it records the scalar forms distinguishing them. For the first chosen form, intersect the sets of possible second forms over all the cross-pairs it misses.

There are 54 separating unordered pairs of lines. Each two-dimensional span has four lines, hence six such pairs. These nine spans all have four legal outputs, in agreement with the [independent derivative-based calculation](../quadratic). The script also checks 3,528 pushforwards against the degree bound by interpolating their tables directly. The finite enumerations are outside Lean.

From `lean/mettapedia` run the [audit](../../TraceMomentsAudit.lean) with

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py TraceMomentsAudit
```

From this directory run

```sh
python3 -B checks.py
python3 -B ../kernels/export.py trace > Trace.lean
```

The Mathlib-only export passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
