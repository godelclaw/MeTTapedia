# How many observations certify minimum derivative rank?

Assume a quadratic map $P=d+Lx+B(x,x)$ over $\mathbb F_3$ separates the legal and illegal words in the [ternary problem](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2). Its $m>0$ letters have coordinates $(t_i,y_i)=(a_i+b_i,a_i)$. A word is legal when $t_i=0$ implies $y_i=0$ at every site. A sign centre has every $t_i\ne0$. Let $J_x=L+B(x,-)+B(-,x)$.

The decision problem here is whether $\operatorname{rank}J_x\le m$ at **every** sign centre. A positive answer gives the [product classification and exact legal image size](../rank). In particular $P$ has at least $2^m$ legal values in that case. The separation promise is essential.

## Results

These are worst-case costs over unrestricted output dimensions, counting exact deterministic observations. Each row has its own unit of cost.

| Information returned | Choice of inputs or weights | Observations for $m$ sites | At $m=12$ |
|---|---|---:|---:|
| Full derivative at one input, with optional value | Even adaptive | $2m+1$ | 25 |
| One flag bit per site at a sign centre | Fixed | Between $2m+1$ and $9m+6$ | 25 to 114 |
| One weighted sum of output vectors | Fixed | $2m^2+3m$ | 324 |
| One output vector | Fixed | $2m^2+3m+1$ | 325 |
| One output vector, restricted to sign centres | Even adaptive | Impossible | Impossible |

The proof gives three exact finite costs. For derivatives a single reference separator forces every correct decision tree to visit an affinely spanning set. For fixed linear measurements, two reference separators force recovery of **every quadratic up to an additive constant**. This holds even though the required answer is just one bit. A nonempty set of point evaluations also determines the constant once the derivative is known.

The table does not equate the cost of returning a whole Jacobian with that of returning a vector. It makes no claim that adaptive value queries require as many samples as fixed ones. A derivative can reveal much more per call. Flags can be implemented with comparisons of pairs of values, using up to $4m$ evaluations per centre. The endpoints can lie outside the sign centres.

## Full derivatives and adaptive sampling

Write $n=2m$. The derivative is affine in $x$. Start at $(t_i,y_i)=(1,0)$ everywhere. Change one coordinate by adding one, giving $n$ more sign centres. [This frame determines $J$ everywhere](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/UniversalProbeFrame.lean). If computation is a concern, the flag test below also gives a linear number of places to check after interpolation.

For the converse, attach one scalar to a fixed separator, giving
$$
P_{a,f}(x)=\left((y_i^2-t_i^2)_i,\ (a+f(x))^2\right),
$$
with $f$ any linear form. The first coordinates already separate. The [square criterion](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/UniversalProbeSeparation.lean) says minimum rank holds exactly when $f=0$.

To see why, let $u_i$ retain only the centre letter at site $i$ and let $v_i$ increase $y_i$ by one. If $y_i\ne0$, the original vertical column $J_xv_i$ is nonzero. The classification forces the radial column $J_xu_i$ of a minimum-rank separator to vanish. So $(a+f(x))f(u_i)=0$. Negate the letter at $i$, leaving all others alone. The new centre is $x+u_i$ in characteristic three. If $f(u_i)\ne0$, then $a+f$ vanishes at both points, a contradiction. Two such letters span the local plane. This proves $f=0$.

At any point where $a+f$ vanishes, the added square and its derivative are both zero. Thus a list on which the reference $P_{0,0}$ is recognized must affinely span the input space. This [criterion is exact](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/UniversalProbeCriterion.lean). Even a [decision tree](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/UniversalProbeAdaptive.lean) has to obtain that many observations on $P_{0,0}$, since agreement on its path forces the same replies and choices. The lower bound uses $m+1$ output trits and permits queries anywhere.

For values restricted to sign centres, compare the last coordinates $1$ and $t_i^2$. They always agree there. The square criterion gives opposite answers.

## A fixed list for flags

Flag site $i$ if $A_i=J_xu_i$ and $D_i=J_xv_i$ are both nonzero. At minimum rank no site ever flags. Conversely, if no site flags anywhere, at most one column per site contributes to the rank. The [previous test](../probe) detects each nonquiet site separately with $2m^2+2m+1$ centres. To decide the **global** question we can use fewer centres for large $m$.

1. Test the six constant sign words.
2. Use the three constant words $(t,y)=(1,0),(1,1),(-1,0)$ as anchors. From each anchor change one site in one of three ways. Either add $1$ or $-1$ to its $y$, or negate its $t$.
3. Accept exactly when none of these centres has a flag.

Here is the [proof](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/UniversalProbeFlags.lean). Write $H=B+B^\top$ and let $h_i$ increase $t_i$ by one. On a vertical line at $j\ne i$, the columns $D_i,A_i$ are affine. If their zero sets cover three points, one column vanishes identically.

* If $H(v_i,v_j)\ne0$, the vertical column varies, so the radial column vanishes on each of the lines through the anchors. Thus $H(u_i,v_j)=0$ for both $u_i=h_i$ and $u_i=h_i+v_i$, a contradiction.
* Consequently changing from the first to the second anchor changes $D_i$ by just $H(v_i,v_i)$. If $D_i$ vanished at all three anchors, then $B(v_i,v_i)=0$ and $L(v_i)=0$ by the antipodal anchors. Zero and $v_i$ would have equal values and opposite verdicts.
* Choose an anchor with $D_i\ne0$. On its vertical line at $j$ the radial column must vanish, giving $H(h_i,v_j)=0$. This works at every ordered pair. Now a sign change at $j$ also leaves $D_i$ unchanged, so comparison of the radial columns gives $H(h_i,h_j)=0$.

All mixed coefficients between different sites vanish. Each site's two columns depend only on its own letter, and the six constant words test all possibilities. This argument uses absence of flags at **all** sites in the list. When there is a flag, it gives no guarantee that every nonquiet site appeared.

## Why fixed linear measurements require quadratic interpolation

A measurement has the form $\sum_x k(x)P(x)$ with scalar weights, shared across the output coordinates. Each row of weights is fixed before any values are seen. For any family of rows, the following are equivalent.

1. On separating maps with $2m+1$ output trits the answers determine the rank condition.
2. Every scalar quadratic annihilated by all rows has zero derivative everywhere.
3. For any output dimension the answers determine the entire derivative everywhere.

For the hard implication, take the two [reference maps](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/UniversalProbeFans.lean)
$$
x\longmapsto ((1+\epsilon t_i)(t_i,y_i))_i,\qquad \epsilon=1,-1.
$$
Both separate and have minimum rank. Adjoin a scalar quadratic $q$ invisible to the measurements in place of a zero last coordinate. At any sign centre one choice of $\epsilon$ has nonzero vertical column at site $i$, and the other has nonzero radial column. If both enlarged maps still pass, the [complementary columns](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/UniversalProbeComplement.lean) force $J_qv_i=J_qu_i=0$ at every sign centre. The frame extends this to all inputs. Conversely, apply the scalar condition to every linear reading of the difference of two maps with agreeing observations. This proves the [measurement criterion](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/UniversalProbeObservation.lean).

A scalar quadratic in $n$ variables has $D=n+\binom{n+1}{2}$ independent nonconstant coefficients. Choose symmetric bilinear coefficients, possible since $2$ is invertible. [The derivative recovers all of them](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/UniversalProbeParameters.lean). Counting their $3^D$ possibilities gives the [lower bound](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/UniversalProbeCost.lean). Point evaluations also see the constant once the derivative is known, so they require $D+1$ rows. For the [matching upper bounds](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/UniversalProbeStencil.lean), take the origin, the basis vectors $e_i$, and all $e_i+e_j$ for $i\le j$. Subtracting the origin value in each other row gives $D$ contrasts.

The dimension count and interpolation argument are classical. For the corresponding interpolation matrix over the reals see [Bandeira, Scheinberg and Vicente, Section 2](https://www.mat.uc.pt/preprints/ps/p1114.pdf#page=8). The additional step here derives the necessity of interpolation from the separation promise and the two complementary examples. The path argument uses the same principle as the [adaptive index coding proof](../). These results characterize an observation problem. They leave the unrestricted legal image bound open.

## Checks

Run `python3 -B checks.py` here. The script enumerates all 512 subsets of the one-letter input space and all 726 nonconstant scalar quadratics. Exactly 72 six-point sets determine the answer from values and 72 three-point sets affinely span. For one through four sites it compares the linear constraints on an added scalar quadratic at the flag list and at all sign centres, separately for each local factor. For twelve sites it deletes each of the 25 frame points in turn and checks that a hidden square evades the remaining observations while the 114-centre test detects it.

The [Lean audit](../../UniversalProbeAudit.lean) lists the mathematical results. Use `python3 -B ../kernels/export.py universal` for the standalone proof with Mathlib imports.
