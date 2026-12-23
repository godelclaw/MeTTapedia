# Common directions in the derivative images

Consider the [ternary separation question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2). For $m$ letters $(a_i,b_i)$ write $t_i=a_i+b_i$ and $y_i=a_i$. A letter is illegal if $t_i=0$ and $y_i\ne0$. Let $P=d+L+B(x,x)$ separate the legal words from the others. Write $H(u,v)=B(u,v)+B(v,u)$ and $J_c=L+H(c,-)$.

Here the output dimension is unrestricted. Assume **minimum derivative rank** at all sign centres, meaning $\operatorname{rank} J_c\le m$ whenever all $t_i\ne0$. The [transversal theorem](../quadratic) gives equality.

Let $v_i$ be the direction increasing $y_i$ at fixed $t_i$. Write $C_i=B(v_i,v_i)$, $E_{ij}=H(v_i,v_j)$. Form the space
$$
 U=\operatorname{span}\left(\{C_i\}_i\cup\{E_{ij}:C_i\ne C_j\}\right).
$$

**Every sign-centre derivative image contains $U$.** In particular its dimension is at most $m$. Under the stated assumptions the following are equivalent.

* $\dim U=m$.
* The $C_i$ are independent.
* The derivative images at all sign centres coincide.
* $U$ is the span of all $P(x)-d$.

In any of these cases $L=0$ and for some trits $c_i$,
$$
 P(x)=d+\sum_i \big((y_i-c_i t_i)^2-t_i^2\big)C_i .
$$
Thus the legal image has **exactly $2^m$ values**. The mixed coefficient test can also rule out a proposed separator. If the squares are dependent but including the indicated mixed coefficients gives dimension at least $m$, the separation and rank assumptions cannot both hold.

See [the equivalences](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NormalSpaceRank.lean) and [the theorem in the original coordinates](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NormalSpacePairs.lean). The derivative rank assumption alone allows changing images. For instance $(t^2+t,(1+t)y)$ separates at one site, has rank one at all six sign centres, visits four distinct derivative lines and gives four legal values. Its vertical square is zero. The [classification at minimum rank](../rank) also treats varying derivative images.

## A parity calculation with two independent readings

At a fixed sign centre $c$, let $u_i$ equal the centre letter at $i$ and be zero elsewhere. Write $A_i=J_c u_i$, $D_i=J_c v_i$. By [matching](../quadratic), if both are nonzero there is a unique partner with identical $A$ and proportional nonzero $D$. The spans $R$ of the $A_i$ and $V$ of the $D_i$ are [disjoint](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NormalSpaceSpans.lean), since each uses its own part of the selected basis.

Choose a linear reading $\mu$ killing $R$ and another $\nu$ killing $V$. Let $w=\sum_i w_i v_i$, $e_i=H(w,v_i)$ and $z_i=\mu(H(w,u_i)+w_iD_i)$. At the centres $c\pm w$ the vertical readings are $\pm\nu(e_i)$. Reading the new radial columns with $\mu$ at the first and $-\mu$ at the second gives
$$
 z_i\pm w_i\mu(e_i).
$$
At both centres, among sites with nonzero vertical reading, each nonzero radial label occurs an even number of times. This follows by matching, including when a projection sends some vectors to zero.

For $t\in\{1,-1\}$, add the two parity tests. At site $i$ the label $t$ is counted oddly exactly when
$$
 w_i\ne0,\qquad \mu(e_i)\ne0,\qquad \nu(e_i)\ne0,\qquad z_i\ne t .
$$
The sum of these indicators vanishes modulo two. [The displacement law](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NormalSpaceLaw.lean) and [its support consequences](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NormalSpaceSupport.lean) hold for arbitrary $w$.

* On one site this forces $E_{ii}=-C_i$ into **$R$ or $V$**. Otherwise choose readings detecting it on both sides, then a nonzero label different from $z_i$.
* On two distinct sites take $w=v_i+v_j$. Put $x=E_{ii}+E_{ij}$ and $y=E_{jj}+E_{ij}$. Being detected by both readings is equivalent for $x$ and $y$. Otherwise one label produces precisely one hit.
* Suppose $E_{ij}$ lies outside the derivative image. Choose a reading $f$ killing that image and detecting $E_{ij}$. Then $f(x)=f(y)\ne0$. For any $\mu$ killing $R$, subtract a multiple of $f$ so that the resulting reading kills $x$. Pair it with $f$ as the second reading. The equivalence forces the adjusted reading to kill $y$ too. Thus $x-y\in R$. Interchanging the roles gives $x-y\in V$. Disjointness forces $C_i=C_j$. This proves [the mixed coefficient claim](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NormalSpaceMixed.lean).

Finally, the span of the sign-centre derivative images equals the span of $P(x)-d$. The inclusion in one direction uses $J_c u=P(c-u)-P(c+u)$. Conversely every $x$ is a sum of two sign centres $a,b$ and $P(x)-d=-J_a x-J_b x$. If the images coincide they therefore give a single $m$-dimensional output space. Choose coordinates there and apply the [minimum-dimensional classification](../minimum). The [reduction](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NormalSpaceReduce.lean) lifts its conclusion back to arbitrary output spaces.

## A finite test on three sites

This paragraph uses enumeration outside Lean. **At three sites with the same rank assumption there can be no matched pair.** Consequently [the zero-column theorem](../quadratic) applies. It also follows at any length that, given a pair and any third site, some sign-centre variation on just those three sites must give a link from the triple to its complement. Otherwise, freezing the other letters gives a three-site separator of derivative rank three at every sign centre. Indeed each internal singleton contributes one direction and each internal pair two by matching.

Here is the finite test. Normalize the centre to $(t_i,y_i)=(1,0)$ by scaling and shearing each letter. Permute the pair to the first two sites and change the sign of a vertical coordinate if needed to give $D_1=D_2$. The common radial and vertical vectors and the third site's one nonzero vector are independent. Hence two linear readings of the outputs have gradients $111100$ and $121200$ in interleaved sum and first-entry coordinates.

For each required gradient at this centre, [readings.cpp](readings.cpp) enumerates all symmetric Hessians of scalar quadratics satisfying the parity test at every sign centre. The 21 free entries are assigned in groups of 11, 7 and 3. Once the first $2i$ columns are fixed, variations at the first $i$ letters determine every derivative, so a failed parity test there rejects every completion. Constants never affect equality.

[checks.py](checks.py) finds 272 possible Hessians for each of the two gradients. The sum and difference must pass parity as well. This leaves 3717 ordered choices. Every remaining scalar reading can be adjusted by these two to have gradient zero on the pair. Up to scaling its last two entries are then $00$ or the one allowed by the third site's type, $10$ or $01$. Keep all such candidates whose sum and difference with each chosen reading pass parity. This may retain incompatible readings. Even this larger family identifies some legal and illegal words with the third letter fixed in **all 7434 cases**, ruling out the pair.

Run the finite tests from this directory with

```sh
c++ -std=c++17 -O3 readings.cpp -o readings
python3 -B checks.py ./readings
```

The general theorems use [NormalSpaceAudit.lean](../../NormalSpaceAudit.lean). From this directory `python3 -B ../kernels/export.py normal` prints their Mathlib-only proof.
