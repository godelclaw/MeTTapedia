# All quadratic separators at minimum output dimension

The [OpenGoat ternary pair question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2) allows arbitrarily many output trits. This result solves the case of at most one output trit per pair and gives the complete list of maps in that case.

Write the letters as $(a_i,b_i)$ over $\mathbb F_3$. A word is legal if none of its letters is $(1,2)$ or $(2,1)$. Write $G$ for the legal words. Suppose
$$
P(x)=d+Lx+B(x,x)
$$
takes $m$ pairs to $r\le m$ trits. The map $B$ is bilinear with no symmetry or locality assumption.

**Classification.** $P(G)$ and $P(G^c)$ are disjoint if and only if there are independent output vectors $w_i$ and trits $c_i$ with
$$
P(x)=d+\sum_i \big((a_i-c_i(a_i+b_i))^2-(a_i+b_i)^2\big)w_i .
$$
Consequently $r=m$, $L=0$, and **$|P(G)|=2^m$ exactly**. All cross-site coefficients vanish. This statement concerns the symmetric part of the bilinear representation, since any alternating term is invisible on the diagonal.

[Chord.ternary](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ChordClassification.lean) gives the formula and count in the original coordinates. The same file contains `classification` for the equivalence and `structure_of` for vanishing across sites. The proof includes $m=0$.

## What the outputs remember

Put $t_i=a_i+b_i$ and $y_i=a_i$. Legality means $t_i=0\Rightarrow y_i=0$. Replacing $y_i$ by $y_i-c_i t_i$ preserves this test. Each mark $(y_i-c_i t_i)^2-t_i^2$ has three possible values.

| Value | Meaning | Number of letters |
|---|---|---|
| $1$ | Illegal | 2 |
| $0$ | Legal | 5 |
| $-1$ | Legal | 2 |

The independent $w_i$ make the entire vector of marks recoverable. This proves sufficiency and the exact count. For instance, an output with $k$ zeros has $5^k 2^{m-k}$ preimages. Every minimum-dimensional encoder for the single yes/no question therefore reveals a separate decision at each site and a further distinction among legal letters. That is an information constraint on the interface. It gives no running time lower bound.

For two sites, contribution `9c4afcc2741f` in the [parent discussion](https://opengoat.com/c/pnp/t/bc4708d0085543ff8b643573a64009fc47355fb1824a7334ad85d9600a9d9f58) already identified the product fibre sizes 25, 10, 10, 4 in a finite search. The classification gives those sizes in every output basis at minimum dimension, and their analogues at every length.

The remainder proves necessity. There are two ingredients from earlier work in this directory.

* [Trace symmetry](../trace) gives $r=m$, $L=0$, and a common nonzero fibre size modulo three. We can drop $d$.
* [Derivative matching](../quadratic) applies at every centre with all $t_i\ne0$, since the Jacobian has rank at most $m$. Let $e_i,v_i$ be the coordinate vectors for $t_i,y_i$. Write $A_i=J(t_i e_i+y_i v_i)$ and $D_i=Jv_i$. The nonzero $D_i$ split into proportionality classes of size one or two. In a singleton $A_i=0$. In a pair the $A_i$ are equal and nonzero. Taking one $D$ per class, one $A$ per pair and the $A_i$ at zero $D_i$ gives an independent family. See [the linear readings](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ChordProbes.lean) and [the matching rules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TurnPattern.lean).

Denote the coefficients of $y_i^2,t_i y_j,y_i y_j$ by $C_i,H_{ij},E_{ij}$ respectively, with $E_{ii}=2C_i=-C_i$. In particular $C_i\ne0$ by comparing $v_i$ to the origin.

## 1. Which scalar readings can forget the vertical variables?

Let $\lambda$ be any linear reading killing all $E_{ij}$ and $H_{ii}$. We prove that it kills all $H_{ij}$. This is [Blind.mixed](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ChordScalar.lean).

Fix nonzero signs $t_i$ and set $b_{ij}=\lambda H_{ij}$, $d_i=\lambda D_i=\sum_k t_k b_{ki}$. Call $i$ active if $d_i\ne0$. At an active site $f_i(y)=\lambda A_i$ is affine with nonzero slope
$$
R_i=t_i b_{i*}+d_i\pi_i,
$$
where $\pi_i$ is coordinate projection. At every $y$, each of $1,-1$ occurs evenly among the active $f_i(y)$ by matching.

**Parity on parallel hyperplanes.** Group these slopes by proportionality. On each of the three hyperplanes normal to $R_i$, sum the parity test for $1$. A nonparallel form contributes the same on all three by translation. A parallel form contributes an odd count on exactly one hyperplane. This excludes singleton groups. In a group of two the two $1$-sets coincide, since otherwise the three parities would vary. The same applies to $-1$, so the affine functions coincide. [The proof](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ChordHyperplane.lean) uses sums in $\mathbb F_2$.

**Counting over all signs.** Let $U$ be the sites ever active. Each such site has exactly two slots, $b_{i*}\pm\pi_i$. Both are realized up to scaling, since flipping $t_i$ leaves $d_i$ unchanged. Each direction represented among the slots has at least two occurrences at distinct sites. Hence there are at most $|U|$ directions. Subtracting the two slots yields a nonzero multiple of $\pi_i$. Thus the directions span at least $|U|$ dimensions. Equality follows, every direction occurs twice, and representatives of the directions are independent. In particular we may prescribe one value for each distinct active affine function at a fixed sign choice. See [the rank argument](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ChordRank.lean) and [the sign argument](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ChordRows.lean).

**Two points force the same partner.** Suppose $i$ is active. Set $f_i(y)=d_i$, giving $f_i(y+v_i)=2d_i$ in vertical coordinates. Both are nonzero. For every other direction choose an initial value avoiding equality with $f_i$ at both points. At most two trits are forbidden. This [simultaneous choice](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ChordIsolation.lean) forces the partner to be the other occurrence $j$ of this direction at both points. Proportionality has the same factor $d_j/d_i$ at both points. Since $D_i,D_j$ are affine along this line, the pair persists at the third point too. Now $A_i=A_j$ everywhere on the line. This is impossible since the quadratic coefficient of $A_i$ is $2C_i$ and $A_j$ is affine. Thus $d_i=0$ for every sign choice. Flipping individual signs shows $b=0$.

## 2. A symmetric-square identity from the second moments

For every linear reading $\mu$ and every $i,j$ we have
$$
(\mu C_i)(\mu H_{ij})+(\mu H_{ii})(\mu E_{ij})=0.
$$
This [identity](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ChordIdentity.lean) is automatic for $i=j$. Assume $i\ne j$. Write $E$ for summation on $G$ in $\mathbb F_3$, where $|G|=1$. The fibre sum of a quadratic is affine in the output by [the degree theorem](../trace). Dividing by the common nonzero fibre size gives a conditional average $\Delta f(P)$ with
$$
E[f h(P)]=E[\Delta f(P)h(P)]
$$
for every $h$, because $G$ is a union of fibres.

Put $f=t_i y_j$. Then $E[f q]=0$ for every quadratic $q$, since the initial $t_i$ requires another $t_i$ and two $y_i$ factors for a nonzero moment. Thus $E[\Delta f(P)q]=E[f\Delta q(P)]=0$. Write $\Delta f(P)=a+\lambda P$.

Testing against $t_k^2,t_k y_k,y_k y_l$ for $k\ne l$ shows $\lambda C_k=\lambda H_{kk}=\lambda E_{kl}=0$. Indeed over one legal letter the respective moments of $t^2,y^2,t^2y^2$ are $0,1,1$. Step 1 eliminates all remaining $t_k y_l$ terms. Testing against $1$ and $y_k^2-1$ removes the constant and each $t_k^2$. Thus only products $t_k t_l$ with $k\ne l$ remain.

Consequently $E[\Delta f(P)(\mu P)^2]=0$, since the two distinct $t$ factors require six more degrees. But $E[f(\mu P)^2]$ equals this expression. Its only surviving monomial is $t_i^2 y_i^2 y_j^2$, with coefficient twice the asserted left side. See the [one-letter computation](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ChordLocal.lean) and [contractions](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ChordContraction.lean).

## 3. Why the vertical partners cannot keep changing

We claim $H_{ii}$ is in the span of $C_i$. Otherwise take $\mu$ killing $C_i$ but nonzero on $H_{ii}$. Step 2 forces every $E_{ij}$ into the span of $C_i$. Indeed any reading killing $C_i$ must kill $H_{ii}$ or $E_{ij}$. Adding $\mu$ to a reading of the first kind proves it also kills $E_{ij}$.

Choose signs with $\mu D_i\ne0$ by flipping $t_i$. Along the three values of $y_i$, every $D_j$ changes only by a multiple of $C_i$. Keep all sites where $\mu D_j\ne0$ and $D_j/(\mu D_j)$ lies on the affine line through $D_i/(\mu D_i)$ parallel to $C_i$. This set is fixed throughout the variation, and contains every partner of a member. Normalized positions are affine in $y_i$. At each time there are at most two distinct positions by independence of the vertical directions inside this plane. Each position occurs at most twice. If a pair and a distinct position occur together, their two distinct directions span $C_i$, so the common radial label $A$ of the pair cannot lie in the span of $C_i$.

The sum of the three radial labels at $i$ is $C_i\ne0$. At every other site it is zero, by affinity. Name a time with $A_i\ne0$ time 0 and its partner $j$. Their positions cannot coincide twice, since then they coincide at all three times and their label sums agree. Choose time 1 with $A_j\ne0$ among the other two. There $j$ has a partner $k\ne i$. At time 2, $i$ and $k$ coincide since neither can coincide with $j$ again.

A fourth site $l$ would have to meet $k,i,j$ in that order. The sum of the positions of $i,j$ minus those of $k,l$ would then be affine, zero at times 1 and 2, and nonzero at time 0. Hence only $i,j,k$ occur. Their labels must be

| Site | Time 0 | Time 1 | Time 2 |
|---|---|---|---|
| $i$ | $A$ | 0 | $A$ |
| $j$ | $A$ | $-A$ | 0 |
| $k$ | 0 | $-A$ | $A$ |

Thus $2A=C_i$, contradicting independence at time 0. The abstract [three-frame proof](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ChordCycle.lean) and its [derivative application](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ChordConfined.lean) allow the matching to vary freely.

## 4. Recovering the entire encoder

Write $H_{ii}=c_i C_i$. Step 2 gives $H_{ij}+c_i E_{ij}=0$ by testing every reading nonzero on $C_i$. The [shear](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ChordShear.lean) $y_i\gets y_i+c_i t_i$ removes every $t_i y_j$ term. In these new coordinates $P=U(t)+V(y)$.

The lower bound already follows. If $U(t)=U(t')$, try adding a single vertical unit at any site to both inputs. Separation forces $t,t'$ to have the same support. All supports occur at $y=0$.

For the full classification, start at all $t_i=1$ and $y=0$. Every $D_i=0$, so the $A_i$ are independent. Changing $y_i$ to 1 leaves $A_j$ unchanged for every $j\ne i$. A nonzero $D_j=E_{ij}$ there forces a match with $i$, since no two unchanged labels agree. Therefore $E_{ij}$ is proportional to $C_i$. If $E_{ij}=-s C_i$ with $s\ne0$, then $V(v_j+s v_i)=V(v_j)$. Taking $t$ supported on $j$ contradicts separation. Hence all mixed vertical terms vanish.

Now [the earlier rigidity theorem](../turn) eliminates all other cross-site terms. The single-site quadratic is $u_i t_i^2+C_i y_i^2$. At $t_i=y_i=1$ the vertical derivative is nonzero and unpaired, so the radial derivative vanishes, giving $u_i=-C_i$. The $C_i$ are precisely the independent radial labels at $y=0$. Undoing the shear gives the formula.

## Scope and checks

One extra output can carry a mixed term alongside the independent marks. Whether arbitrary larger output spaces always give at least $2^m$ legal outputs remains open here. The [general lower bound](../kernels) applies without a dimension hypothesis. The proof uses the earlier derivative and grid-sum arguments linked above. The parity calculation, quadratic projection and three-frame argument are the steps that join those restrictions. We make no claim of historical priority.

[Direct checks](checks.py) use the original coordinates. They verify the mark and fibre tables for every input and shear up to four pairs. Starting with the 27 three-site mark maps, the script changes one linear or quadratic coefficient by either nonzero trit in one output. Of 4,374 changes, 243 still separate. All 243 affect only a single site's quadratic terms. Appending $a_1 a_2+a_1$ to the zero-shear marks gives 8, 16 and 32 legal outputs at lengths 2, 3 and 4. These computations are outside Lean.

From `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py ChordAudit
```

The [audit](../../ChordAudit.lean) lists the new results. From this directory run

```sh
python3 -B checks.py
python3 -B ../kernels/export.py minimum > Minimum.lean
```

The Mathlib-only export passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
