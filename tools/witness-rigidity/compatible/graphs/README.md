# Quadratic maps that are affine along a graph

The [OpenGoat question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2) concerns quadratic observations $P=d+L+B(x,x)$ that separate legal and illegal words. Use the sum and the first entry as coordinates of a letter. A zero sum with a nonzero first entry is illegal.

**Graph criterion.** Split the sites into sets $I,J$ of sizes $k,h$ with $k+h=m$. In the table, $y$ and $a$ run through all $k$ and $h$ trits respectively. Take any linear map $D$ from these $m$ trits to $h$ trits.

| Sites | Sum | First entry |
|---|---|---|
| $I$ | $0$ | $y$ |
| $J$ | $a$ | $D(y,a)$ |

Let $U$ be the resulting linear subspace. If $B(u,u)=0$ for every $u\in U$, then **the legal image has size at least $2^m$**, in any output dimension. The matrix of $D$ can be dense. It suffices to check a basis of $U$ and the sums of pairs of distinct basis vectors, by polarization. [GraphFlat.ternary](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GraphFlatPairs.lean) gives the Lean statement.

* $h=0$ gives the [vertical pencil theorem](../pencil).
* $k=0$ includes all the [minimum-dimensional separators](../minimum). For marks $(y_i-c_i t_i)^2-t_i^2$ take $D(a)_i=(c_i+1)a_i$.
* If the input has an additional output measurement, the criterion still works whenever its quadratic part vanishes on the same subspace. It also suffices to have a linear reading of the outputs which both preserves separation and meets the criterion.

## Why the two kinds of site can be counted together

Translate the table by giving sites in $I$ arbitrary sums $t$ and adding one to every first entry in $J$. On this translate write
$$
 f(t,y,a)=R(t)+M(t)(y,a).
$$
The quadratic vanishing makes $M(t)$ linear on the pair $(y,a)$, with affine dependence on $t$. Nothing in the count restricts $R$.

**Kernel restriction.** If $M(t)(y,a)=0$, then $a=0$ and $y_i=0$ wherever $t_i=0$. Indeed start at $(t,0,b)$ with $b$ everywhere nonzero. It is legal and so is $(t,y,b+a)$ by the collision. This already proves the condition on $y$. If $a_j\ne0$, choose $b_j=-a_j$. Legality requires $1+D(y,b+a)_j=0$. Negate $b,y,a$ while keeping the same $t$. The new collision requires $1-D(y,b+a)_j=0$, a contradiction. [GraphFlat.kernel](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GraphFlatSupport.lean) only needs separation within each fixed parameter.

**Collision count.** Sample $s,t$ from sign words on $I$, and use all vertical trits $y,z$ and sign words $a,b$ on $J$. Each input is legal. Fix $s,t$ and $v=y+z$ in a collision
$$
 f(s,y,a)=f(t,z,b).
$$

1. Temporarily allow $a,b$ to be arbitrary trits. The possible pairs $(a,b)$ form an affine set when nonempty. On this set $(a,b)\mapsto a+b$ is injective. For two collisions with equal horizontal sum, the first differences $(y-y',a-a')$ are killed by $M((s+t)/2)$. The kernel restriction forces $a=a'$, hence $b=b'$. The affine set has at most $3^h$ elements.
2. On returning to signs, at most **$2^h$** pairs remain. Indeed a varying coordinate divides an affine set into three equal slices, with at most two occupied by sign pairs. Iterate, stopping if there is at most one sign pair. [GraphFlat.alphabet](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GraphFlatAlphabet.lean) works over any finite field with any family of separating linear readings taking at most a specified number of values.
3. For each fixed $(a,b)$ subtract one collision. The possible vertical differences $d$ satisfy $M((s+t)/2)(d,0)=0$. The [fixed coordinate lemma](../pencil) fixes both ordered signs at each site of the support of $d$. Thus the sum of vertical kernel sizes over $s,t$ is at most $(4+2)^k$. There are $3^k$ choices of $v$.

The $6^k2^h$ sampled inputs have at most $18^k2^h$ ordered collisions. Cauchy–Schwarz gives $2^{k+h}$ outputs. [GraphFlat.bound](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GraphFlatBound.lean) states the abstract count under just the midpoint and kernel laws.

## A case that requires coupling

Write two letters as $(s,y),(a,b)$ in sum and first-entry coordinates. Consider
$$
 P=(s^2,y,a,(b-y)^2,sb).
$$
We can test the first letter. For the second, when $s\ne0$ the last coordinate detects $b=0$. When $s=0$, the only case still relevant is $y=0$, when the fourth detects $b=0$. Thus $P$ separates.

The first and fourth quadratic parts force $s=0$ and $b=y$ on any common zero subspace. Their joint zero set is exactly a two-dimensional graph, and $sb$ vanishes there too. Its off-site entry is essential. The legal and illegal images have 34 and 23 elements. Every nonzero output direction is represented by a difference between the two images, so **no smaller linear quotient preserves separation**. This connects the graph criterion with [maximal compatible compressions](..).

[checks.py](checks.py) varies the fifth output over all 1093 projective choices modulo constants and the four fixed readings, subject to quadratic vanishing on this graph. Exactly 54 separate and 26 of these allow no further linear compression. It also checks the equality example of two independent marks and a control outside the hypothesis. Reading all four coordinate squares separately leaves no nonzero common zero subspace, even though its legal image has size nine. The graph criterion is sufficient. The unrestricted lower bound remains open here.

Run `python3 -B checks.py` for the finite tests. [GraphFlatAudit.lean](../../GraphFlatAudit.lean) lists the kernel checks. From this directory `python3 -B ../kernels/export.py graphs` prints the standalone Lean proof.
