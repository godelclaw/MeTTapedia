# A rank obstruction for all ternary quadratic projections

Consider the [OpenGoat problem](https://opengoat.com/c/pnp/t/bc4708d0085543ff8b643573a64009fc47355fb1824a7334ad85d9600a9d9f58). The vector $Q(x,y,z)$ of quadratic equations is unrestricted apart from exactness. Here $x,y$ have $m$ ternary coordinates and the witness $z$ has $k$. We require
$$
\exists z,\ Q(x,y,z)=0
\quad\Longleftrightarrow\quad
\operatorname{supp}y\subseteq\operatorname{supp}x.
$$
This formulation includes arbitrary cross-site and input–witness products. It includes the [two-increment problem](../masks) as a special case.

**Theorem.** For every legal input $(x,b)$ with $h=\lvert\operatorname{supp} x\rvert<m-k$, some $v$ gives a derivative in the combined second-input and witness directions of rank **strictly below $2k$**. Explicitly, with $c_v=(x,b,v)$, the rank is that of the linear map
$$
(t,e)\longmapsto Q(c_v+(0,t,e))-Q(c_v-(0,t,e)).
$$
The index $v$ need not be a witness for this input. The first input is held fixed.

For $2k\le m$, every legal input with $2h<m$ therefore requires a rank at most $m-1$ somewhere over it. Having full rank $m$ in the second input alone at all indices at one such center already suffices for exclusion by [the affine graph theorem](../twins). Here one can count the additional rank carried by the witness variables. The combined rank is unchanged under every invertible linear change of the joint directions. In particular it survives adding an arbitrary linear function of the input to the witness, with the witness indices relabeled.

## Counting opposite lifts

Choose $u_i=0$ on the support of $x$ and $u_i=1$ elsewhere. Both $x+u$ and $x-u$ have full support. For each of the $3^m$ vectors $t$, choose witnesses for the two inputs $(x+u,b+t)$ and $(x-u,b-t)$. Write them as $v+e,v-e$ respectively, using the unique midpoint $v$. Place $(t,e)$ in the set $A_v$. Write $n_v=\lvert A_v\rvert$.

Let $D_v(d)=Q(c_v+d)-Q(c_v-d)$. This map is linear by quadraticity. Each $(t,e)\in A_v$ satisfies $D_v(u,t,e)=0$. Thus $A_v$ lies in one affine solution space and projects injectively onto the $t$ coordinates. If $r_v$ denotes the rank in the theorem, put $a_v=m+k-r_v$. We have
$$
\sum_v n_v=3^m,\qquad n_v\le 3^{a_v}.
$$

### The loss at a true midpoint

If $Q(c_v)=0$, then
$$
2n_v\le 3^{a_v}+3^h.
$$

Indeed, for nonempty $A_v$ choose any member as origin and translate into the kernel of dimension $a_v$. Reflect this translated set through zero. The union has size at most $3^{a_v}$. A point $(s,f)$ in the intersection means that some offset $p=(u,t,e)$ from our set occurs together with $p\pm d$, where $d=(0,s,f)$.

The three points $c_v+p$ and $c_v+p\pm d$ are zeros of $Q$. Its second difference along $d$ is constant, hence zero everywhere. At $c_v$ we also have $D_v(d)=0$. Together these imply $Q(c_v+d)=Q(c_v)=0$. Exactness forces $b+s$ to vanish outside the support of $x$. So does $s$, since $b$ does. The translated set still projects injectively to the second input. The intersection therefore has at most $3^h$ points. Inclusion–exclusion proves the inequality.

In particular, writing $W=\{v:Q(c_v)=0\}$, the complete estimate is
$$
2\cdot3^m \le 2\sum_v3^{a_v}
 -\sum_{v\in W}\max(0,3^{a_v}-3^h).
$$

If all $r_v\ge 2k$, each set has size at most $3^{m-k}$. Equality in the sum would require every set to have this size. There is at least one true midpoint by legality of $(x,b)$. At that midpoint the loss is strict when $h<m-k$, proving the theorem.

The single-witness counting principle here is useful beyond projections. When a set of assigned pairs lies in a low-dimensional affine space, its image under reflection can be used to count which directions remain compatible with a specified central answer. This works even when an algorithm chooses arbitrarily among many possible lifts.

## Controls

* For $m=2,k=1$ take the three rows $x=(1,t)$, second inputs $(a,b)$ and the two equations $(1+t)(a+b-z)=(1-t)(a-b-z)=0$. The middle row accepts exactly $b=0$, so $h=m-k=1$. The rank there is $2k$ for every $v$. The strict support threshold is sharp for this three-row argument.
* On the three rows $x=(t,t)$ the one equation $a^2+b^2=tz$ has the required projection, including the singleton middle row. At the center $(t,a,b)=(0,0,0)$ the rank is zero for every $v$. A singularity can occur in a valid three-row example. Neither control covers all nine choices of $x$.
* The componentwise system $y_i=x_i z_i$ is exact on every row for $k=m$. Its joint derivative has rank $m$ and the sparse hypothesis is empty.

The independent program `python3 -B local.py` checks the capacities on all three controls. It considers every permissible matching pair for a fixed midpoint and checks the reflected directions before selecting one offset per input. It also checks the intersection inequality for every subset with a chosen anchor in dimension at most two.

## Proof index and scope

The [Lean modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) start with `Tangent`. The [audit](../../TangentAudit.lean) lists the exported results.

| Result | Lean declaration in `Tangent` |
| --- | --- |
| Chosen witnesses give a partition | `pair_witness`, `partition` |
| Affine kernel and reflected pair | `Section.sub`, `Section.restore` |
| Intersection bound | `reflection`, `Section.true_bound` |
| Simultaneous capacities and their sum | `profile`, `aggregate` |
| Rank loss at every sparse legal input and at the origin | `drop`, `origin` |

This develops the [opposite-row argument](../twins) by measuring each kernel instead of requiring injectivity. The key addition is the intersection bound at a true midpoint. The underlying rank-nullity and second-difference identities are elementary. No priority claim is intended. The theorem constrains the singular cases without eliminating them. In particular a system of fewer than $2k$ equations meets the rank test automatically. Excluding half-size projections generally would need further information.
