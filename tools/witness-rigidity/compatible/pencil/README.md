# Counting outputs when one group of variables enters affinely

For the [ternary pair question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2), put $t_i=a_i+b_i$ and $y_i=a_i$. A word is legal exactly when $t_i=0$ forces $y_i=0$ at every site.

**Theorem.** A quadratic map that separates legal from illegal words takes at least $2^m$ values on legal words if it is affine in $y$ for each fixed $t$. The output dimension is arbitrary. Terms $t_i y_j$ and $t_i t_j$ are unrestricted. [Pencil.ternary](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PencilPairs.lean) states this in the original coordinates.

For example, the observation $(t_i^2,(1+t_i)y_i)_i$ works. Each site keeps the zero test for $t_i$ and reads $y_i$ unaltered when $t_i=0$. One may append arbitrary mixed measurements or apply an injective affine transformation to the outputs. The [minimum-dimensional classification](../minimum) covers a complementary regime. For positive length every minimum-dimensional separator has a nonzero vertical square at every site.

## The reusable bound

Take a field $K$ with $2\ne0$, finite vector space $V$ of size $v$, and arbitrary vector space $Y$ over $K$. Write
$$
f(t,y)=P(t)+A(t)y,\qquad t\in K^m,\quad y\in V^m .
$$
Here $P$ is **arbitrary** and $A$ is affine with values in linear maps. Assume only
$$
A(t)d=0\quad\Longrightarrow\quad \mathrm{supp}(d)\subseteq\mathrm{supp}(t).
$$
For the ternary application compare $(t,0)$ and $(t,d)$. The first is legal, so a collision forces the second to be legal too.

Choose a parameter alphabet with $\ell$ symbols in $K$ such that at most $b$ ordered pairs sum to any particular nonzero value. Write $N$ for the image size with parameters in this alphabet and all hidden vectors allowed. [Pencil.bound](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PencilBound.lean) gives
$$
  (\ell v)^{2m}\le N \left[v\big(\ell^2+(v-1)b\big)\right]^m.
$$
For all nonzero symbols of a field of size $q$ take $\ell=q-1,b=q-2$. In particular the ternary case has $\ell=2,v=3,b=1$, giving $36^m\le N18^m$. All sampled words are legal.

## Why the support test buys a square

1. **Fix a difference.** For fixed $d$ the parameters with $A(t)d=0$ form an affine set. On that set any coordinate in the support of $d$ is constant and nonzero. Two distinct values would interpolate to zero, contradicting support. This is [Pencil.fixed](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PencilFixed.lean).
2. **Compare two collisions.** Fix ordered parameter words $s,t$ and the hidden sum $h$. Among collisions $f(s,y)=f(t,z)$ with $y+z=h$, choose one $(u,w)$ as origin. Subtraction gives $(A(s)+A(t))(y-u)=0$. Thus $d=y-u$ lies in the kernel at the midpoint. It identifies the collision since $z=h-y$.
3. **Count in the other order.** For fixed $d$, every coordinate where $d_i\ne0$ now fixes a nonzero sum $s_i+t_i$, leaving at most $b$ ordered pairs. A zero coordinate permits $\ell^2$. Sum over $d$, multiply by $v^m$ for the hidden sum and apply Cauchy–Schwarz. For ternary signs a nonzero sum fixes **both** signs. Tracking a single sign would lose a factor of two at each such coordinate.

The [product estimate](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PencilEnergy.lean) only needs a bound on the possible parameter pairs at each coordinate for repeated collisions. It does not require the observation to be polynomial. The affine argument supplies that bound here.

## Controls and verification

[checks.py](checks.py) enumerates all $3^8=6561$ normalized two-site pencils $A(0)=I$ with two output trits. Exactly 1369 satisfy support. Testing arbitrary offsets on the four sign words up to identical cosets gives minimum image size 7 and maximum ordered collision count 324. In 24 supported pencils every individual sign slice has size 3. Thus looking for one large slice would miss the conclusion. These counts concern the abstract support hypothesis.

* With injectivity at zero alone, the six-site pencil multiplying the first three coordinates by $1+t_1$ and the last three by $1-t_1$ gives only $27+27-1=53$ outputs on signs.
* Dropping affinity, $A(t)=1-t^2$ satisfies support at one site and vanishes on the signs.
* A genuine quadratic mark $y^2-t^2$ separates but has 20 ordered collisions on the six sampled inputs. The estimate of 18 fails, although its image still has size two. This isolates an obstacle to using the same uniform count for general quadratic maps.

Run `python3 -B checks.py` here for the finite tests. [PencilAudit.lean](../../PencilAudit.lean) lists the Lean results. From this directory `python3 -B ../kernels/export.py pencil` writes the standalone proof to standard output.
