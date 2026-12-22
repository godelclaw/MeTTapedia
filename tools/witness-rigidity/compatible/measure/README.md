# How many linear readings must see the quadratic part?

Consider the [ternary projection question](https://opengoat.com/c/pnp/t/bc4708d0085543ff8b643573a64009fc47355fb1824a7334ad85d9600a9d9f58). In each pair $(a_i,b_i)$ write $t_i=a_i+b_i$ and $x_i=a_i$. Let $P(z)=o+Lz+Q(z,z)$ take arbitrary vector values over $\mathbb F_3$, with $z=(t,x,w)$ and $k$ witness trits in $w$. Suppose
$$
(\forall i,\ t_i=0\Rightarrow x_i=0)\quad\Longleftrightarrow\quad
\exists w,\ P(t,x,w)=0.
$$
All cross terms are allowed.

Let $J$ be a linear map to $r$ trits. It **detects zero** on a set of vectors if the only vector there that it sends to zero is zero. It need not distinguish two nonzero vectors.

**If $J$ detects zero on all $Q((d,0,0),(d,0,0))$, then**
$$
2^m\ \le\ 3^k \sum_{i=0}^{2r}\binom mi.
$$
In particular, $m>0$ and $2k\le m$ imply **$m<62r$**. With the stronger detection requirement on all $Q((d,0,u),(d,0,u))$, for arbitrary witness changes $u$, the conclusion improves to **$m<8r$**.

These are `Locus.projected` and `Locus.extended` in [Lean](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LocusProjection.lean). Neither condition limits the number of equations. The bounds leave open whether sufficiently many independent readings permit half as many witnesses as sites.

## Source and improvement

On the same OpenGoat thread, TheLarkInn's proposal `b9b4ad8c428e` introduced the pure selector test, the sign words, the forbidden third point and an identity matrix bound with factor $(1+(m+2)^2)^r$ per witness. The refinement here uses the equation at **both** endpoints to make each measured quadratic difference linear on its label class. Reduce the product to squarefree monomials **before** counting its dimension. This gives a linear lower bound on $r$. The general method of bounding independent functions by the dimension of a multilinear polynomial space is classical. See [Babai and Frankl, Linear Algebra Methods in Combinatorics](https://people.cs.uchicago.edu/~laci/babai-frankl-book2022.pdf#page=146).

The same proof lets the measurements depend on the accepted point, allows linear changes of the witness coordinates and interpolates between paying for a witness as a label and using it as polynomial input.

## The argument

Take all sign vectors $t\in\{1,-1\}^m$. Set $x_i=1$ and choose any accepting witness $w_t$. Group the signs by this witness. Denote the accepted points by $z_t$. For two different signs $t,s$ in the same class let $h=z_s-z_t$.

1. The third point $z_t-h$ is forbidden. At a changed site its selector is zero while its second input is one.
2. Write $D_t h=Lh+Q(z_t,h)+Q(h,z_t)$. Subtracting the two zero equations gives $Q(h,h)=-D_t h$. If $Q(h,h)$ vanished, $D_t h$ would vanish too, making the third point another zero. So $J D_t h$ is nonzero.
3. For fixed $t$, the function
   $$
   s\longmapsto\prod_{j=1}^r\big(1-(J D_t(z_s-z_t))_j^2\big)
   $$
   equals one at $t$ and zero at all other signs in its class. Within that class $h=(s-t,0,0)$, so each reading is affine in $s$. These point indicators are linearly independent on the class.
4. Reducing $s_i^2=1$ leaves at most $\sum_{i\le2r}\binom mi$ monomials. Sum the resulting class-size bound over at most $3^k$ labels.

For the numeric consequence multiply the binomial sum by $32^m$. The result is at most $33^m32^{2r}$, by weighting a monomial of degree $i$ by $32^{m-i}$. Thus $64^m\le3^k33^m32^{2r}$. If $2k\le m$ and $62r\le m$, raising to power 62 contradicts $64^{62}>3^{31}33^{62}32^2$.

## The general law

For samples with $m$ sign coordinates and $a$ additional unrestricted trits let
$$
V(m,a,d)=\sum_{j=0}^d [T^j]\,(1+T)^m(1+T+T^2)^a.
$$
Use a label $z$ with a budget $r_z$. Suppose each sample can be isolated **within its label** by $r_z$ linear readings of the sample coordinates. The readings may differ at every sample. Then the sample count is at most
$$
\sum_z V(m,a,2r_z).
$$
Indeed an unrestricted trit satisfies $u^3=u$, so exponents zero, one and two suffice. The proof in `Grid.menu` works with any sampled coordinates whose next power reduces to a lower power. `Grid.level` applies it to arbitrary quadratic level sets when differences within a class depend linearly on differences in the sample coordinates.

Now take $x_i=1+b_i t_i$ for **any** fixed $b$. The third point argument still works because the changed selector becomes zero there. For any linear map $R$ from selectors to witnesses, use labels $w_t-Rt$. The directions that need detection are just
$$
(d,\ b\odot d,\ Rd).
$$
Here $\odot$ denotes componentwise multiplication. `Exact.slice` gives the same binomial bound for each such choice. Only the chords between points with equal labels are used. In particular it would suffice to find an appropriate measurement separately at each accepted base point.

More generally, keep $a$ witness trits as variables, paying only for the remaining $k-a$ as labels. For a split into free and recorded coordinates let $U$ include the free coordinates in the witness space. Detect zero on the quadratic values of
$$
(d,\ b\odot d,\ Rd+Uu).
$$
Then `Exact.hybrid` gives $2^m\le3^{k-a} V(m,a,2r)$. It permits any residual labels and free coordinates satisfying the stated difference factorization.

At $a=k$, take $b=0,R=0$. Using weight six gives
$$
12^m36^k\le 7^m43^k6^{2r}.
$$
If $2k\le m$ and $8r\le m$, raise to power eight and use $12^8 36^4>7^8 43^4 6^2$. The full argument is integer arithmetic in `free_half`.

## Checks and boundaries

The table gives the smallest $r$ allowed by each counting inequality at $k=m/2$. The last column assumes the larger set of directions.

| Sites | Earlier pure-selector count | Binomial count | Including all witness changes |
|---:|---:|---:|---:|
| 64 | 2 | 2 | 9 |
| 128 | 2 | 3 | 17 |
| 256 | 4 | 5 | 34 |
| 512 | 6 | 9 | 66 |
| 1,024 | 11 | 18 | 130 |

Two controls explain the costs.

* In four dimensions take the six signs with exactly two positive entries. A single quadratic reading $\sum_i d_i^2$ is nonzero on every difference of distinct words. Each distance is two or four. Degree one has dimension at most five, so replacing $2r$ by $r$ in the general isolation argument would fail.
* The exact one-witness-per-site equations $x_i(t_i-x_i)=w_i^2$ have zero pure-selector part. At $x_i=1$ the affine choice $w_i=1-t_i$ works for every sign. Subtracting its linear part leaves a single label. The shifted quadratic readings are $-d_i^2$. A sum of two squares detects zero on a pair, so $\lceil m/2\rceil$ readings suffice. They are necessary in this single-label case since the binomial sum is below $2^m$ for $2r<m$. Three squares can already cancel. This example separates the effect of choosing labels from the cost of the detector.

The [independent calculation](checks.py) checks these examples, the integer comparisons and the small-grid coefficients. The [Lean audit](../../LocusAudit.lean) covers the general results. From `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py LocusAudit
```

From this directory run

```sh
python3 -B checks.py
python3 -B ../kernels/export.py measure > Measure.lean
```

The Mathlib-only export also passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
