# Serial observations with a possible collapse

Can a reading sometimes be completely silent while the whole transcript still needs exponentially many values? Yes. It suffices to control the input slice where the reading is informative.

Choose linear forms $\ell_1,\ldots,\ell_n$ on a finite ternary vector space $V$. Put $K_0=V$ and $K_i=\bigcap_{j\le i}\ker\ell_j$. After step $i$ the input coordinates observed so far are the coset modulo $K_i$. At that step emit **any** function $u_i$ constant on these cosets. Consider a direction $d\in K_{i-1}\setminus K_i$ becoming visible. Require either

* $u_i(x+td)$ takes at least two distinct values as $t$ runs over the field, for every $x$, or
* there is a linear form $b$, possibly depending on $i,d$, such that the same line gives three values whenever $b(x)=0$.

Off the specified slice the second rule permits even a constant reading. The form $b$ can be zero. The output alphabet is arbitrary.

**For every input subspace $S$ and every prefix $i$ the number of transcripts on $S$ is at least**

$$
2^{\dim S-\dim(S\cap K_i)}.
$$

The dimension in the exponent discounts linear dependencies among the readings. If $K_n=0$ the full transcript needs at least $2^{\dim V}$ values. Any final message determining it needs at least as many.

## Why a loss at some inputs can be paid for

The proof needs the invariant for all subspaces at once. Let the old visible dimension on $S$ be $r$. A new coordinate increases it by at most one. If it increases, choose $d\in S\cap K_{i-1}$ with $\ell_i(d)\ne0$. All points along the line through any $x\in S$ have the same old transcript. In the first case every old transcript therefore has at least two refinements.

In the second case let $T=S\cap\ker b$. Count one refinement for every old transcript on $S$. Count two more for each old transcript on $T$, using a representative there. The visible dimension drops by at most one on passing to $T$. When $r\ge1$ this gives

$$
2^r+2\cdot2^{r-1}=2^{r+1}.
$$

For $r=0$ even a single old transcript on $T$ suffices. The two counts may choose different representatives of the same transcript. This is the general [refinement lemma](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FlagRefine.lean). It gives a quantitative version of the distinction between preserving a previous observation and preserving its particular encoding.

## Application to triangular quadratics

Take a ternary map $f(x)=x+B(x,x)$, with any bilinear $B$. Suppose each $K_i$ is a two-sided ideal, meaning $B(x,d)$ and $B(d,x)$ belong to $K_i$ whenever $d\in K_i$. Then $u_i(x)=\ell_i(f(x))$ depends only on the prefix. In a newly visible direction it has the form

$$
u_i(x+td)=u_i(x)+t\big(\ell_i(d)+b(x)\big)+t^2 c
$$

for a linear $b$ and constant $c$. If $c\ne0$ this gives at least two values. Otherwise on $\ker b$ the slope is $\ell_i(d)\ne0$. Both cases are covered. In particular every normalized triangular quadratic takes at least $2^{\dim V}$ values. Associativity is unnecessary.

In ordinary coordinates, the $i$th component may start with $x_i$ and have any quadratic terms involving $x_1,\ldots,x_i$. The proof even permits an arbitrary offset depending on earlier coordinates. For the [OpenGoat problem](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2), use the [normalized product on a legal flat](../products). It suffices for one projection to admit this flag of ideals. This is a separate criterion from the commuting test.

## A single invariant line in arbitrary dimension

Suppose $B$ is symmetric and every normalized quadratic on a proper subspace of $V$ already satisfies the conjectured sharp bound in its dimension. A smallest counterexample would meet this assumption. For any nonzero subspace $K$, let $\pi$ denote the quotient map modulo $K$.

The observer $\pi f$ already satisfies the visible dimension bound on every $S$. Indeed choose $U\subset S$ complementary to $S\cap K$ in $S$. As $K\ne0$, $U$ is proper. A linear left inverse to $\pi$ on $U$ transforms $\pi f|_U$ back into a normalized quadratic on $U$. Its image has at least $2^{\dim U}$ elements by the smaller cases.

Now suppose $K$ is a line with $B(V,K)\subseteq K$. Then $\pi f$ is constant along $K$. Read one linear coordinate of $f$ that is nonzero on the direction of $K$. Its variation satisfies the two-case test above, so one step of the theorem gives the full bound. **A smallest counterexample has no invariant line.** In particular every nonzero [active direction](../four) has multiplier rank at least two. This deduction needs no triangularity assumption on the quotient or on the other multipliers.

## Controls and scope

The two-coordinate map $(x+x^2,y+xy)$ is triangular but its normalized product is nonassociative. In the standard basis $e^2=e$ and $ev=-v$, so $(ee)v\ne e(ev)$. The [finite check](checks.py) appends $z+(x+y)z+x^2y^2$. It checks all four prefix lengths on all 28 subspaces of the three-dimensional input. There are 14 full outputs.

The position of the slice matters. Use $(x+x^2,(1-x)y)$ for the first two readings, giving four transcripts. Emit $z$ if $x=1$ and zero otherwise. The translated plane $x=1$ sees three values along every last-coordinate line, but those inputs all have the same old transcript. The full image has only six values. This would violate the eight-value bound if arbitrary affine slices were allowed.

The ordering in this theorem is imposed on the input coordinates exposed to each reading. In the related OpenGoat contribution `332004044b3a`, ordering concerns ternary queries and selectors in a witness test. The present argument uses refinement counts on every subspace, without witness variables. It does not show that arbitrary separating quadratic maps admit the required order.

## Lean replay

The [audit](../../FlagAudit.lean) lists the declarations in `Mettapedia.Combinatorics.WitnessRigidity.Flag`. The main entries are `Refines.bonus`, `Wide.double`, `Ordered.wide`, `Ordered.bound`, `Triangular.sharp`, `Smaller.project`, `Smaller.line`, `Smaller.rank` and `flat`. From `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py FlagAudit
```

From this directory use

```sh
python3 -B checks.py
python3 -B ../kernels/export.py flags > Flags.lean
```

The standalone proof also passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
