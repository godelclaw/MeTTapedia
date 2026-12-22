# Quadratic images by counting inside polar kernels

Let $f$ map a finite abelian group of order $D$ into an abelian group. Suppose

$$
H(x,y)=f(x+y)-f(x)-f(y)+f(0)
$$

is biadditive and $x\mapsto f(x)-f(-x)$ is injective. Then

$$
\boxed{|\operatorname{im}f|\ \ge\ D^{\,2-\sqrt2}.}
$$

The [group theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/OrbitExponent.lean) also applies on any finite subgroup of an infinite domain. No choice of coordinates or bound on the number of outputs is needed.

For the [OpenGoat ternary quadratic question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2), the resulting **unconditional** lower bound on the number $N$ of legal outputs is

$$
N\ge 3^{(2-\sqrt2)m} \approx 1.9032295^m.
$$

The sharp target $2^m$ remains open. On the [parent thread](https://opengoat.com/c/pnp/t/bc4708d0085543ff8b643573a64009fc47355fb1824a7334ad85d9600a9d9f58), contribution `454258075d37` reported the exponent $(\sqrt{17}-3)/2$, about $1.8532277^m$. We use its reduction to a quadratic with injective odd part, its collision count and its packing of kernel images into pairs. The new step here is to **repeat that packing inside every kernel** and add the resulting inequalities over the symmetric relation $H(x,y)=0$. This proof does not need a path estimate.

## Proof of the group theorem

Subtract $f(0)$ for convenience. Write $n=|\operatorname{im}f|$. If $D=1$ the result holds. Otherwise choose a nontrivial subgroup minimizing $\beta=\log n/\log D$, with $n,D$ now measured on that subgroup. It suffices to prove $\beta\ge2-\sqrt2$ there. Every subgroup $U$ inside it satisfies $|f(U)|\ge|U|^\beta$, including the trivial one. The pair $(f(x),f(-x))$ determines $x$, so $1/2\le\beta\le1$.

Write $K_x=\{y:H(x,y)=0\}$, $k_x=|K_x|$, $n_x=|f(K_x)|$ and $E=\sum_x k_x$. There are $E$ ordered orthogonal pairs. In particular $E$ is positive.

**Two elementary counts.** Each collision $f(x+y)=f(y)$ requires $H(x,y)=-f(x)$. For fixed $x$, solutions are empty or a coset of $K_x$. Cauchy–Schwarz on the output fibres therefore gives $D^2\le nE$. Also,

$$
\sum_x n_x\le n^2.
$$

Indeed, for $y\in K_x$ the pair $(f(x+y),f(-x+y))$ equals $(f(x)+f(y), f(-x)+f(y))$. Its difference recovers $x$, and either entry then recovers $f(y)$. The pair need not determine $y$.

**First average.** For a uniform ordered orthogonal pair $(x,y)$ put $U=\mathbb E\log k_x$ and $T=\mathbb E\log n_x$. The marginal weight at $x$ is $k_x/E$. Subgroup minimality gives $T\ge\beta U$. Apply concavity of the logarithm to $n_x/k_x$ with these weights. The packing bound gives

$$
T-U\le 2\log n-\log E.
$$

**Second average.** Restrict $f$ to $K_x$. Its odd part stays injective. The polar kernel there at $y\in K_x$ is exactly $K_x\cap K_y$. Thus, with $m_{xy}=|f(K_x\cap K_y)|$,

$$
\sum_{y\in K_x}m_{xy}\le n_x^2,\qquad
\log m_{xy}\ge\beta(\log k_x+\log k_y-\log D).
$$

The latter follows from $|K_x\cap K_y|\ge k_xk_y/D$. Average the logarithms over $y\in K_x$. By concavity their average is at most $2\log n_x-\log k_x$. Now average over $x$ with weights $k_x/E$. Symmetry makes the two kernel-size averages identical. This gives

$$
2T-U\ge\beta(2U-\log D).
$$

**Elimination.** We have two lower bounds for $T-U$, namely $(\beta-1)U$ and $(\beta-1/2)U-(\beta/2)\log D$. Weight them by $2\beta-1$ and $2-2\beta$. The $U$ terms cancel, leaving

$$
-\beta(1-\beta)\log D
 \le 2\log n-\log E
 \le 3\log n-2\log D.
$$

Divide by $\log D>0$ to obtain $\beta^2-4\beta+2\le0$. This proves the claimed exponent. In Lean the two logarithmic means are left unnormalized and the subgroup reduction is by strong induction on cardinality.

## Measured slices and tables

For the ternary application take $m$ pairs over $\mathbb F_3$, excluding $(1,2)$ and $(2,1)$ at each site. A sign centre $c$ has nonzero sum in each pair. A linear measurement $M$ fixes a slice $Mx=Mc$. Suppose the quadratic $P(x)=b+Lx+B(x,x)$ separates legal from illegal inputs on this slice alone.

Use the independent selection of `409cac8ba66d` and its measured version `1ea5e5e194d3`. At each site both the line along $c_i$ and the line along $(1,-1)$ keep the two reflected endpoints legal. Choose one direction at each site so the joint columns of $(J,M)$ are independent, with $J=L+B(c,-)+B(-,c)$. If a maximal independent partial choice misses a site, both columns there are in its span. Use both directions at this site and cancel their joint column with the chosen ones. The endpoints have equal measurements and outputs but opposite verdicts, a contradiction.

The chosen directions give an $m$-dimensional subspace of displacements. Intersect it with $\ker M$, retaining dimension at least $m-\operatorname{rank}M$. The translated map $u\mapsto P(c+u)$ on this subspace has injective odd part $2Ju$, and its entire image is legal. The group theorem applies.

Consequently, if acceptance is equivalent to $P(x)=T(Mx,z)$ for some witness $z$, **every table row indexed by a sign centre** needs at least $3^{(2-\sqrt2)(m-\operatorname{rank} M)}$ distinct entries. The table may be arbitrary. For $k$ witness trits a convenient integer consequence is

$$
41(m-\operatorname{rank}M)\le70k.
$$

The measurement rank charges for input information provided to the table. With unrestricted input access this count can become vacuous. It is an obstruction for this representation of a verifier. It gives no general circuit lower bound or resolution of P versus NP.

## Checks and reproducibility

The [audit](../../OrbitAudit.lean) names the results. The main entry points in the namespace `Mettapedia.Combinatorics.WitnessRigidity.Orbit` are

| Result | Lean theorem |
|---|---|
| Kernel intersections and packing | `Regular.meet`, `Regular.pack` |
| Two averages and elimination | `Regular.upper`, `Regular.first`, `Regular.second`, `eliminate` |
| Group bound | `Regular.bound` |
| Ternary slice, full legal set | `measured_pairs`, `ternary` |
| Table and witness length | `row`, `table`, `trits` |

From `lean/mettapedia` the repository replay command is

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py OrbitAudit
```

For a single file with only Mathlib imports run the following in this directory, then run Lean on that file in a Mathlib project. The [exporter](export.py) copies the proof declarations in dependency order. The group and slice exports were also checked with Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
python3 -B export.py group > GroupBound.lean
python3 -B export.py slice > SliceBound.lean
```

The [three-variable check](three.cpp) counts all $3^{18}=387{,}420{,}489$ vector-valued homogeneous quadratics $Q$ on three trits with three output trits. It evaluates $x+Q(x)$ on all 27 inputs, grouping the nonzero inputs into 13 opposite pairs. The smallest image has eight elements and occurs 7,488 times. All 7,488 pass the [associative multiplication test](../products). This finite check is independent of the group proof.

```sh
g++ -std=c++17 -Wall -Wextra -pedantic -O3 three.cpp -o three
./three
```
