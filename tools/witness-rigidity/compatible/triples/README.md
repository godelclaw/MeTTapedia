# Which three points were merged?

Consider these two quadratic observations on the ternary plane.

$$
f(x,y)=(x,xy,0),\qquad
g(x,y)=(x(x-1),xy,y(y-1)).
$$

Each has seven outputs on nine inputs. Each merges three inputs and distinguishes all others. They have identical fibre sizes and the same output probabilities under uniform input. Their zero fibres differ.

| Observation | Zero fibre | Exact normalized cost |
|---|---|---:|
| $f$ | $(0,0),(0,1),(0,-1)$ | $27/4$ |
| $g$ | $(0,0),(0,1),(1,0)$ | $7$ |

The cost measures the number of names required under [polynomial tests](../tensor), allowing reuse within a public output. It is normalized by the demand of the test. The tests may mix all the variables of a product. For 39 independent copies the ratio is $(28/27)^{39}>4$. The two observations still have the same fibre histogram after repetition. The ratio concerns the mathematical cost of these tests. It gives no runtime estimate.

**Classification.** Every map from the ternary plane with exactly seven values, with an arbitrary output type, has cost $27/4$ if a fibre contains an affine line and $7$ otherwise. Both the upper and lower bounds are attained. This is proved in Lean by `Trio.classify`. The two examples and the fourfold separation are also in Lean, in `TrioControl`.

## Meaning of the cost

For a nonzero formal polynomial $p$ let $L_p(x)=3^{-\nu_x(p)}$ and $C_p=(2/3)^{\deg p}$, where $\nu_x$ is the order of vanishing. A trial combines finitely many such pairs with positive rational weights, giving $(L,C)$ by weighted addition. Its normalized cost for a map $f$ is
$$
\frac{1}{C}\sum_{y\in\operatorname{im} f}\max_{f(x)=y} L(x).
$$
Clear denominators to get integer demands. Inputs in the same fibre may use the same names, so each fibre pays its maximum. The quantity in the table is the minimum over trials.

The predicate `Exact f a` gives a trial of cost at most $a$ and nonnegative rational weights $\mu(x)$, of total at most one per fibre, with
$$
\sum_x \mu(x) L_p(x)\ge a C_p
$$
for **every** $p$. Summing this inequality over a trial gives the reverse bound. The [tensor theorem](../tensor) proves that exact prices multiply. Here the witnesses can be written down directly.

## Why only degree two matters

There are exactly two excess inputs over the output count. Either two pairs are merged, or one triple is merged. In the first case [consecutive fibre sizes](../secant) immediately gives seven. The constant test gives the upper bound.

In either case take the reciprocal shares $\mu(x)=1/|f^{-1}(f(x))|$. These sum to seven and lie between $1/3$ and one. For a test of degree $s=3j+r$, $0\le r<3$, write $b_x=\nu_x(p)$. The multiplicity inequality gives $\sum b_x\le3s$. For every nonnegative integer $b$ the supporting line gives
$$
\mu 3^{-b}\ge 3^{-j}\big(\mu-\tfrac23(b-j)\big).
$$
Indeed the losses at the two steps adjacent to $j$, measured in units of $3^{-j}$, are $2\mu$ and $2\mu/3$. They bracket $2/3$. On summing, then dividing by $C_p$, this gives

| $r$ | Lower bound |
|---:|---:|
| 0 | $7(9/8)^j$ |
| 1 | $(15/2)(9/8)^j$ |
| 2 | $(27/4)(9/8)^j$ |

The sole entry below seven is at $s=2$.

## Geometry at degree two

If the triple is a line, write it as $\ell(x)=0$ for an affine linear form. Use $p=1-\ell^2$. The triple costs one, the other six fibres cost $1/3$ each. The normalized price is $3/(4/9)=27/4$.

Suppose the triple is a triangle. A nonzero quadratic cannot vanish on all six singleton inputs. Otherwise the multiplicity bound forces it to be nonzero at all three vertices $u,v,w$. Finite-field summation applied to $p,x_0p,x_1p$ gives
$$
p(u)+p(v)+p(w)=0,\qquad p(u)u+p(v)v+p(w)w=0.
$$
Every monomial of degree less than four misses at least one of the two squared variables, so its sum over the plane is zero. Three nonzero trits summing to zero must be equal. Thus $u+v+w=0$, which for three distinct points means collinearity.

Choose a singleton $a$ with $p(a)\ne0$. At every input the supporting line with slope $-2/9$ gives
$$
\mu(x)3^{-b_x}\ge \mu(x)/3 + 2/9 - 2b_x/9.
$$
At $a$ the actual contribution is one, improving this inequality by $4/9$. With $\sum b_x\le6$ the total is at least $7/3+2+4/9-12/9=31/9$, exceeding $7 C_p=28/9$. This proves the classification.

## What a summary must retain

The pair illustrates a distinction motivated by [Bennett and Goertzel](..). Counting compatible continuations can discard information about which continuations are possible. Even retaining the entire histogram of a partition loses information used by a later polynomial test. For this class a single additional Boolean observation suffices. Record whether a fibre contains three distinct inputs whose sum is zero. That bit determines the exact price and remains useful when composing independent observations.

This result concerns a restricted model of continuation costs. It supplies neither a complexity separation nor a proof of the unrestricted [OpenGoat image bound](../kernels).

## Checks

From `lean/mettapedia` run the [isolated audit](../../TrioAudit.lean) with

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py TrioAudit
```

From this directory run

```sh
python3 -B checks.py
python3 -B ../kernels/export.py triples > Triples.lean
```

The [independent calculation](checks.py) checks all 728 nonzero polynomials of degree at most two against all 462 unlabelled partitions into seven parts. The reciprocal shares and the best single test give the same number in each case. There are 12 lines, 72 triangles and 378 partitions with two pairs. The all-degree guarantee and the treatment of mixtures use the proof above. The Mathlib-only export passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
