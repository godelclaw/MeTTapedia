# Integer observations and rank tests

How much can an integer observation change when a single bit flips? Suppose all $2^k$ inputs must be distinguishable. Let $w_i$ be a nonnegative integer upper bound on the absolute change from flipping bit $i$. Even if the observation $f$ is nonlinear,

$$
3\sum_i w_i^2\ \ge\ 4^k-1.
$$

**Equality forces binary notation.** Up to a translation, a permutation of the bits and independent bit flips, $f$ reads the bits as a binary integer. Every budget is tight. Conversely the binary budgets attain equality. There is no assumption that the image starts at zero or has no gaps.

In the [OpenGoat question on simultaneous specialization](https://opengoat.com/c/pnp/t/28841819c849aea83775b04d2f054523c823286af1de730dfdf22d14d8872950), the observations are exponents. A single dense array of monomials can enforce all pairwise distinctions on the cube through ranks of submatrices. Even with entries of degree at most two, no polynomial in the three dimensions bounds sufficient substitution weights.

## Rigidity of the observation

Write $V=N\sum f^2-(\sum f)^2$ for the variance multiplied by $N^2$, with $N$ the number of inputs. This is the sum of squared distances over unordered pairs. Two estimates meet at equality.

* **Packing.** On $N$ distinct integer observations, $12V\ge N^2(N^2-1)$. Remove a minimum. Its distances to the other points are distinct positive integers, so their squared sum is at least $1^2+\cdots+(N-1)^2$. Equality requires every distance to be at most $N-1$, giving consecutive scores.
* **Variation.** On the cube, $4V\le N^2\sum_i w_i^2$. Split along bit $i$. The exact expression for $V$ is twice the sum of the two face variations plus the squared sum of the directed edge increments across that split. Apply induction and bound every such increment by $w_i$ in absolute value.

The split also gives a quantitative result. Write $M=N/2$, let $F_i$ be the sum of the $M$ increments in direction $i$ from bit zero to bit one, and put $E=3\sum_i w_i^2-(4^k-1)$. Then

$$
3\big((M w_i)^2-F_i^2\big)\ \le\ M^2 E.
$$

This holds separately for every direction. If $E=0$, all increments in each direction equal the same signed value. Summing along a path from the empty input makes the observation affine. Reflect the descending coordinates and subtract the minimum. The new score of a set is its sum of weights.

To recover the weights, suppose $j$ coordinates already have sum $2^j-1$. Adding any unused coordinate must permit $2^{j+1}$ distinct nonnegative scores. Its weight is at least $2^j$. The global interval contains $2^j$ if $j<k$, and a representation of that value must use some unused coordinate. That coordinate weighs exactly $2^j$. Start with the empty prefix.

The additive case uses the classical [Erdős–Moser second moment bound](https://arxiv.org/pdf/2006.12988#page=2). The cube upper bound is an elementary form of the [discrete Poincaré inequality](https://cs-people.bu.edu/mbun/courses/599_S22/notes/lec3.pdf#page=3). Here the proof tracks one signed sum per split, obtains the rigidity statement for arbitrary integer observations and applies it to explicit rank tests. For the **largest** weight stronger estimates are known. [Dubroff, Fox and Xu](https://arxiv.org/abs/2006.12988) use Harper's inequality. [Costa and Della Fiore](https://arxiv.org/abs/2609.27941) use hypercube bandwidth. Ordering any injective integer observation by value has bandwidth at most $\max_i w_i$ since rank distances cannot exceed integer distances. These comparisons concern a different objective from the sum of squared bounds.

## What the matrix can observe

Fix even $k\ge 2$. Use variables $x_0,\ldots,x_{k-1},z$. The source is the field of rational functions over $\mathbb Q$. For substitution use $x_i=t^{w_i}$ and $z=t^{w_z}$, with $t$ an indeterminate. There are $6k$ rows, $2k$ columns and $k+1$ variables.

* The first $k$ columns are common to both rows of each pair. A pair indexed by $(i,s)$ uses row $i$ of $D=J+(z-1)I$, where $J$ is the all-ones matrix.
* The remaining $k$ columns equal one except at $i,i+1$ cyclically. The low row there has values $(x_i,1),(1,1),(1,x_i)$ for signs $+,0,-$ respectively. The high row multiplies those two entries by $z$.

Select a sign at every point, and take both associated rows, low rows first. Subtract the low from the high. This clears the lower left block. In the lower right block only the diagonal and the cycle can contribute to the determinant, with opposite signs. The full determinant is

$$
(z-1)^{2k-1}(z+k-1)
\left(\prod_{s_i=+}x_i-\prod_{s_i=-}x_i\right).
$$

A nonzero sign vector therefore gives full rank. For $w_z>0$, all these tests still have full rank **if and only if** all point subset sums are distinct. A collision supplies the sign vector by taking the two set differences. Hence $4^k\le 3kB^2+1$ whenever every point weight is at most $B$. The cost of the common variable plays no part in this bound.

The formal counterexample quantifies over all natural $C,d$ and all starting sizes. It gives a larger even index where no weights bounded by $C(6k+2k+k+1)^d$ preserve all submatrix ranks. Every polynomial in the dimensions is bounded above by such an expression. In fact, preserving just all square maximal minors against rank loss already implies the growth bound. Exponential **values** here can still have linearly many bits. The conclusion concerns substitution exponents, with no inference about unrestricted computation time or P versus NP.

### Why the selected tests do not suffice

Set $w_i=2^i$ and $w_z=1$. The selected tests all pass at minimum point cost. A different maximal minor fails. Take the low negative row at every point and the low neutral row everywhere except at $p$, where the neutral row is high. After subtraction the diagonal product vanishes. The cyclic product is

$$
(z-x_p)\prod_{i\ne p}(1-x_i).
$$

It is generically nonzero and vanishes at $p=0$ after substitution. In general, preserving all maximal minors requires the common value to differ from every point value.

## Proof dependencies

| Lean modules in [WitnessRigidity](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) | Main content |
|---|---|
| CubeVariationSplit → Packing | variance, packing, `energy` |
| CubeVariationRigidity → Interval | `flow_loss`, `affine`, `packed_width` |
| CubeVariationReflect → Bits → Optimal | sign reflection, `rigidity`, `optimal_iff` |
| WeightMinorCycle → Block → Board | cycle determinant, block subtraction, dimensions, degree and selected minor |
| WeightMinorTests → Generic → Powers | faithful products, source field, `parameter_iff`, counting bound |
| WeightMinorEnergy ← Powers and CubeVariationOptimal | `quadratic`, `tests_optimal`, `attained` |
| WeightMinorMixed → Polynomial | `common_ne`, `tests_do_not_suffice`, `superpolynomial`, `counterexample` |

The first three lines are independent of linear algebra. Run from `lean/mettapedia` with the project dependencies.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.WeightMinorPolynomial
lake env python3 -B ../../tools/witness-rigidity/replay.py CubeVariationAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py WeightMinorAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/weights/check.py
```

[Independent controls](check.py) enumerate all injections on $k=1,2,3$ bits into $2^k+1$ consecutive slots. The equality counts are $4,16,96$, allowing two shifts each. All directed loss inequalities are checked individually. Direct symbolic expansions at $k=2$ give the following census for point weights $(1,2)$. The last column gives the number lost at each of the seven tested common weights.

| Order | Minors | Generically nonzero | Lost at 0 | Lost at 1 | Lost at 2 | Lost at 3 through 9 |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 48 | 48 | 0 | 0 | 0 | 0 |
| 2 | 396 | 324 | 124 | 24 | 16 | 0 |
| 3 | 880 | 720 | 528 | 44 | 38 | 0 |
| 4 | 495 | 452 | 452 | 20 | 20 | 0 |

The script also checks every weight triple in $\{0,1,2,3,4\}^3$ against the selected tests and evaluates 14,760 dense determinants modulo 1,000,003 at $k=2,4,6,8$. The table and finite evaluations are computational controls. The general theorems use symbolic proofs.
