# Exact direct products and rigidity for shared predictions

How much advice is needed to answer $m$ questions if the entire public input is still available? Take $m$ independent blocks of $L$ bits and ask for the parity of each block. One label may change **every coefficient of every prediction**. With the label fixed, each output is affine over $\mathbb F_3$ in all $mL$ public bits.

For $L\ge8$, exactly $m$ advice bits are necessary and sufficient. At equality the label stays uniform after revealing all but two bits of **every** block. For example, with 32 blocks of length 255 the reader can see 8,096 raw bits, 253 per block, without learning anything about an optimal label, under the uniform input law. Yet given that label, one literal or a constant per output suffices.

There are three results here. The first is a product theorem over any field. The second classifies equality in the ternary parity problem. The third gives a quantitative loss in terms of the rank of a matrix correction. All three are proved in [Lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). The finite checks below test the boundaries independently.

## 1. An interpolation law

Let $X_i$ be independent uniform nonempty finite domains. Let $V_i$ be **any** linear space of scalar functions on $X_i$ over a common field $K$. Write $p_i$ for the best agreement probability of the target $f_i$ with a member of $V_i$ plus a constant. The following holds when $p_i\ge1/2$ for every $i$, in particular whenever each target takes at most two values.

$$
\max_{c,g}\Pr\left[\forall i,\ f_i(x_i)=c_i+\sum_j g_{ij}(x_j)\right]=\prod_i p_i,
\qquad g_{ij}\in V_j.
$$

There is no dimension bound on $V_j$. Its members may be nonlinear, and every answer can use every block. The independent single-block optima attain the bound. The upper bound with $\max(1/2,p_i)$ in each factor always holds. See `Interpolation.product_bound` and `Interpolation.attained`.

**Proof.** Eliminate block $b$. With its input fixed at $u$ the pivot equation says

$$
h(x_{\ne b})=t(u),\qquad
t(u)=f_b(u)-g_{bb}(u),\qquad h=c_b+\sum_{j\ne b}g_{bj}(x_j).
$$

Write $s(u)$ for the conditional probability of simultaneous success and $C$ for the product bound on the remaining questions. Dropping the pivot equation gives $s(u)\le C$.

If $t(u)\ne t(v)$ the two success events on the other blocks are disjoint. In each remaining equation interpolate the two values $g_{ib}(u),g_{ib}(v)$ by an affine function of $t(u),t(v)$. Substitute $h$ into that affine function. This still gives a permitted reader, because each $V_j$ is linear. **One** system for the shorter problem covers both events. Thus

$$
s(u)+s(v)\le C\qquad(t(u)\ne t(v)).
$$

Choose a maximizer $u$ of $s$ and write $M=s(u)$. If $M\le C/2$, the result follows. Otherwise the class $t^{-1}(t(u))$ has mass at most $p_b$, and outside it the score is at most $C-M$. Hence the mean is at most $p_bM+(1-p_b)(C-M)\le p_b C$. This proves the induction. Arbitrary finite rational product laws follow by duplicating atoms and pulling back the spaces.

**Two sharp cautions**

* Over $\mathbb F_{11}$ take inputs $0,\ldots,4$ in each block. Ask for $x^2$ from affine observations of $x$ and for $y$ from affine observations of $y^2$. Both single optima are $2/5$ by the quadratic root bound, attained by interpolation. The swapped answers $y^2,x$ succeed on the diagonal, giving $5/25>4/25$.
* Separate affinity in each block is insufficient. Over $\mathbb F_3$ two-bit XOR is $x+y+xy$ on ordinary bits. An affine function gets at most three of four values right by the mixed difference. For two inputs $(x,y),(u,v)$ use $x+y+yv$ and $u+v+xu$. Both answers are correct when $x=v$ or $y=u=0$, giving $10/16>9/16$. One cross-block product per reader already changes the conclusion.

## 2. Equality forces simple readers

Represent a raw bit by its sign $(-1)^x$. The recoding is invertible affine over $\mathbb F_3$. The target of each block is the product of its signs.

**One block.** If the reader ignores a bit, flipping it pairs the inputs. Exactly one input of a pair succeeds when the prediction is a sign, and neither succeeds when it is zero. Otherwise all coefficients are signs. Flip individual raw signs to normalize them, absorbing their product into the orientation $t$ of the target. For constant $c$ the success count satisfies

$$
N(0,c,t)=[c=t],\qquad N(n+1,c,t)=N(n,c+1,t)+N(n,c-1,-t).
$$

The six counts at eight bits are $85,126,45,85,45,126$. Thus the fully supported case is strictly below half, and stays below by averaging. At seven bits $N(7,0,-1)=70>64$. See `ParityCounts` and `ParityScalar`.

**Why all outputs are simple even on inputs where the label is wrong.** In the interpolation proof, at equality with $p_b=1/2$, every pair joining a maximizer $u$ to a different residual class saturates the pair bound. Consequently each shorter interpolated system is optimal. Every input on which it is right must have $h\in\{t(u),t(v)\}$.

We need to extend this last fact to **all** inputs. The following closure result works for nonlinear predictions as well. If each prediction is sign-valued of degree at most $r$ in all raw signs, and $2d+r<L$, its simultaneous agreement set determines every degree-$d$ polynomial. Any subset of the questions may be required.

To see this, write $P_i$ for the parity, $q_i$ for the prediction. Multiply a test of degree at most $2d$ by $\prod_i(1+q_iP_i)$ and sum over the cube in $\mathbb F_3$. Every nonempty product indexed by $T$ vanishes in this sum. Its multiplying polynomial has degree at most $2d+r|T|<L|T|$, so each monomial misses a bit of the parity product. Flipping that bit cancels the two contributions. Therefore the sum of the test is unchanged. For a degree-$d$ polynomial vanishing on agreement, take its products with all degree-$d$ polynomials as tests. The resulting zero pairings force it to be zero since distinct sign characters are orthogonal with nonzero squared norms over $\mathbb F_3$. See `ParityDetect`, `ParityCancel` and `ParityClosure`.

Inductively the shorter readers are signs everywhere. Apply closure with $r=1,d=2$ to $(h-t(u))(h-t(v))$. If $h$ is nonconstant then all residuals must lie in the same pair, since every pair through the maximizer contains the range of $h$. Both classes have mass half. If $h$ is constant, only its own class can contribute, and it too must have mass half. Thus every realized offset yields a single-block optimum. This is the general transfer `Interpolation.optimal_range`.

An affine ternary function which is always a sign is constant or a signed literal. Indeed flipping an active bit always changes its value and so negates the prediction. The difference recovers the prediction from that bit alone. Conversely if all rows are signed literals or constants, at most $m$ raw positions occur in the readers. There is a spare position in a requested block. Flip it, remove that output at an exact factor of two and repeat. See `literal_iff`.

**Advice and partial disclosure.** With $H$ labels the probability of simultaneous success is at most $|H|/2^m$, even with arbitrary preprocessing and selection. Multiplicities or nonnegative prices of compatible extensions can also be summed. At exactly $2^m$ labels and perfect coverage all agreement sets achieve their maximum and are disjoint, hence the label is unique and uniform. For any event invariant under flips of two designated bits in each block, the same spare-position argument works inside the event. Consequently conditioning on any such positive-probability event preserves the uniform law of the label. This includes a transcript of an adaptive raw-bit reader leaving two bits unread per block at every leaf. With only one bit left the assertion fails. Store the parity of all other bits in the label and use the last bit to answer. See `ParityAdvice`, `ParityOptimal` and `ParityIndependence`.

## 3. A quantitative penalty for rank

For one fixed label, write the vector of predictions as $z+\sum_{b,j} A_{bj}x_{bj}$ on raw signs. Choose one coefficient column per block, simultaneously order the blocks and the output coordinates, and ask how far the resulting square matrix is from being strictly upper triangular. Minimize the **rank** of the required additive correction over these choices. Call the minimum $k$. A nonzero diagonal entry alone need not force a large $k$.

For $L\ge11$ the probability of simultaneous agreement satisfies

$$
\Pr[\text{all correct}]\le 2^{-m}\rho_L^k,\qquad
\rho_L=\frac{2(1+2\cdot 0.867^{L-1})}{3}<1.
$$

In particular, perfect coverage requires $\sum_{h\in H}\rho_L^{k_h}\ge2^m$. When every block has only nonzero coefficients along its own output direction, $k=m$ and the label bound approaches $3^m$ as $L$ grows. An unconstrained system can choose $k=0$. The bound for $k>0$ is an upper estimate, with no assertion of exactness.

**How the proof works**

1. Start with a subspace $D$ of the output space. Whenever it contains some $A_{bj}$, add the direction $e_b$ and close under span. The smallest dimension of a starting space that reaches the whole space is exactly $k$. A generating order expresses one column of each block as a vector in $D$ plus a combination of earlier directions. Those vectors in $D$ are the correction. Conversely a correction of rank $k$ supplies a starting space of dimension $k$. See `ParitySeed` and `ParityTriangular`.
2. Append the target sign to each block. This gives independent uniform sign blocks of length $L+1$ with fixed product one. The error is now a linear image. Its distinguished columns span the ambient space, a property preserved by quotient maps. If a distinguished column is nonzero and an ordinary column in its block is zero, flip both. The quotient by the distinguished line is unchanged and at most one member of a pair can hit the target. This costs a factor $1/2$. Lifting a generating space from this quotient costs no new dimension because the implication already forces that line.
3. Otherwise put $t=L-1$. For a subspace $U$ let $l_b(U)$ count the columns of block $b$ in $U$. Maximize $\sum_b(l_b(U)-2)_+-t\dim U$. A positive-dimensional maximizer exists in positive ambient dimension by comparing the full space to zero using the spanning columns. Retain the columns in $U$. For any $W\subseteq U$, at least $t\operatorname{codim}_U W$ retained columns outside $W$ can be selected while charging at most $(l_b(U)-2)_+$ per block. This follows by comparing the two objective values. Resampling retained signs at fixed block products preserves the quotient sum. See `ParitySelection` and `ParityResample`.
4. For a character indexed by a functional $f$ on $U$, let $N(f)$ be the sum over blocks of the smaller of the charge allowance and the number of columns detected by $f$. Write $\lambda=0.867$. The character average has magnitude at most $\lambda^{N(f)}$. For a block of length $l$ with some coefficient missed, the average has magnitude $2^{-a}$ where $a$ coefficients are detected. If every coefficient is detected, the constant and parity terms have magnitudes $(1/2)^l$ and $(\sqrt3/2)^l$. For $l\ge3$ their sum is at most $\lambda^{l-2}$. Shorter blocks need only the trivial bound one. See `ParityMasks` and `ParityWave`.
5. Price a column by the sum of $\lambda^{N(f)}$ over the functionals detecting it. The capacity inequality yields a basis whose price times $t$ is at most the price of an allowed selection. To prove this, contract a cheapest nonzero column, reduce all live prices by its price and extend the returned selection within the block allowances. If $a(f)$ counts detections on that basis, then $\sum_f \lambda^{N(f)}t\,a(f)\le\sum_f \lambda^{N(f)}N(f)$. The tangent inequality for the decreasing exponential gives

$$
\sum_f\lambda^{N(f)}
\le\sum_f\lambda^{t a(f)}
=(1+2\lambda^t)^{\dim U}.
$$

Fourier inversion yields the price $(\rho_L/2)^{\dim U}$ for these dimensions. Lifting a generating space costs at most $\dim U$ more dimensions. Iterating the two kinds of quotient therefore pays this smaller price in at least $k$ dimensions. See `ParityBasis`, `ParityMoment`, `ParityFourier`, `ParityCapacity`, `ParityZero`, `ParityConcentration`, `ParityReader` and `ParityPenalty`.

The formal result also covers an arbitrary spanning linear combination of the requested parities, with the dimension of the output space in place of $m$ and the corresponding generating-space condition.

## Evidence and scope

The interpolation proof uses elementary averaging and affine interpolation. The agreement-set argument uses standard character orthogonality and the [finite-degree closure](https://arxiv.org/abs/2111.05445) viewpoint. The quantitative proof draws on finite Fourier analysis and the kind of codimension condition used in [matroid base packing](https://kostochk.web.illinois.edu/math583/matroids3.pdf). The rank of a correction is a different cost from counting changed entries. The direct product, equality transfer and generating-space estimate are the arguments developed here. No historical priority claim is implied.

Earlier work on [optimal ternary correlation with parity](https://mathcs.clarku.edu/~fgreen/papers/unique.pdf) optimizes a complex correlation. The [CSLib direct product theorem](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Boolean/Smolensky/DirectProduct.html) permits arbitrary bounded-degree cross terms. The [graded bounds](../README.md) also permit such terms. Interpolation gives the exact answer for additive combinations from independent blocks. Its failure on the two-bit example makes the distinction material.

For computation, fix all shared advice and check that each remaining scalar output belongs to the stipulated sum of local spaces. This directly permits free sharing, arbitrary linear combinations, label-dependent coefficients, and unlimited examination of the public input through those spaces. Public preprocessing can expose the requested parities, or a single shared product can couple the blocks. An unrestricted circuit does not have the necessary decomposition. Even the parity tasks here have easy linear-size circuits. No P versus NP separation follows.

For implementation, an affine optimization using one label per answer bit can replace every optimal output row by just a literal and a sign or a constant. This conclusion requires exact coverage, uniform blocks of at least eight bits and a minimal complete label set. A label cache observing only a partial input can still face every possible label.

**Finite checks** in this directory use exact counts.

```sh
python3 -B controls.py
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic pairs.cpp -o pairs
./pairs
```

* The two-block check normalizes each raw coefficient vector up to sign and permutes raw bits within each block. The product of sign flips only changes the target orientation. Both orientations are tried unless a zero coefficient makes them equivalent. This enumerates all systems up to these symmetries with possible duplicate representatives. For length eight it tests 435,600 pairs of block descriptions with nine offsets each. The optimum is 16,384 of 65,536, the best with at least one nonsimple output is 16,128 and the best with no zero raw column in either block is 15,876.
* For all 19,683 ternary $3\times3$ matrices, independent searches over subspaces and triangular corrections give the same minimum rank. Repeating each column over a block of length 31 gives the following maxima, computed by exact convolution and rounded for display.

| Rank | Matrices | Largest agreement | Upper bound |
|---:|---:|---:|---:|
| 0 | 109 | 0.125000 | 0.125000 |
| 1 | 14,506 | 0.085004 | 0.085637 |
| 2 | 5,060 | 0.057805 | 0.058670 |
| 3 | 8 | 0.039309 | 0.040194 |

Run `lake env python3 -B ../../tools/witness-rigidity/replay.py ExtremalAudit ParityAudit` from `lean/mettapedia` for isolated compilation, axiom checks and kernel replay.
