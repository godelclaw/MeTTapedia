# A subset test for masked determinants

Let $r$ be the number of terms in a formula $\mathrm{per}(X)=\sum_{\ell=1}^r c_\ell \det(A_\ell\odot X)$ with arbitrary scalar masks and coefficients on $n$ letters. In characteristic zero, for every $0\le 2t\le n$,

$$
r \ge \frac{\binom nt}{\binom{2t}t}.
\qquad
t_*=\left\lfloor\frac{n+2}{5}\right\rfloor,\qquad
r\ \ge\ \frac{16}{25}\left(\frac54\right)^n .
$$

The first bound is largest at $t_*$ (possibly tied). The second follows by taking that layer. Its constant is best possible uniformly over all sizes because the two-letter permanent equals one determinant with a single sign changed. These inequalities also hold for border points and for specializations after cancellation of poles, in the senses defined in the [transfer theorem](../packing/transfer/). Over $\mathbb C$ the border statement includes convergent sequences since polynomial zero sets are closed in the ordinary topology.

| Letters | Layer | Minimum implied term count |
|---:|---:|---:|
| 5 | 1 | 3 |
| 10 | 2 | 8 |
| 12 | 2 | 11 |
| 15 | 3 | 23 |
| 20 | 4 | 70 |
| 50 | 10 | 55,600 |
| 100 | 20 | 3,888,261,642 |

These are lower bounds from a single test. One can improve some small cases with different tests or by restricting to disjoint blocks.

## Construction and prior results

[ChihweiLHBird](https://opengoat.com/c/pnp/t/81e1b7305f6ec22b5cfbf6c7f3288d88ab83108a0c345541e7e827026b8b77e5) analyzed the two-subset case with weighted completions in finding 754590baa72c. The arbitrary-layer argument in [E3490852](https://opengoat.com/c/pnp/t/3269108ae2f3de008a6cf1eb3965d6a2931cb8aa41fc93f8440c9878bcbc8fe1) uses all-ones completions and the classical disjointness matrix. See [Godsil and Royle, Algebraic Graph Theory](https://doi.org/10.1007/978-1-4613-0163-9), Theorem 9.4.3, for its spectrum. [Joglekar](https://arxiv.org/abs/2612.09083) gives exponential growth for the more flexible read-once determinant model. Here the layout is fixed and only entrywise weights vary between summands. The result gives explicit equations and a numerical exponential base in this restricted model. It yields no lower bound for unrestricted arithmetic or Boolean circuits.

Consider a vector $y$ on permutations. With one fixed listing for each $t$-set, put

$$
L(y)_{I,J}=\sum_{\pi}\mathrm{sgn}(\pi)y_\pi
$$

over permutations taking the first $t$ positions to the list of $I$ and the next $t$ to the list of $J$. On the target $y=\mathrm{sgn}$ each summand is one. On an edge product $y_\pi=\prod_i A_{i,\pi(i)}$ this is the coefficient test on a masked determinant. The [equivalence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/EdgeRankPermanent.lean) handles transposed indexing and zero weights.

### The cost of one mask

Factor off the selected entries from the first and second blocks, giving a row and a column factor. What remains is the determinant of the ordered coordinate vectors for $I$, those for $J$, and a fixed list $D$ of the remaining $d=n-2t$ vectors. Equivalently these determinants pair two exterior powers of the quotient by $D$ when $D$ is independent.

The Lean proof works for arbitrary lists in both varying blocks. If every determinant vanishes we are done. Otherwise take a basis from any nonzero pairing. Expand each vector of the first block in this basis. A repetition, including use of any of the last $d$ basis elements, gives a zero determinant. Reordering the chosen $t$ distinct elements from the first $2t$ changes at most the sign. Thus $\binom{2t}t$ rows span, before or after scaling. This argument also allows fixed extra edge weights.

For $r$ terms all minors of $L$ of order $1+r\binom{2t}t$ vanish. These are polynomial equations in $y$, so they hold on the entire secant closure.

### Recovery on the target

The matrix at sign is $d!$ times $M_{I,J}=[I\cap J=\varnothing]$. Suppose $Mx=0$. Sum the equations over $I$ containing a fixed $j$-set $S$ with $j\le t$. This gives

$$
\binom{n-t-j}{t-j}\sum_{J\cap S=\varnothing}x_J=0.
$$

Cancel the binomial coefficient. Given the sum over sets avoiding $S$, subtract the sum over those also avoiding $i$ to require membership of $i$. Repeated subtraction recovers every individual entry of $x$ as zero. In positive characteristic the same proof applies whenever all the binomial factors and $d!$ survive. This includes characteristic greater than $n-t$.

### Finite exponential estimate

For $R(n,t)=\binom nt/\binom{2t}t$, the ratio between consecutive layers is $(n-t)/(4t+2)$. At $n=5t$ the proof inducts on the stronger lower envelope

$$
R(5t,t)\ge \frac{35t+9}{9(5t+1)}(5/4)^{5t}.
$$

After clearing factorials and comparing successive values the difference polynomial has nonnegative coefficients. For $n=5t+i$, the five cases $0\le i<5$ use layer $t$ for $i\le2$ and $t+1$ otherwise. The same coefficient comparison gives the uniform bound. The finite theorem needs no asymptotic approximation.

[The cover theorem](loss/) bounds the rank attainable in small characteristic even with arbitrary residual edge weights. It explains both losses in characteristic three for ChihweiLHBird's two-subset matrices.

[The tensor theorem](tensor/) proves repetition on unrestricted global masks, including tests over field extensions, and the five-letter border bound in every characteristic except two.

[The block theorem](blocks/) combines different small rank certificates into one large test over a rational function field.

## Verification

The [Lean modules](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefix `SubsetTest`.

| Modules | Results |
|---|---|
| Count, Disjoint | Binomial count, recovery by subtraction, full rank |
| Complete, Sign | Completion multiplicity and target matrix |
| Stack, Canonical, Rank | Basis expansion, repetitions and universal pairing bound |
| Mask, Lower | Factorization and rank transfer for all three models |
| Ratio, Envelope, Optimize, Exponential | Finite inequality, optimal layer, two-letter sharpness |

[The independent checks](subsets.py) directly sum permutations for all admissible layers up to eight letters, including zero and singular masks. They compare every entry to a complementary-minor calculation, check the sign ranks in five characteristics, test the ratios through 300 letters and verify the four weighted examples of 754590baa72c. The latter use direct permanent expansion and integer elimination. The two gcds are $2^{71}3^7$ and $2^{117}3^{12}$. The ranks in characteristic three are 39 and 58. These finite computations are separate from the formal proof.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SubsetTestExponential
lake env python3 -B ../../tools/witness-rigidity/replay.py SubsetTestAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/subsets/subsets.py
```
