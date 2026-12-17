# Three extra bits suffice below twice minimum

Let $f$ be a nonzero Boolean indicator on $n$ binary variables with degree at most $d$ over $\mathbb F_3$, where $n=d+m$. Put $M=2^m$. If the support has fewer than $2M$ points, its affine dimension over $\mathbb F_3$ is at most $m+3$.

This solves the whole open interval for affine decoding. The upper envelope is exact as a uniform guarantee over all dimensions.

| Weight | Extra physical bits sufficient | Example needing all of them at the left endpoint |
| --- | ---: | --- |
| $[M,5M/4)$ | 0 | A face |
| $[5M/4,3M/2)$ | 1 | Five satisfying inputs of a four-bit residue test |
| $[3M/2,7M/4)$ | 2 | Six words on five bits |
| $[7M/4,2M)$ | 3 | [Seven words on seven bits](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SharpSeven.lean) |

The preceding [signed bounds](../../../README.md) already give the first three rows. The last row has no dependence on the distance from $2M$. Signed polynomials can require arbitrarily many extra bits there. The strict inequality matters for indicators too. At $2M$, use a selector and two blocks of $m$ bits. Set the block named by the selector to zero and leave the other block free. The indicator has degree $m+1$ for $m\ge1$ and the support has affine dimension $2m+1$.

## What the result buys

The encoder copies at most $m+3$ input bits. Each original bit is an affine function of the selected bits on valid codes. A polynomial of degree at most three on the entire code cube is nonzero exactly on the valid codes. Its values there can be either sign. Equivalently, on the original cube one can describe the support by affine equations and one cubic nonvanishing test. These are [Lean theorems](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/InteriorBoolean.lean) in namespace `BoundaryRank`.

| Statement | Theorem |
| --- | --- |
| Three extra dimensions for every pivot | `three_extra` |
| Lossless projection with projected degree at most the number of extra bits | `projection_three` |
| Affine equations and a cubic | `cubic` |
| Affine writing, affine reading and degree-bounded validation on the same code | `reversible` |
| Affine decoder width at most $m+3$ | `decoder_bound` |

If the support is listed explicitly, row reduction on its constant and bit columns gives such a projection. The projected validator assigns each valid word the product of its parity sign and the parity sign of the original witness. That value is well defined by injectivity. The bound on degree follows by transporting vanishing moments. For a succinct verifier, finding the right columns or computing those signs may itself be expensive. The theorem does not imply a polynomial-time search algorithm.

## Proof

Write $F(x)=(-1)^{|x|}f(x)$. By degree duality all its marginals on fewer than $m$ bits vanish. We call this order at least $m$. The minimum weight of a nonzero table of this order is $M$. A pivot is a set $Y$ of $m$ bits on which the marginal is nonzero. Its entries are a nonzero multiple of the parity signs, so each of the $M$ cells occurs.

Let $V$ consist of the tables $Fz$ where $z$ is affine and the mass of $Fz$ vanishes separately on each pivot cell. An affine reading can be centered this way by subtracting its signed conditional mean on the pivot. This mean is affine. Thus $r=\dim V$ is the excess of affine dimension over $m$. Members of $V$ have order at least $m-1$. Refer to the [boundary proof](../README.md) for the filtered dimension estimates used in the reduction.

### Make every positive side small

Assume a counterexample of least order $m$. The signed bound, integrality and the two disjoint information sets at order three imply $m\ge4$. For a varying coordinate choose a side $A$ of weight below $M$ and call the other side $B$. Each side has order at least $k=m-1$ with $N=2^k$. Adjoining the coordinate to a pivot of $A$ gives a parent pivot. The induction hypothesis bounds the excess dimension of $A$ by three.

Write $E(X)=4|X|/N-4$ for the excess in quarters on either child. We have $E(A)+E(B)<8$. Suppose $E(A)\ge3$. The high subspace consists of centered directions that still have order $k$. If a child has excess dimension $s$, the opposite child has at least $r-s$ high dimensions. Two high dimensions on $A$ would already cost four quarters. Thus $B$ has excess dimension at least three. If $s_A\le2$, two high directions on $B$ cost at least five quarters by the filtered bound. This is impossible. Hence $s_A=3$ and $A$ has no high directions. Consequently $s_B=r\ge4$, $|B|<9N/4$, and a direction lost on $A$ supplies an affine multiplier $z$ on $B$ preserving order $k$.

**This multiplier omits a value.** Otherwise each of the three slices has order at least $k-1$ and weight at least $N/2$. Each complement, weighted by $z-a$ for the omitted slice $a$, has order at least $k$ and weight below $7N/4$. Thus its affine dimension is at most $k+2$. At least one complement has weight below $3N/2$ by averaging, hence dimension at most $k+1$. Its intersection with either other complement has affine dimension at least $k-1$. Submodularity and the dimension of $B$ force equality in both intersections. Each intersection has at most $2^{k-1}$ points by projection. Together they partition the smaller complement. This forces that complement to have minimum weight and dimension $k$, contradicting submodularity.

The two remaining values cut $B$ into two order-$k$ pieces. Both are minimum by the first weight gap. Translating $z$ by a multiple of the indicator of $B$ gives their Boolean indicators as affine readings on the support. Replacing the old coordinate by these two readings preserves the affine span and the signs. On the other hand, when $E(A)<3$ we can simply use the bit for $A$. Do this simultaneously for all bits. In this equivalent representation every positive side has weight below $7N/4$, so each has at most two excess dimensions.

If $r\ge5$, a positive side of excess dimension one would put at least four high directions on the other side, and one of dimension two would put at least three there. The two prices sum to at least eight in either case. Hence every positive side would be minimum or empty. The [missing vertex argument](../README.md#one-missing-vertex-decides-the-signs) then contradicts the signs. We are left with $r=4$. See `omits`, `wide_split`, `Window.represent` and `reduced_rank`.

### Sample the cells with at most two missing bits

Choose a pivot in the new representation. Identify a label with the subset of $Y$ set to one. Each nonempty label lies in a positive restriction, so its cell has at most four points. The empty label is the sole exception. For $i\in Y$, let $V_i$ be the image of $V$ after restricting to $x_i=1$ and extending by zero. We know $s_i=\dim V_i\le2$.

Let $b$ be the rank of $V$ on the union of the nonempty labels. **These $b$ dimensions can be sampled entirely on labels of size at least $m-2$.** If a table in $V$ vanished there but survived elsewhere outside the empty label, take a largest surviving nonempty label $y$. Restricting to its positive bits would confine the table to this cell while retaining order at least two. This needs at least four points. It also needs a spare point in the cell. Indeed $Fz^2$ would have zero mass there by testing against $z$, whereas $z^2=1$ everywhere on the cell if all its points were used. This contradicts the nonzero pivot mass. See `room_order` and `top_detects`.

Choose $b$ independent evaluations on these labels. Each evaluation appears on at least $m-2$ positive sides. Those on side $i$ are independent even after restriction. Hence

$$ b(m-2)\le\sum_{i\in Y}s_i\le2m. $$

### If all four dimensions appear

For $b=4$, the inequalities force $m=4$, all four sampled labels to be pairs, and each $V_i$ to be completely determined by its two local samples. A reading supported at one sample in this basis is therefore confined to the four sublabels of its pair.

More is true. On any label $y$, the centered readings must have rank at least the number of sampled pairs containing $y$, counted with multiplicity. Suppose $u\in V$ vanishes on the cell at $y$. For a sampled pair $T\supseteq y$ and a physical bit, center the bit and retain only its sample values at $T$. The resulting $Fg\in V$ agrees with the centered bit after weighting on the cell at $T$. To see this, split the discarded samples according to which of the two bits of $T$ they lack. Each part vanishes on the corresponding positive side.

Now $ug$ has order at least two and projects onto the four sublabels of $T$, missing $y$. Thus its projection is zero by minimum weight. This tests $u$ against every physical bit at $T$. Along with centering, it gives order at least two for $u$ restricted to that cell. The spare point argument forces zero. Consequently the values of $u$ on $y$ determine all the claimed sample values. Centering costs one more point in every cell. Each pair charges four sublabels, so the support has at least $16+4\cdot4=32$ points. See `Saturated.places` and `Saturated.twice`.

### If some dimensions are confined to the empty label

Now $b<4$. A nonzero hidden direction has order at least $m-1$, so the empty cell has more than $2^{m-1}$ points including a spare. Its size is at most $2^4$ by affine recovery. Again $m=4$.

Let $C$ denote the size of the empty cell and $t$ the dimension of the sum of the spaces $V_i$. On the other cells, the $b$ visible centered readings are orthogonal to these products under the signed pairing, since the total degree used is at most three. They are also orthogonal to all 15 cell indicators. The product directions are centered in each cell and the indicators have nonzero signed mass there. These two test spaces therefore add directly, giving

$$ w\ge C+15+b+t. $$

Any nonzero $V_i$ gains at least one dimension when we restrict the full product space to side $i$. Otherwise $V_i$ would be closed under multiplication by every pivot bit. Isolating a cell would give a nonzero order-two table on a nonempty label with no room for a spare. If $s_i<b$, the kernel on side $i$ still has a visible direction. Applying the same argument to that kernel on a side where it survives gives two additional product dimensions. At $b=3$ the sampling inequality guarantees a side of rank two. For $C$ we also use the generalized minimum support bound for $4-b$ order-three directions. See `product_cost`, `unstable`, `lost_products` and `no_partial`.

| $b$ | Lower bound on $C$ | Lower bound on $t$ | Lower bound on $w$ |
| ---: | ---: | ---: | ---: |
| 1 | 14 | 2 | 32 |
| 2 | 12 | 3 | 32 |
| 3 | 9 | 5 | 32 |

The remaining case $b=0$ makes every nonempty label a singleton. The same missing vertex contradiction used at the boundary finishes the proof.

## Reproduction and scope

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.InteriorBoolean
lake env python3 -B ../../tools/witness-rigidity/replay.py InteriorAudit BoundaryAudit
python3 -B ../../tools/witness-rigidity/nonlinear/boolean/interior/coding.py
```

Run these commands from the Lean project. The Python check builds encoders, decoders and validators independently for every nonzero indicator through four input bits meeting the weight condition and for larger examples. It also checks the last numerical bounds. The universal proof does not use this enumeration.

The new arguments here are the rounding at nine quarters, the high-label sampling and propagation rules, and the count combining product growth with the exceptional cell. They use the earlier signed filtration and parity consistency criterion. Basic linear algebra, minimum support, generalized weights and polynomial duality provide the underlying methods. The hypotheses differ from classical binary Reed–Muller and [trade volume](https://arxiv.org/abs/1811.00015) results. No priority claim is intended. A remaining decoder question is whether degree two can always save one bit from the three-bit overhead in the last row.
