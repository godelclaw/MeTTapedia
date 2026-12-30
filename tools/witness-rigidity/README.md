# Witness sets near minimum support

[What does it cost to select a witness?](compatible/priced/isolation/results/README.md) connects priced observations, restricted rereading, shared circuits and test design. The [22-page guide](compatible/priced/isolation/results/Selection.pdf) includes the one-percent graph proof and a selector bound for every sufficiently large physical length.

[Counting inside polar kernels](compatible/kernels) gives a general finite-group image theorem and the unconditional lower bound $3^{(2-\sqrt{2})m}$ for the ternary quadratic question.

[Which distinctions can we afford to forget?](compatible) gives an exact description of safe linear merges, a forest formulation of quadratic separation and an adaptive index coding theorem.

[Nonlinear witness rigidity](Nonlinear.pdf) follows the change from affine to quadratic decoding, the Boolean three-bit bound and the cost of shared computations. It connects these results to [ternary projections](nonlinear/masks) and [signed faces](signed-faces). The [17-page report source](Nonlinear.typ) links each section to the mathematics and distinguishes formal proofs, finite searches and open questions.

[How many bits describe a witness?](Rigidity.pdf) is a 19-page guide to the main arguments, worked examples and open questions. The [Typst source](Rigidity.typ) links to the proof and experiment revision used for the report.

[What does a short witness cost to read and to write?](nonlinear) gives the exact threshold for quadratic decoding with one extra bit, a complete classification at the threshold and a sharp separation of encoding, decoding and validation costs.

A separate [computer-assisted proof for seven-site parity](signed-faces) excludes every signed sum of at most 35 faces at rational shifts outside {−3,−1,1,3}. It includes the 50 six-site orbit representatives with coefficients, an alternative incidence proof checked in Lean from the projection conditions, and instructions for independent checks.

Fix a nonzero polynomial function on the Boolean cube, with multilinear degree at most d over any field. Let w count the inputs where it is nonzero. Its weight relative to the minimum is ρ = 2ᵈw / 2ⁿ. For an indicator, w counts satisfying assignments.

**The first two gaps.** Either ρ = 1, ρ = 5/4, or ρ ≥ 21/16. Both thresholds are sharp even for a single equation modulo three. On four bits the equation with sum zero has five solutions. On six bits the equation with sum one has 21 solutions. Both equations have indicator degree at most two.

## A route through the results

| Question | Principal result | Lean entry point |
| --- | --- | --- |
| [How large can a sound system be?](nonlinear/energy) | The exact maximum is $6^m$, with a unique maximizing set. Signed counts also give an exponential bound on the number of outputs. | `Energy.zeros`, `Energy.witness` |
| [What does a single collision force?](nonlinear/clashes) | At least $(3/2)^m$ legal colors. One full vertical derivative on a sparse row rules out half-size witnesses even with first-input interactions. | `Clash.unrestricted`, `Clash.Regular.excludes` |
| [What must a half-size projection hide?](nonlinear/twins) | Every sparse legal center must have at least $2\cdot3^k$ collision directions, even with arbitrary mixed terms. | `Twin.single`, `Twin.price` |
| [What does a shared gate buy?](nonlinear/access/circuits) | Charge a gate once across output products. A fixed ternary sketch for pair parities needs one trit per pair. Two adaptive queries solve three pairs with affine terminal answers. | `Circuit.optimum`, `PairRead.fixed_cost`, `Adaptive.upper` |
| [What can a single correction do?](nonlinear/correction) | Five trits per six marks plus one shared bit handle all doubles. A second mode extends coverage to a linear weight with linear savings, preserving soundness. | `Hexagon.savings` |
| [How often must a triple leave the line?](nonlinear/triples) | A common correction through triples forces $m\le k+18$. Above that threshold, quadratically many site triples require other witnesses. | `Triad.trits`, `Triad.escapes` |
| [Which derivatives must lose rank?](nonlinear/tangent) | At every legal input with fewer than $m-k$ active first coordinates, the combined derivative in second input and witness has rank below $2k$ for some index. | `Tangent.drop` |
| [How many legal outputs can a quadratic map use?](nonlinear/colors) | Eight are necessary and sufficient on three sites. Four sites need at least ten, exceeding the capacity of two witness trits when no product mixes witnesses with inputs. | `Palette.through_three`, `Palette.beyond_half` |
| [Which ternary indicators attain five quarters?](#classification-over-the-field-of-three-elements) | Four or five checked labels, with signed copies and pins | `Indicator.second_iff` |
| [How much can a witness be compressed?](#sharp-stability-all-the-way-up-to-twice-minimum) | At weight (2−δ)M, an affine decoder needs at most 1 + log₂(1/δ) extra coordinates. Signed examples attain every step from rank two onward. | `Filtration.rank_weight` |
| [Which signs come from indicators?](#which-signed-tables-come-from-indicators) | A binary span criterion on every support in odd characteristic or characteristic zero | `SignGraph` module |
| [How many witnesses can certify failure?](#when-do-four-witnesses-suffice) | Four suffice above density 11/16. The cutoff is sharp. | `SignCode.four_iff`, `sharp_density` |
| [Can every sharp signed example be recoded?](#a-signed-extremizer-that-no-affine-indicator-lift-can-preserve) | Six points obstruct every affine lift of the punctured faces from dimension three on | `Chart.two_cubes` |
| [When do extension counts bias a query?](#when-extension-counts-bias-a-query) | Two fair bits can expose any discrepancy below three halves. At twice minimum every bit can be necessary. | `ExtensionCount.thin_iff`, `twice_global` |
| [What survives at three halves?](#what-survives-at-exactly-three-halves) | Up to 24 parallel cubes. Two quadratic equations suffice and can be necessary. | `DegreeLE.parallel_cubes` |
| [Can every independent bias be evaluated?](#weighted-inference-throughout-the-open-seven-quarters-interval) | Linear-size semiring circuits for ternary supports below seven quarters after compilation | `Syndrome.degree_inference` |
| [Which coefficients suffice?](#every-integer-budget) | A unique least fixed set for each budget, given one leading term | `LocalMoments.least_all` |
| [Which weight layers force polynomial identities?](#polynomial-closure-of-arbitrary-unions-of-hamming-layers) | An algorithm in every prime characteristic, including boundary layers | `LayerClosure.correct` |
| [What does a formula expose?](#sharp-costs-for-observing-every-subfunction) | Sharp control, multiplicity and restriction bounds for read-once blocks | `SharpBand`, `CollisionGap`, `BlockRank` modules |
| [Which named constraints must be retained?](#priority-order-deletions-and-weighted-solutions) | Least summaries preserving the first k failures, with sharp rank bounds | `PrioritySharp`, `SevenMaximum` modules |

The [finite checks](#independent-finite-checks) and [reproduction commands](#reproduction) are at the end. The query and circuit bounds specify an access model. They do not imply a separation of general complexity classes.

## How to read the proof

Import `Mettapedia.Combinatorics.WitnessRigidity.Spectrum`. In that namespace's parent, `DegreeLE.second_gap` gives the field-independent statement and `system_second_gap` specializes it to affine systems over the ternary field. `second_attained` and `third_attained` check the two examples. All comparisons of weights are in the natural numbers.

The key question about a partial assignment is how many ways it extends. Multiply the original table by parity. Project this signed table onto a smallest set of coordinates where its sum over some cell survives. On these m coordinates every cell has alternating nonzero mass, so each has at least one extension. Write M = 2ᵐ and e = w − M. If the order m exceeds n − d, the original ratio is already at least two.

1. The signed average of any bit given the m observations is affine. Subtract this prediction from the bit and multiply by the signed table. This residual vanishes on all singletons. Its weight is at most 2e, since k ≤ 2(k − 1) for k ≥ 2. A nonzero residual has weight at least M/2 by the same projection bound. This proves the first gap.
2. Below 21M/16 the first gap applied to the residual forces its weight to be exactly M/2. It sees a double, since concentrating only on cells of size at least three would give weight at most 3e/2. Test the residual against its own bit and project. The resulting covariance is nonzero on that double and has order at least m − 2. Each of its at least M/4 nonzero entries needs two residual hits. This uses all the hits. On such a cell the prediction is neither zero nor one, so the two hits exhaust the cell.
3. Two nonzero residuals must overlap on a double or their combined excess would be at least M/2. Their mixed covariance again requires M/4 cells. Thus they see exactly the same doubles. Every nonsingleton has some varying bit, giving exactly M/4 doubles overall. The proof uses neither positivity of signed averages nor division by two.

For r independent ternary equations, multiply the factors 1 − L² for their affine residuals L. This gives degree at most 2r, with arbitrary sharing, coefficients and offsets. For dependent rows use a basis of a consistent system to obtain the rank bound. Graph realizability is a separate condition.

## Stability over every field

Set n = d + m, M = 2ᵐ and assume M < w < 3M/2. Allow arbitrary field values on the support. **Project onto m + 1 coordinates. After multiplying by parity, the projected table is a single affine function times parity, and the original signed table can be recovered exactly by an affine map on its support.** In particular one additional bit beyond the pivot identifies the witness. The reverse implication also holds. See `DegreeLE.lift_iff`, `AffineLift.face_eq` and `AffineLift.order`.

The domain qualifier matters. Each coordinate of the reconstruction must be affine where the projected value is nonzero. Its affine formula may take values other than zero or one elsewhere. Insisting on a Boolean affine formula on the entire cube would exclude the two auxiliary bits in the ternary classification. The proof of the converse transfers vanishing moments using only the values read on the support.

### How the extra bit works

Consider any two active bits u,v and their signed predictions g,h given the pivot. Use the total signed mass of a cell times its covariance as the test. Its order is at least m − 2. A nonzero test which vanishes on singletons occupies at least M/4 cells. Two such tests must meet on a double because their combined support count otherwise fits inside the excess w − M.

1. An affine equality holding on at least one hit per cell holds everywhere on the support. Its residual would have weight at most w − M and at least M/2. Thus each active variance is nonzero somewhere. Otherwise the bit always has a Boolean mean, and at least one hit in each cell agrees with this mean.
2. On a double where both bits vary, they agree or are opposite. Their variances agree and their covariance is equal to the variance up to sign. The two variances meet on a double, so the mixed test is nonzero. The difference of variances must vanish globally, since it cannot meet the mixed test on a double. Applying the same argument to the sum and difference of the mixed and diagonal tests chooses a single global sign. Complement v if needed.
3. In a cell, write D = g − h. With the chosen orientation the four signed masses divided by the total, in order 00, 01, 10, 11, are

       (1−g)(1+D),  −(1−g)D,  gD,  g(1−D).

   Outside characteristic two, if the variance is nonzero and D is nonzero, all four masses are nonzero. Indeed g + h = 1 and both means are nonbinary. Multiply the diagonal test by D. This cubic test, if nonzero, needs at least M/8 cells. At each such cell four hits cost two extra witnesses beyond the two already charged to the diagonal. The total excess must then be at least M/4 + 2(M/8) = M/2, a contradiction.
4. The mass formulas now give at least one hit per cell with u − g = v − h. This also follows directly in characteristic two, where D is zero or one. Step 1 extends the equality to every hit. Thus all nonzero residual tables agree up to sign. Given the pivot and one active bit, all the other bits have affine reconstruction formulas.

These are `SmallPivot.extend`, `SmallPivot.share`, `SmallPivot.refinement`, `Joint.four`, `SmallPivot.residual_sign` and `SmallPivot.recover`. The bound on the support is strict. The example in `Boundary` needs three extensions over one pivot cell.

### Exact spectrum inside the interval

For a fixed positive degree bound d the following list is necessary and sufficient. The more restrictive Boolean column refers to functions taking only the values zero and one.

| Characteristic | Arbitrary values, shown as w/M | Boolean indicators |
| --- | --- | --- |
| Two | None | None |
| Three, including extension fields | The single-check counts described below, divided by M | The same counts when d ≥ 2. None at d = 1 |
| Zero or at least five | 5/4 for m ≥ 2, 11/8 for m ≥ 4, 93/64 for m ≥ 6 | None |

See `signed_spectrum`, `nonternary_spectrum`, `ternary_spectrum` and `DegreeLE.indicator_gap`. The Boolean exclusion outside characteristic three has a simple explanation. A singleton and a double would need signed totals equal up to sign, so two signs must sum to a sign. For characteristic three the indicator coefficients and tests already lie in the prime subfield. The block classification itself is formalized over the prime field.

For the other characteristics the dimension condition is significant. The weight 11 is integral at m = 3 but impossible there. To count the permitted weights, observe that an active prediction is Boolean on more than half the pivot cube. In each direction there is an edge with two Boolean endpoints, forcing every slope to be zero or a signed unit. Reverse the negative slopes. With k remaining nonzero slopes, the number of successes on the active cube is a sum of coefficients in row k + 1 of Pascal's triangle. In characteristic zero or at least five, the contributing indices are at least five apart. Row nine gives at most 127 out of 512, and subsequent averaging cannot increase that fraction. The earlier central counts give the three ratios in the table. Affine polynomials on three, five and seven bits, vanishing on the central layer of weight one, two or three respectively, attain them. In characteristic three the walk instead cycles through three residues.

### A complete signed normal form

Here is a more explicit description in the same strict interval. Think of a **copy basis** as a set of physical coordinates from which every other bit is constant, a copy, or an inverted copy. It can be read off from the nonconstant columns of a truth table by identifying complements. Projection onto a copy basis preserves the signed vanishing order in both directions for every size and field (`CopyBasis.order_iff`).

Choose m+1 retained bits, called z. Select k of them, invert any subset of the k, and let t(z) count the resulting ones. The selected bits and any other retained bits are all read directly in the output. For one integer ℓ in [0,k], put G(z) = t(z) − ℓ in the field. Omit exactly those z with G(z) = 0. For every other z the parity-twisted mass of the output is c (−1)^|z| G(z) for one nonzero scalar c. The exponent uses the original retained bits, before inversion.

| Characteristic | Constraint on the check | Remaining output bits |
| --- | --- | --- |
| Two | The open interval is empty | |
| Three, including extension fields | k ≥ 3, omit a residue modulo three | Pins, copies, and copies of G(z) − 1, all optionally inverted |
| Zero or at least five | 3 ≤ k ≤ 8, omit just one central level ℓ = ⌊k/2⌋ or ⌈k/2⌉ | Pins and copies, all optionally inverted |

`DegreeLE.layer_iff` proves both directions with the interval as a hypothesis. The characteristic-three row describes candidates to which the interval test still applies. For example, omitting residue zero on three bits gives the upper endpoint. Signed tables allow even copy multiplicities. At the endpoint itself, x+y−1 on the domain x+y ≠ 0 over an odd prime field reads a new bit despite using only the two coordinates x,y. Thus the strict density cutoff in the read theorem matters.

**Why so few possible reads?** The nonzero domain of an affine g has density strictly between 1/2 and 3/4. Expose one direction with nonzero slope. A parallel edge contains a root exactly when the predicted bit is Boolean. This happens on more than half of the edges. A successful adjacent pair in each other direction forces its slope to be zero or a signed multiple of the exposed slope. After flipping inputs and using a root to fix the offset one gets G. Binomial concentration then gives the central levels outside characteristics two and three.

For any affine read h that is Boolean on this domain, the product g h (h−1) vanishes everywhere. Write a and b for the two slope vectors. Third differences along distinct i,j,k give

    aᵢ bⱼ bₖ + aⱼ bᵢ bₖ + aₖ bᵢ bⱼ = 0.

If b has two nonzero entries, every nonzero direction of a must also occur in b. There are at least three. As b has signed unit slopes there, the displayed equation adds three signed copies of one nonzero scalar. This forces characteristic three and alignment of all signs. Second differences fix the offset, giving precisely G−1 or its complement. See `BitOn.third`, `BitOn.exceptional`, `Band.column_iff` and `AffineLift.normalize`.

### Which supports survive changing fields?

Here realizability means existence of **some** degree-at-most-d function with that exact support. Even its nonzero values are free to change. In the strict interval the answer is the same in characteristic zero and every characteristic at least five. It is also the same across all fields of characteristic three. The two classes of fields overlap as follows.

* Start with a support realizable in characteristic zero or at least five. It is realizable in characteristic three exactly at weight 5M/4.
* Start with a support realizable in characteristic three. It is realizable in characteristic zero or at least five exactly at weight 5M/4 **and** with a copy basis of size m+1.
* A ternary Boolean indicator in the interval always requires m+2 physical coordinates for a copy basis. Consequently its support has no realization, even with arbitrary signed values at the same degree bound, outside characteristic three.

For example, on five bits, omitting level two leaves 22 points, as does omitting levels one and four. Only the latter support is invariant under complementing all bits. Equal weight alone need not identify a shared support. See `change_field`, `Realizable.ternary_iff`, `Realizable.large_iff`, `Indicator.basis_iff` and `Indicator.no_other_field`.

An exchange of two coordinates on one interior layer equates their slopes for every affine function vanishing there. The function is therefore a scalar multiple of the count minus the level. This gives an elementary affine proof of the degree-one case of the single-layer closure law in [Srinivasan and Venkitesh, Theorem 1.5](https://arxiv.org/abs/2111.05445). The formalization also handles inversions and unused variables. Projecting the signed table onto a copy basis reduces the field question to this law. With the central-level bounds, no layer wraps in characteristic at least five. In characteristic three an interior central level occurs alone exactly when k is three or four. Two still-unused checked coordinates can supply any ternary residue, so every pair of labels in the indicator classification varies freely. This is what makes all m+2 labels essential.

## Classification over the field of three elements

Assume a Boolean indicator, n = d + m, M = 2ᵐ. Use the actual number of satisfying strings, including all free variables. A **copy block** consists of one latent bit copied into a nonempty odd number of positions. Any of the copies can be complemented. Every remaining physical position is fixed independently to zero or one.

| Weight | Structure of the support |
| --- | --- |
| M | m independent copy blocks |
| 5M/4 | m + 2 copy blocks. The sum of either four or five of the latent bits is one modulo three |
| Strictly between M and 3M/2 | m + 2 copy blocks. The sum of k latent bits equals a modulo three. Either k = 4 and a is zero or one, or k ≥ 5 with any residue |

All latent bits outside the sum are free. The first row follows from `Indicator.minimum`. The two other rows are exact equivalences, including the converse degree bounds, in `Indicator.second_iff` and `Indicator.thin_iff`. The degree is necessarily d by `DegreeLE.tight`. To see why the five-bit option is needed, the ten weight-one or weight-four strings on five bits admit no independent bit flip. A four-bit check on the same number of latent bits always admits one.

The integer count in `slice_formula` is

    2ᵏ (3w − 4M) = 4M (−1)ᵏ c,   c = 2 if a + k ≡ 0 (mod 3), and −1 otherwise.

At the endpoint the reduction already fails. On five bits the six integers 4, 11, 14, 23, 24 and 30, read in binary, define a degree-three indicator. Looking at bits 0 and 2, the observation 0 and 1 has three extensions. Every column varies and no pair agrees up to complementation. Even an arbitrary relation on four latent bits cannot cover these strings by pins and copies. See `Boundary.obstruction`.

### Why one check suffices

For the parity-twisted table F, call an affine form L centered if the sum of FL in each cell is zero. Call it active if it is nonzero somewhere on the support. Define B(L,H) by summing FLH in each cell. The key is `Pivot.rank_one`, which applies to arbitrary ternary tables before imposing Boolean values.

* For active L, the diagonal B(L,L) is nonzero. Otherwise each cell has at least one zero of L on its support, since every nonzero square is one. Then FL has at most e hits, contradicting its lower bound M/2.
* Any nonzero B has at least M/4 hits by its order. Two nonzero pairings must be simultaneously nonzero on some double. Otherwise their combined support count, with multiplicity, is at most e. A singleton pays nothing and a cell of size at least three pays at most two.
* Apply this to two active diagonals to see that B(L,H) is nonzero. The two masses in a double are equal and the centered values are opposite. If L + H and L − H were also active, B(L,H) and B(L + H,L − H) would share a double. That would give two nonzero ternary values neither equal nor opposite. Hence all active forms coincide up to sign on the support.
* Subtract each bit's affine prediction. Any active bit now separates every cell, so each cell has size one or two. All active predictors take value two on the same doubles. Comparing slopes on edges and squares aligns them up to complementation. The bits then read constants, literals, or two auxiliary bits u and v satisfying g(y) + u + v = 0 for one affine form g of the observed bits y.
* For Boolean indicators, comparing the parity signs of both extensions on a double and across singleton edges forces every active block to have odd size. Complementing the negative coefficients turns the affine check into a sum. For the converse, odd blocks preserve parity up to a global sign. Push the signed table through the copy map using `Vanishes.transfer`.

## What survives at exactly three halves?

Take any signed ternary table f of order at least m, with 0 < w ≤ 3M/2. For a polynomial apply this statement to the table multiplied by parity. Fix **any** pivot Y. Then

* Every cell has between one and **three** witnesses.
* There is a set S containing Y, with s = |S| ≤ m + 2, from which every physical coordinate is recovered by an affine formula on the projected support.
* Multiply the projected masses by parity on S. The resulting function g, ignoring the other variables, has degree at most s − m. Conversely, for an affine projection of size s ≥ m, this degree bound is equivalent to order at least m.
* In the original variables, membership is equivalent to affine equations for the recovered coordinates together with g ≠ 0, where g has degree at most two.

See `Pivot.at_most_three`, `Pivot.plus_two`, `AffineProjection.degree_iff`, `Vanishes.endpoint_iff` and `DegreeLE.endpoint`. The polynomial machinery is field independent. In particular `cost_iff` identifies multilinear degree with the order lost by multiplying an arbitrary signed table. The two-coordinate result uses the ternary field.

**Both numbers are sharp for indicators.** The six-point example above has a triple and 31 distinct differences in ternary coordinates, including zero. Any affine image of three ternary coordinates has at most 27 differences. This rules out even an arbitrary subset of the full ternary parameter space (`Boundary.affine_lower`). Merely distinguishing points is a weaker requirement. The projection to bits 0, 1 and 4 separates these same six points.

### The proof via prescribed zeros

Call an affine form u centered if f·u sums to zero over each cell. Every bit minus its signed prediction is centered. Prescribe zeros of u on a set D. A cell of size k with r prescribed zeros gets an allowance of min(k − 1, k − r). **If the allowances sum to less than M/2, the restrictions of all such forms to the support span at most one dimension** (`RestrictedPivot.rank_one`).

Indeed, test pairs of centered forms u,v by summing f·u·v over each cell. A nonzero test needs at least M/4 cells. A nontrivial u must have a nonzero self-test, since otherwise u has a zero in every cell. This uses u² = 1 for every nonzero ternary value and the nonzero mass of the cell. The support of f·u would then fit within the allowance, contradicting its order m − 1. Two nonzero tests must meet on a double. Away from such a meeting their combined counts fit the allowance, since centering requires at least two unprescribed points for a nonzero test. On a double, both forms contributing to the test must be nonzero at both points. This forces the mixed test for two nontrivial forms to be nonzero. Finally the tests of u,v and of u+v,u−v cannot both be nonzero on any double. One of the four directions must vanish globally.

At the endpoint any two distinct prescribed zeros in the same cell bring the total strictly below M/2. On a double, prescribing one zero forces the other, so just one more evaluation determines any remaining direction. With no doubles, even a single nontrivial direction after prescribing the pair would need a double by applying the meeting argument to its self-test twice. Thus two evaluations suffice in all cases. Eliminate a residual nonzero at the first evaluation using its physical bit and repeat at the second. This proves affine recovery, and gives a preliminary limit of four witnesses per cell.

To exclude four, first observe that every nontrivial centered u has a nonzero test against some centered v. Otherwise restrict f·u to a cell where u is nonzero somewhere. The zero self-test forces at least one zero, leaving at most three points. Yet the tests against all bit residuals imply order at least two for this restriction, requiring four points. Now if any cell has four points, the sum of min(k − 1, 2) is strictly below M/2. This suffices for the meeting argument, since two tests can count a cell at most twice. The rank drops to at most one and every cell has at most two points, a contradiction.

### A sharp bound of 24 parallel cubes

At **equality** w = 3M/2 over the ternary field, the support has a product description. Choose one of at most 24 branches, then choose at least m − 4 bits freely. Each physical coordinate either reads a function of the branch alone or copies one of the free bits, possibly complemented. Every free bit is read directly somewhere. The branches are disjoint and the free reads are identical across branches. Both bounds are sharp, even for indicators.

For arbitrary weights in a commutative semiring, multiply two expressions.

1. For each branch multiply the weights of its branch-dependent coordinates, then sum the products.
2. For each free label multiply its literal weights separately for each of the two values, then add. Multiply these sums across labels.

This includes hard evidence, missing observations and arbitrary independent biases. See `ParallelCubes.weighted`. The cost given this description is linear in the number of coordinates. Enumerating all witnesses can still cost exponentially more. Extracting a description from an arbitrary input formula is a separate problem.

**Proof status.** Lean proves the 24-branch bound and weighted identity in `DegreeLE.parallel_cubes` and `DegreeLE.weighted_endpoint`. The finite hypothesis in the induction is proved in `Spin.throughEight`. The quadratic equation bounds and the ten-bit obstruction below are also proved in Lean. The count of distinct columns and the sharp example for parallel cubes use additional finite computations.

### Why large quadratic interactions disappear at equality

When n ≥ m + 2, enlarge the affine projection to exactly m + 2 coordinates. Multiplying its marginal by parity gives a polynomial q of degree at most two, nonzero on exactly 3/8 of its inputs. To study q, change bits to signs sᵢ = 1 + xᵢ in the ternary field. Adjoin a reference sign s₀ and replace each linear term in sᵢ by a term in s₀sᵢ. Fixing s₀ = 1 recovers the original polynomial. Simultaneous reversal of all signs preserves its values. Its graph now has an edge for each nonzero pair coefficient. Call a sign active if it meets an edge.

**Quadratic classification.** Let q = c + ∑ᵢ<ⱼ aᵢⱼsᵢsⱼ have nonzero density at most 3/8 and positive weight. Its density is at least 1/4, with at most four active signs at that minimum. With at least seven active signs, exactly one of the following shapes occurs.

* On identifying two active signs up to sign, q vanishes identically. Thus q = (sᵢ − εsⱼ)L, with ε = ±1 and L linear in the signs other than i. Each other active sign joins both i and j, and no two of those others are adjacent.
* The graph on active signs is a clique whose edge signs can be made equal by switching individual sign coordinates. Completing the square gives a nonzero multiple of 1 − L² for a signed sum L of all the active signs.

Neither shape can attain either endpoint with seven or more active signs. In the first case the density is half the probability that L is nonzero. In the second it is the probability that L is zero. For t nonzero summands the zero probability is (2ᵗ + 2(−1)ᵗ)/(3·2ᵗ), strictly between 1/4 and 3/8 when t ≥ 5. This formula also forces the constant term after completing the square, since nonvanishing at L² = 1 would give density above 3/8.

**Induction.** Assume at least nine active signs and no vanishing contraction. For *each* pair i,j take the lighter contraction sᵢ = ±sⱼ. The two densities average to the original density. The induction hypothesis applies to the lighter one.

1. Every active sign outside the pair stays active in the lighter contraction. Otherwise such a sign becomes a leaf joined only to j in the other contraction. Flipping the leaf changes the value everywhere, so the other density is at least 1/2. Consequently the lighter contraction has density exactly 1/4 and uses at most four signs. The other has density exactly 1/2, hence every leaf flip interchanges zero and nonzero. At a zero, flipping any two of these leaves gives another zero. Their separate changes must be opposite since they have no mutual edge. There can be at most two such leaves. This accounts for at most 4 + 2 + 2 active signs, a contradiction.
2. Delete i,j entirely. The remaining graph is unchanged by contraction. By induction it comes from one of the two shapes by removing at most one active vertex. Call a vertex with at least three neighbors a hub. Every such deletion leaves a hub, every hub sees every nonhub, and each hub has at least five neighbors. If all remaining vertices are hubs, the graph is a clique with constant triangle sign product.
3. The full graph has at least three hubs, since deleting any two vertices leaves one. Every hub sees every nonhub by choosing a deletion retaining the hub, three neighbors and the nonhub. Thus no nonhub can exist. The same retention argument gives every hub at least five neighbors, so after any deletion all survivors are still hubs. Every two triangles survive together in some deletion. Hence the graph is complete with constant triangle sign product. Switching signs using the edges at a fixed vertex makes all edges equal.

**Finite proof.** Start with the only light one-sign polynomial, zero. For each representative p on k signs, check every i and every ternary vector u of length k in

    q = p + (s_new − sᵢ) ∑ⱼ uⱼ sⱼ.

These are precisely the extensions with contraction p along s_new = sᵢ. One of the two contractions of any child is light. Relabeling and switching signs carries that contraction to a representative, and switching the new sign if needed gives the displayed form. Overall scaling by ±1 is harmless. Thus the recursion covers every case, including isolated vertices. When a table is dropped as equivalent the program checks an explicit signed permutation and scale against every coefficient. Failure to find a symmetry could only add redundant work.

The enumeration through eight signs tests 435,072 extensions. The numbers of representatives at sizes two through eight, including isolated signs and zero, are 1, 2, 5, 11, 19, 22, 25. With all signs active there are two endpoint classes at four signs, four at five signs, five at six signs, and none elsewhere. At seven and eight the code checks the stated alternatives directly. See `spins.py` and `check_spins.py`.

**Kernel verification.** The Lean proof uses the same contraction identity with a different traversal. At four or more active signs choose a pair disjoint from an edge. That edge survives either contraction, so the parent is nonzero. After classifying it on its active signs, pad its frame with the missing physical coordinates. The new sign is oriented to agree with the retained slot on the chosen contraction.

The search covers 413,769 coefficient vectors in 327 rows. Each table is evaluated on 256 input patterns in parallel. The two masks mark entries of value +1 and −1, with one designated bit every nine positions. After masking unused bits, reduction modulo 511 counts marked entries exactly because 2⁹ ≡ 1 and the count is below 511. The density agrees with the physical density by induction on the slots, pairing each assignment with its flip at the last independent coordinate.

Of the light candidates, 2,185 disappear because a slot is unused. The checker verifies the suggested slot by comparing the two halves of the table along that coordinate. For 476 more, it evaluates a proposed representative with a specified choice of slots, signs and scale, then compares the full masks. The resulting formula must read all active physical signs by the difference law, so it cannot merge two slots. Lean checks the minimum and shapes of the representatives directly. The proofs use kernel reduction on natural numbers. The generator and its symmetry search lie outside the trusted base.

### Returning to physical coordinates

At equality at most six signs are active. Fix the reference and keep the active ordinary bits. On these t ≤ 6 bits there are 3·2ᵗ/8 ≤ 24 possible choices, independent of all remaining projected bits. An affine Boolean read on this product with a nonzero slope on a free bit must be a literal of that bit. Its two values already exhaust the Boolean alphabet, and the slope fixes their order. This proves the branch description. If n = m + 1 the projected affine function is nonzero with probability 3/4, so it uses at most three bits by the ternary residue count. Still smaller dimensions are impossible.

Two more conclusions follow from the finite classification.

* Up to constants and complementation there are at most **12 distinct branch-dependent physical columns**. On each small support the program enumerates every nonzero slope vector up to sign, keeps those with exactly two values, and counts the induced bipartitions. This allows both an isolated reference sign and every possible active reference. For n = m + 1 append a coordinate pinned to zero. This preserves weight and order and gives the required m + 2 coordinates. Discard the pinned coordinate after applying the result.
* Throughout 0 < w ≤ 3M/2 the support is cut out by **quadratic equations** on the original bits. The two large shapes give sᵢ = −εsⱼ and L² = 1, or L = 0, respectively. For small shapes, eliminate all degree-at-most-two monomials restricted to the support, retaining their evaluations on the entire cube. Each point outside is excluded by a resulting polynomial vanishing on the support. Restricting the reference sign preserves the description. Add the affine recovery equations. A projected affine inequation L ≠ 0 is equivalent to L² = 1.

### Why the bound is sharp

Take the symmetric conference matrix C with zero diagonal and upper triangle `--+--++-+----++` in row order, writing ± for ±1. It satisfies C² = 5I. Over the ternary field the words (s,Cs) have weight enumerator 1 + 264z⁶ + 440z⁹ + 24z¹². This is the extended ternary Golay code by the [classification of the Golay codes, Theorem 1.1](https://aeb.win.tue.nl/2WF02/Witt.pdf).

Take only the 24 full-weight words, reading +1 as bit zero and −1 as bit one. For each of the 64 sign inputs the identity

    ∏ᵢ (Cs)ᵢ = ∑ᵢ<ⱼ Cᵢⱼ sᵢ sⱼ

holds in the ternary field. The left side is zero precisely at a missing input. After signing the indicator by parity and projecting onto the first six bits, the resulting mass is the product of those input signs times this quadratic. The other six coordinates are affine reads on its support. Thus the order is at least four, or equivalently the indicator has degree at most eight. Degree seven would require at least 32 points. Here M = 16 and w = 24.

The twelve columns are balanced and mutually orthogonal as real sign vectors. No two columns are copies up to complementation. A free label in a parallel decomposition would therefore flip exactly one coordinate. But distinct words have distance at least six. All 24 branches are necessary, and twelve distinct columns are attained.

### Exactly how many quadratic equations?

In the ternary field every degree-bounded function at ρ ≤ 3/2 has support defined in its **original variables** by affine equations and at most **two** equations of degree at most two. One nonlinear equation suffices at ρ < 3/2. If two are needed then the projected quadratic, after introducing a reference sign, belongs to the six-sign conference orbit. This is a necessary condition. Additional physical columns may enforce part or all of the projected constraint. The result covers arbitrary values on the support. See `DegreeLE.two_equations`, `Exceptional.weight_eq` and `DegreeLE.one_equation`.

For the two large shapes the proof is short. For a clique use the equation L = 0. For a product (sᵢ − εsⱼ)L use

    (sᵢ + εsⱼ)² + (1 − L²) = 0.

Each summand is zero or one in the ternary field, so the sum vanishes exactly when both do. For at most six signs, the finite certificate in `SpinEquations` exhibits one equation for 17 of the 18 nonzero representatives and two for the conference form. The kernel checks the truth tables and the degree after substitution. Pull back these tests along the physical projection and add its affine equations. If only m + 1 variables are available use 1 − L² = 0 for the affine inequation. The empty support admits a constant equation.

### A ten-bit obstruction from twenty triples

Fix the first of the six input signs above to +1. For the other five, write one bit for each sign, with the low bit first. The twelve inputs on which Cs has no zero are

    1, 3, 4, 10, 13, 14, 16, 22, 23, 24, 27, 29.

Duplicate each of the five bits to obtain an indicator on ten physical bits. Its degree is exactly seven and its weight is twelve, so ρ = 3/2. Indeed the parity of every doubled input is even. Each of the moments on zero, one or two coordinates vanishes modulo three. Degree six would require sixteen points.

**Any one quadratic equation valid on those twelve points accepts at least two extra doubled inputs, even with arbitrarily many valid affine equations.** The proof is a restriction on the entire space of possible equations. It does not depend on how a putative equation was constructed.

* Each of the other twenty five-bit inputs makes exactly three coordinates of Cs zero. These triples run through every three-subset T of the six output positions exactly once.
* Affine functions zero on the twelve inputs vanish on all twenty. For any quadratic g zero on the twelve, there are six ternary colors aᵢ such that on the input labeled T, g takes the value ∑ᵢ∈T aᵢ. Conversely every coloring is realized by ∑ᵢ aᵢ(1 − (Cs)ᵢ²).
* To check the forward implication it suffices to write each degree-at-most-two monomial at T as a linear combination of its values on eleven good inputs plus a triple sum. Use the same interpolation matrix for every monomial, with colors depending on the monomial. Extend by linearity and set the eleven values to zero. This is `DegreeLE.test_two` and `ConferenceSection.quadratic_rule` in Lean.
* Every five positions contain a zero-sum triple. Either some color occurs three times or all three colors occur. Removing one member of a first zero-sum triple therefore finds a second. This is the small case of the [Erdős–Ginzburg–Ziv phenomenon](https://www.sciencedirect.com/science/article/pii/0012365X9400328G). Lean checks the finite color statement after translating one color to zero.

To attain the lower bound, take the color one on three positions and zero on the others. Exactly the chosen triple and its complement give false positives. A second choice avoiding this pair removes both, with affine equations enforcing the double copies. See `ConferenceSection.sharp`, `two_extra`, `best_single`, `both` and `degree_exact`. The finite geometry of twelve points related to the ternary Golay code has a classical literature, including [Havlicek on the Witt design](https://arxiv.org/abs/1210.1926). The interpolation and zero-count arguments here can be verified without using the identification with a named code.

## Sharp affine recovery below seven quarters

Let f be a nonzero signed ternary table of order m, M = 2ᵐ. For a polynomial apply the statement after multiplying by parity. **Whenever 4w < 7M, any prescribed pivot extends to a set of at most m+2 physical bits from which every bit is recovered by an affine formula.** The support is given by the affine reconstruction equations and one inequation of degree at most two. The projected signed masses, after a parity change on the retained bits, have degree at most the number of bits added. Every pivot cell has at most four extensions.

The seven words in the mixed-characteristic example below have order two after twisting. At exactly 7M/4 they require five parameters, even allowing **arbitrary ternary values**. The first five bits work. Complementing these five bits gives five linearly independent readings modulo constants, as seen successively at A, D, E, H, C and G. This proves sharpness for indicators and signed tables. See `Pivot.seven_quarters`, `Vanishes.seven_quarters_iff`, `DegreeLE.seven_quarters`, `Seven.affine_lower` and `Seven.first_five`.

### The exact parameter count at every weight

Work with tables u = f·g where g is an affine reading. Two readings give the same u exactly when they agree on the support. Centering means that u sums to zero over each cell of a fixed pivot Y. Let R be the dimension of this centered subspace.

* All weighted readings together have dimension 1+m+R. The constant and the m pivot readings are independent modulo centered readings, by testing the empty and singleton cells. Conversely, selecting R independent point evaluations of centered readings and interpolating adds at most R physical bits to Y, enabling affine recovery.
* Every parametrization using s ternary scalars and an affine output map gives at most s+1 independent affine readings on the support. Therefore **m+R is optimal**, for arbitrary encoders as well as coordinate projections preserving Y. In particular R is independent of the pivot.

These are `Filtration.dimension`, `minimum_parameters` and `minimum_coordinates`.

### The dimension inequality behind stability

Choose any subspace V of weighted centered readings with dimension r₀ ≤ 3. Every element has order at least m−1. For j = 1,2,3 let rⱼ be the dimension of the subspace with order at least m−1+j. The stronger estimate is

    (r₀ + r₁ + 2r₂ + 4r₃) M ≤ 4(w − M).

This is `Filtration.Family.bound`. A basis adapted to the filtration costs 1, 2, 4 or 8 per direction, depending on how much cancellation it exhibits. Just taking three independent directions proves the seven-quarters threshold.

**Joint support.** Over any field, r independent tables of order at least b jointly use at least (2 − 2¹⁻ʳ)·2ᵇ points (`Carries.generalized`). This initial geometric bound is consistent with the generalized Hamming weights of [Beelen and Datta](https://arxiv.org/abs/1706.02114) for affine Cartesian codes. Here is a short way to get the inequality without enumerating monomials. Split the support into two smaller parts along any varying bit. If both restrictions are injective, apply induction at order b−1. If one loses t ≥ 1 dimensions, its image gives the bound at rank r−t and order b−1, while its kernel lives wholly on the other side at rank t and **full order** b. The surplus in the resulting inequality has sign (2ᵗ−2)(2ʳ⁻ᵗ−1) ≥ 0. At order zero use dimension alone.

**High orders.** For a centered g write B(g,h) for the cell sums of f·g·h. If B(g,g) vanishes everywhere, each cell has at least one zero of g, since every nonzero ternary scalar squares to one. So the weight of f·g is at most w−M. For one direction at order m+2 this self-test vanishes and w−M ≥ 4M. For two or three directions at that order the joint support bound gives w ≥ 6M or w ≥ 7M. These pay the entire inequality whenever r₃ is positive.

**Splitting the filtration.** Now r₃ = 0. Restrict on a pivot bit. Each side is again a pivot problem of order one less. Every direction lost on one branch keeps its full order on the other, gaining a level there. At a given level j ≥ 1 let aⱼ and bⱼ be the two kernel dimensions. If every level is preserved under taking pieces that still belong to V, the first branch has at least

    rⱼ − aⱼ + bⱼ₋₁ − bⱼ

dimensions at level j. The second branch has the exchanged bound. Add with the indicated costs. All losses cancel (`cost_split`). At the empty pivot at most w−1 independent centered readings are possible, which suffices since r₃ = 0.

**Where the dimension argument needs help.** A weighted direction f·g may split into two pieces both belonging to V, each of strictly lower order. Then the kernel contributions just counted can overlap. This is a real obstruction. On four bits take signed masses +1 at words 0,4,11 and −1 at 1,6,9, with bit 0 as pivot. The sum of bits 2 and 3 gives an order-two weighted reading. Each piece has order one and is supplied by one of the two bits. The profile is (3,3,1,0) and the displayed inequality is tight.

Here is how the extra cancellation pays in this case. All estimates below count excess in units of the minimum for the problem at hand.

1. If B(g,g) and B(g,h) vanish and f·g is nonzero of order at least b, the excess in points is at least ¾·2ᵇ plus the number of cells with B(h,h) nonzero (`orthogonal`). Write k for the number of nonzero g values on the support in a cell. It has at least k+1 points. When B(h,h) is nonzero, equality is impossible at k = 2. Indeed the two masses are opposite, the g values coincide, and so do the h values by orthogonality. Centering forces h zero at the remaining point. Thus one may charge ⅔ of k plus the test, or ¾ of k when k ≠ 3. A minimum table has only powers of two as nonzero cell sizes, by repeated restriction. In the nonminimum case use the 5/4 gap.
2. With both weighted directions independent of order at least b and B(g,g) = B(g,h) = 0, the excess is at least 5·2ᵇ/4 (`isotropic_pair`). A nonzero self-test of h costs at least half the minimum 2ᵇ. If it vanishes too, each of g,h,g+h,g−h has weight after multiplication by f bounded by the excess. Their weights sum to a multiple of three, so they cannot all be minimum.
3. Suppose first that g loses order m+1 on splitting. Every test B(g,h) for h of that same order after weighting vanishes. Indeed, multiplying f·h by either affine representative of the pieces of g still gives order m, and the result vanishes on an entire branch. Thus its projection is zero by alternation. A single such g gives two units of excess. If two directions exist at this level, step 2 gives 5/2 units. These suffice since the level losing cancellation is proper.
4. Suppose instead that g loses order m. On each branch B(g,h) has constant signed mass for every weighted h of order at least m, by the same multiplication argument. The restricted g is live and costs at least one unit there, by its self-test or its weight. A second independent direction on the branch raises this to at least 5/4. For a nonzero self-test subtract a multiple of g from h to obtain orthogonality, then use step 1 or count the two nonzero self-tests separately. For a zero self-test use step 2 or the mixed test, which requires at least three points per cell. If the second direction becomes dependent on one branch, adjust it to vanish there. It now has one more relative order on the other branch and raises that branch's bound to 3/2.
5. In step 4, if a direction h has order m+1 after weighting, B(g,h) vanishes. A zero self-test of h costs two units. Otherwise its self-test is active everywhere, so step 1 or the two-test count gives at least 7/4 units on each branch. If there are two such directions, g itself also has that order and step 3 applies.

The formal treatment of the overlapping case is in `SplitDirections`, `SplitCosts` and `ExceptionalOrders`. The filtered inequality and its application are the synthesis here. The argument does not require enumeration of small supports, a classification of cubic polynomials or a conjecture on computational hardness.

## Exact weights at fixed rank

Keep n and the row rank r fixed, and vary the system and target. Let M = 2^max(n − 2r, 0). For positive rank the first three distinct **positive** numbers of solutions are

| Level | Weight | Existence |
| --- | --- | --- |
| First | M | r ≤ n |
| Second | S = ⌈5M/4⌉ | r < n |
| Third | max(S + 1, ⌈21M/16⌉) | r + 2 ≤ n |

At rank zero the only positive weight is 2ⁿ. See `first_two_weights`, `third_weight`, `RankWeight.nontrivial`, `RankWeight.third_possible` and `RankWeight.no_rows`. Here `RankWeight` requires `LinearIndependent` rows. All the extrema refer to arbitrary systems on the Boolean cube, without additional constraints on where rows originate.

**Constructions.** A zero sum on a pair fixes both bits. For n ≥ 2r, put zero-pairs on r − 1 rows. Use one more pair for the minimum. When n − 2r is at least two, use a four-bit zero sum on the last row for S, leaving all other bits free. With at least four spare bits, a six-bit sum of one attains the third level. With fewer spare bits the unscaled counts are as follows.

| n − 2r | Second | Third, when available |
| --- | --- | --- |
| ≤ 0 | 2 by a two-bit sum of one | 3 by a three-bit sum of one |
| 1 | 3 by a three-bit sum of one | 4 by pinning a single bit and leaving two free |
| 2 | 5 by a four-bit zero sum | 6 by a four-bit sum of two |
| 3 | 10 by a four-bit zero sum and one free bit | 11 by a five-bit zero sum |

Use single pins and zero-pairs for any remaining positions that must be fixed. To see the upper limit on the number of levels at small nullity, take a bit separating two solutions. Its row is independent of the existing rows, so conditioning on it gives two systems of rank r + 1. Induction gives at most 2^(n − r) solutions (`system_capacity`).

**All intermediate weights.** For n = 2r + m and r positive, a weight strictly between M and 3M/2 is attainable exactly when it is a single k-bit residue count multiplied by 2^(m + 2 − k), for some 4 ≤ k ≤ m + 2. Necessity follows from the classification. The zero-pair construction gives sufficiency. See `RankWeight.thin_iff`.

**Optimal compilation.** For an arbitrary ternary Boolean indicator of degree d, if M = 2^(n − d) ≤ w < 3M/2, then the smallest number of ternary affine equations on the original bits defining its support is exactly ⌈d/2⌉. A full row rank system of that size exists (`Indicator.affine_system_iff`, `Indicator.optimal_rank`). Each equation costs at most two degrees, giving the lower bound. Conversely, after orienting copies, the equation x + y + t = 0 on Boolean bits forces x = y = t. This checks two extra copies per row, or pins two bits by setting t = 0. Check the latent sum on one representative per block. In particular every second-weight form for d = 2r is realizable by a rank r system (`Indicator.system_second_iff` and `Indicator.optimal_rank`).

## Local interpolation

Suppose n = d + m, the polynomial degree is at most d and w < 3·2ᵐ/2. A nonzero degree-d coefficient is given, on the monomial complementary to a pivot Y. **Over any field the following readings suffice to reconstruct the entire function.**

| Coefficients to read | Maximum number |
| --- | ---: |
| The given top coefficient and all single exchanges | 1 + md |
| Additional top coefficients chosen from the first readings | max(d−1, 0) |
| The monomials obtained by dropping one variable from the given monomial | d |

For ternary Boolean indicators a single satisfying assignment can replace the last line. See `DegreeLE.interpolate`, `Indicator.interpolate`, `Indicator.anchored_iff`, `Selects.sample_bound` and `Selects.top_bound`. The bound assumes coefficient access and a known pivot. Finding the pivot and certifying the support promise are separate problems.

### Why the leading coefficients describe the affine span

For the parity-twisted table F let Z(T) be its sum on the cell where all bits in T vanish. This is the ordinary coefficient on the complementary monomial times the sign of that monomial. Make a matrix H with rows indexed by (m−1)-sets S and entries H[S,i] = Z(S ∪ {i}). Entries with i in S vanish. Equivalently these are the first partial derivatives of the homogeneous polynomial with coefficients Z(T) on the m-sets, written as columns. This type of derivative matrix occurs in [Carlini's work on essential variables](https://arxiv.org/abs/math/0507531).

* Two signed tables of order at least m whose union has size less than 3·2ᵐ/2 are proportional when the first is nonzero. Cancel a pivot by a scalar multiple. The remainder has zero sum on every pivot cell. Its hits lie in nonsingleton cells of the union, with fewer than 2ᵐ points available. This proves the needed case of the [generalized Hamming weight bound](https://arxiv.org/abs/1706.02114) directly (`Vanishes.projective`).
* H b = 0 holds exactly when multiplying F by the linear form b·x preserves order m. By proportionality this says b·x is constant on the support. Thus the leading layer gives the direction of the whole affine span (`Vanishes.leading_kernel`). For ternary indicators in range, the support is the intersection of this span with the cube by the affine system theorem. Any witness supplies every offset. Even a common nonzero rescaling of the leading coefficients has no effect (`Indicator.eq_of_leading`).

### Why a small part of this matrix suffices

Write A = Z(Y). The affine predictions gᵢ on the pivot cube have slopes βᵢₐ = H[Y ∖ {a},i] / A and offsets 1 − Z(Y ∪ {i}) / A. For any row S, the sum on its zero cell of the residual F(x)(xᵢ − gᵢ(x)) is

    Rᵢ(S) = ∑ over a in Y of H[S,a] βᵢₐ − H[S,i].

Select i outside Y and distinct a,b in Y such that 2βᵢₐβᵢᵦ is nonzero. Take S = (Y ∖ {a,b}) ∪ {i}. Then Rᵢ(S) = 2Aβᵢₐβᵢᵦ. If no such choice exists, every residual vanishes. Indeed an active bit would give a nonzero diagonal covariance supported on fewer than half of the 2ᵐ cells. Its order must be exactly m−2. A detecting (m−2)-set gives precisely such a pair (`SmallPivot.detect`, `Pivot.pair_response`, `SmallPivot.active_iff`).

Only d−1 further top readings can be needed to complete row S. The ratio λⱼ = Rⱼ(S) / Rᵢ(S) is valid on every witness because all residual tables are proportional. Check all equations

    xⱼ = gⱼ(y) + λⱼ (xᵢ − gᵢ(y)),     y = x restricted to Y.

If any equation fails, return zero. Otherwise the signed value is the alternating pivot mass times gᵢ(y) for xᵢ = 1 or 1 − gᵢ(y) for xᵢ = 0. Undo the parity sign. With no active bit, use just the predictions and the pivot mass. See `SmallPivot.ratio_rule`, `Pivot.reconstruct` and `Selects.reads`.

With a ternary Boolean indicator and witness z, change every affine prediction's intercept so its value at z is zⱼ. Then the equations alone decide membership. Their consistency gives every linear equation in the kernel of H, since the m basic rows and the selected row have the full kernel (`Sufficient.kernel_iff`). In `interpolate.py`, `Chart.ternary_code()` converts the resulting affine coordinates into inputs for the weighted counter. The description follows by orienting the two auxiliary blocks. In the independent coordinates (y,u) their directions are u and −βᵤ·y − u. The Python conversion is checked by enumeration.

**A failed shortcut.** The supports {0, 31, 35, 61, 62} and {0, 19, 47, 61, 62} on six bits both have degree four over the ternary field. They share the witness 0 and the nonzero top monomial of mask 60. Every coefficient within Hamming distance two of this monomial agrees. The different grouping of the auxiliary copies is visible to a double exchange.

## Exact query costs at minimum

Let the unknown function be a Boolean indicator over the ternary field. In addition to degree at most d and weight exactly 2ᵐ, supply the empty witness and the pivot Y of size m, with normalized signed mass one. Write n = m + d. Assume m ≥ 1 and d ≥ 2. Choose any bit j outside Y. Computation between queries is unrestricted.

| Access | Desired answer | Optimal worst-case queries |
| --- | --- | ---: |
| Degree-d coefficient of a specified monomial | Entire function, deterministic | m(d−1) |
| Membership at a specified bit string | Count of witnesses with j set, deterministic | 2^(d−2) |
| Same membership oracle | Same count, success at least 2/3 on each input | ⌈2^(d−2)/3⌉ |

The last row concerns a uniform finite random seed and a worst-case depth bound. Six equally likely choices suffice. The membership costs also apply to exact weighted counting when only j has nonuniform odds, fixed at two to one. The total is then 2ᵐ plus the requested count.

See `Hidden.leading_queries_iff`, `Hidden.exact_queries_iff`, `Hidden.randomized_queries_iff`, `Hidden.randomized_marginal_queries` and `Hidden.tilted_queries_iff`. The two oracles charge different operations. Coefficient access can itself be expensive. The results are decision-tree bounds and leave open what a program inspecting a succinct representation can do.

**Proof for coefficients.** Every pivot assignment has one extension. Each outside bit is pinned to zero or copies a pivot bit. Single exchanges read those choices. Skip one outside column entirely because parity determines its value on every extension. Conversely run any exact procedure on the instance with all outside bits pinned to zero. If two outside positions have gone untested for some pivot bit, make them both copy that bit. This still has minimum weight. Only the two corresponding single exchanges can see the change. Thus at least d−1 exchanges per pivot bit must be tested, even adaptively.

**Proof for membership.** Consider the unique witness extending the all-ones assignment on Y. Its outside bits form an even subset. It sets j exactly when half the witnesses set j, and otherwise no witness sets j. Split the even subsets into two equal pools by bit j. Testing one whole pool of size N = 2^(d−2) suffices. For bounded error, cover each pool by three blocks of size at most ⌈N/3⌉. Query one uniformly random block. On a hit give its pool, otherwise guess the opposite pool. At least four of the six choices succeed.

For the lower bound, fix one pivot bit a and let an unknown even subset of outside positions all copy a. Every other outside bit is zero. When a is off all answers are independent of this subset. When a is on, a query can detect just one of the 2N candidates. Along the transcript with all such detections suppressed, k queries can separate at most k candidates. A single answer on the rest gives at most N + k successes overall. Averaging over the random coins preserves this bound. This uses the standard indistinguishability method from [exact query learning](https://homepages.math.uic.edu/~lreyzin/papers/angluin88.pdf). The minimum-weight promise permits both the matching hard family and the opposite-witness algorithm.

## Weighted counting and conditioning

Here is a concrete use of the inverse theorem. For any ternary indicator with M ≤ w < 3M/2, **one copy map and one three-entry table suffice for every assignment of independent biases and every partial observation**. The map is independent of the biases. `Indicator.small_code` gives its existence. A minimum support uses an empty check with target zero.

### Composition

A literal map D reads labels and complements some of them. A weight pair on each physical bit assigns mass to its two choices. Multiply the pairs for all occurrences of each label, exchanging their entries for inverted occurrences. The resulting label weights v satisfy mass(w, D(z)) = mass(v, z). Composing maps composes the weight transformations in the opposite order (`CopyMap.out_comp`, `CopyMap.pull`, `CopyMap.collect_comp`). Transporting a partition sum requires injectivity on the allowed family. Without it a witness could be counted more than once. Odd multiplicity is sufficient for injectivity and also transports the sign used for degree.

The general counting law works for check columns cⱼ in **any commutative additive monoid** and weights in **any commutative semiring**. In the monoid algebra multiply

    ∏ over j in U of (vⱼ(0) [0] + vⱼ(1) [cⱼ]),     [a] [b] = [a+b].

The coefficient of [a] is the sum of product weights on the fibre with check sum a. Multiply by vⱼ(0) for every pinned label outside U. Disjoint blocks compose by multiplication. See `enumerator_expand`, `enumerator_union`, `enumerator_coeff` and `partition_fibre`. Multiple simultaneous additive checks can use a product monoid. The table then has as many entries as the number of states, which can be exponential in the number of checks.

### Evidence and queries

An observed bit fixes its entire block. Inconsistent copies give no solutions. Delete the exposed labels and subtract the columns of the exposed ones from the target (`Encodes.condition_fibre`, `Encodes.condition_slice`). This keeps the physical coordinates and turns fixed wires into pins. Equivalently zero the excluded entries in the physical weight pairs before collection (`partition_clamp`). Both methods allow deterministic priors.

For a finite abelian group, start with unit mass at zero. Each step sends the table t to

    t′(a) = vⱼ(0) t(a) + vⱼ(1) t(a − cⱼ).

For the ternary check, `Triple.run` materializes the three entries after each step. `Encodes.run_condition` proves that this computes the full observed sum in any order listing each label once. Set the physical pairs to (1 − pᵢ, pᵢ). `Encodes.conditional_eq` gives the probability of a pattern conditional on membership, returning `none` for zero conditioning mass. The algebraic identity holds over any field. Its probability interpretation takes pᵢ in [0,1] over the rationals or reals.

For all single-bit marginals, store the prefix tables and sweep a suffix table back. At each label, combine the two sides at targets a and a − cⱼ to obtain the masses for zero and one. Exchange them as needed at the physical occurrences. No local factor is divided out (`omitted_coeff`, `Encodes.active_query`, `Encodes.pinned_query`). Given n wires, u labels and a cyclic group of order q, this costs O(n + uq) arithmetic operations and O(n + uq) storage including the output. For the total alone, the table uses O(q) workspace after collection. These are counts of operations. The cost of exact arithmetic grows with the sizes of intermediate values.

### Python example

`witness.py` implements these algorithms. Each pair (j, b) reads label j XOR b. A wire (None, b) is pinned to b. In the following code the first checked bit occurs three times, twice inverted. The check has five solutions, three with the first bit set.

```python
from fractions import Fraction
from witness import Code

code = Code(((0, 0), (0, 1), (0, 1), (1, 1), (2, 0), (3, 0), (None, 1)),
            (1, 1, 1, 1), 0)
assert code.total() == 5
assert code.condition({0: 0, 1: 0}) is None
assert code.posterior([Fraction(1, 2)]*7)[0] == Fraction(3, 5)
```

This uses familiar [algebraic model counting](https://arxiv.org/abs/1211.4475) and [sum-product](https://www.mit.edu/~6.454/www_fall_2002/lizhong/factorgraph.pdf) methods. See also [Darwiche on simultaneous queries](https://arxiv.org/abs/1301.3847). The structural result explains why *every* indicator in the specified interval admits such a small calculation. It does not by itself provide the representation from an arbitrary succinct input.

## Exact weighted counting at minimum support

At minimum the projection onto the m pivot bits is a bijection. Its inverse has affine coordinates. Conversely, every affine section gives a realizable minimum support (`Realizable.full_iff`). In characteristic different from two every such Boolean coordinate is constant or a possibly inverted input bit. Grouping unary weights by these labels and multiplying the sums evaluates the exact weighted mass. In characteristic two even an explicitly given linear section can encode a hard counting problem.

**Promise and access.** Given a binary linear code by its systematic encoder, consider the Boolean indicator of membership over the binary field. For r input bits and n outputs it has exactly 2ʳ witnesses and degree exactly n−r. The input positions give a pivot, and the zero witness is supplied. Under independent unbiased physical bits the probability is 2ʳ⁻ⁿ. With deterministic common bias zero or one it takes one membership check.

**Theorem.** Fix any rational probability b/(a+b) strictly between zero and one other than one half. Use positive coprime integers a,b. One exact probability of membership under this same bias at every output suffices to recover the number of independent sets of a graph. This holds even with every output the XOR of at most three input bits, no constant columns, no repeats and no complementary columns. The reduction concerns exact arithmetic. It gives no approximation lower bound.

For v vertices and e edges take k = ⌊v/2⌋+1. Use one switch s and a message bit xᵢ per vertex. Output s and the pair xᵢ, s+xᵢ per vertex, with binary addition. Make k copies of the following list of tests.

* Include two tests equal to s.
* For every edge ij include the three pairwise differences of s, xᵢ, xⱼ.

Replace **each occurrence** of a test t by two output bits u and u+t, with a different free u each time. This removes repeated columns. For H = k(2+3e), there are r = v+1+H inputs and n = 2v+1+2H outputs. Only loopless edges are needed.

Multiply the probability by (a+b)ⁿ to get an integer W. Summing out u contributes B = a²+b² for t = 0 and C = 2ab otherwise. Every triangle has a factor B. After removing that factor it contributes B² for a monochromatic triangle and C² for a mixed triangle. The two switch tests make every switch-off contribution divisible by B² in each repetition. When s = 1 the configurations with no monochromatic triangle are exactly the independent sets. Each vertex pair then contributes ab. With I the number of independent sets we get

    W / B^(ek) ≡ b (ab)^v C^(2(e+1)k) I  (mod B^(2k)).

Let P = B when B is odd and P = B/2 otherwise. In the even case both a and b are odd, so B is two modulo four. Thus P is odd, exceeds one and is coprime to 2ab. Reduce modulo P^(2k) and cancel the known multiplier by a modular inverse. The remainder is I itself because I ≤ 2ᵛ < P^(2k).

**Formal scope.** `Binary.Edges.minimum`, `separation`, `isolate`, `size_bound` and `recover` check the support, degree, pivot, column properties, integer identity, numerator bound and exact decoder. The polynomial-time and hardness conclusions use ordinary bit complexity outside Lean. The layout has O((v+1)(e+1)) positions, with at most three indices per output. W ≤ (a+b)ⁿ and all powers used in decoding have polynomial bit length. Integer division and the extended Euclidean algorithm suffice. The complements of independent sets are vertex covers, whose counting problem is #P-complete even on bipartite graphs by [Provan and Ball](https://doi.org/10.1137/0212053).

Fixed-activity weight enumerator hardness for binary linear codes is established in [Dyer, Goldberg and Jerrum, Lemma 10](https://arxiv.org/abs/0704.3683) using graph incidence matrices. The construction here gives a direct one-answer extraction and verifies the additional promises in the language of minimum supports. The zero word always witnesses feasibility. The counting reduction leaves P versus NP open.

## Sharp state bounds for inference

Let A be the support of a degree-at-most-d function over K, with n = d + m and |A| < 3·2ᵐ/2. Allow any nonzero values on A. The problem is to sum independent unary weights over A. The weight arithmetic can take place in **any commutative semiring**, independently of K.

**Theorem.** In characteristic three, a running sum modulo three suffices. In characteristic zero or at least five, a running sum modulo five suffices. Both bounds are optimal among additive codes. See `Realizable.three`, `Realizable.five`, `three_sharp` and `five_sharp`.

An `AdditiveCode` retains at most m+1 physical bits as inputs in these constructions. Each output column is a constant, an input, or a bit determined by the final state, with optional inversion. The state starts at zero and accumulates the label of each input set to one. The final state either rejects or supplies the extra bit. In a valid description the retained values are exactly the projections of the witnesses, and decoding gives the original witness. This also handles the empty family and a full input cube.

The key simplification is a change of **support** field. At a central level ℓ of k ≤ 8 bits the difference between the count and ℓ lies between −4 and 4. Its being zero is detected exactly modulo five. In characteristic three the sign of the nonzero difference supplies the possible extra bit. Pins and literal copies are grouped *before* running the sum. Under this convention a code with q states needs O(n + q(m+1)) semiring operations to evaluate one partition function. For each input use the two-term transition above. The final answer weights every accepting coefficient by the product of the pin factors and the factors reading its extra bit (`AdditiveCode.Describes.correct`). The whole code is independent of evidence, which can be handled by setting incompatible unary weights to zero. This is a result for a supplied description. The local coefficient method also recovers a description under the access assumptions above.

**Sharpness.** On 2k bits take the affine polynomial |x|−k. For k=2 in characteristic three the support has size 10. For k=4 in characteristic zero or at least five the support has size 186. In both cases the support is larger than half the cube, so all physical positions must be retained by any additive code. Across *every* balanced cut select one left assignment of weight i and one right assignment of weight k−i for each i = 0,…,k. The resulting submatrix of membership is all ones off the diagonal and zero on it. It has rank k+1 over the rationals. A computation that combines the two sides by a sum of r products of separate functions gives rank at most r, and a code with r states does this by conditioning on the partial sum. This is the standard matrix obstruction used in [tensor trains](https://doi.org/10.1137/090752286). It applies to each cut independently.

**Interior biases.** Pick two distinct probabilities pᵢ,qᵢ at each coordinate. Index a table of membership probabilities by the set of coordinates using qᵢ instead of pᵢ. Across *every* cut the possible sizes of sums of products over the field are unchanged from those of the original truth table (`FactorsAcross.iff_bias`). The local matrices with rows (1−pᵢ,pᵢ) and (1−qᵢ,qᵢ) act independently. Their determinants are qᵢ−pᵢ. Both the transform and its inverse send a product across a cut to another such product. The inverse may use signed coefficients. This proves sharpness even if each probability is selected from {1/3,2/3}. It gives no such conclusion for a single fixed bias, approximation, or unrestricted circuits.

The state count concerns the computation **after collecting copies**. A prescribed order on raw physical variables can split many copy classes across the same cut.

## Extension classes and the optimal physical order

What does a computation have to remember if it receives physical wires separately? For a cut into positions U and V, say the table has width at most r there if it is a sum of r terms Lᵢ(x on U) Rᵢ(x on V) over a field. This is the matrix rank test. `LinearWidth` asks for a linear order with this bound at every prefix. The factorizations at different cuts are allowed to differ. For the families below the same bound counts live states of an ordered deterministic computation. A dead state for a rejected prefix is excluded.

### A complete statistic at any cut

Consider any set of messages Z and any encoder. A `BlockKey` assigns a key to each message. Splice the left part of one encoded message to the right part of another. The result belongs to the code **if and only if their keys agree**.

For each realized key, all its left parts combine with all its right parts. Different keys have disjoint sets of left parts and disjoint sets of right parts. Thus membership is a sum of one product per key. One witness per key also selects an identity submatrix. The number of realized keys is exactly the rank over *any* field (`BlockKey.iff`). In particular, two feasible prefixes have the same possible suffixes exactly when their keys agree. Reading the next bit restricts the available suffixes, so the state update is well-defined. The same rank holds for the two-bias table, by `BlockKey.bias_iff`.

This is classical rectangularity. See [Sidorenko, Martin and Honary](https://doi.org/10.1109/18.749021) for nonlinear block codes, [Dyer and Richerby](https://eprints.whiterose.ac.uk/id/eprint/76432/) for counting constraints, and [Kashyap](https://arxiv.org/abs/0705.1384) for linear code trellis complexity and pathwidth. The following explicit calculation uses check values in a cancellative commutative monoid, with the input alphabet restricted to bits.

Let the message z be the subset of active labels whose value is one. Require ∑ⱼ∈z cⱼ = a. Every active label has at least one physical copy. Allow pins, arbitrarily many copies and arbitrary inversions. Let T and S be the labels visible on the left and right of the cut. The complete key is

    (z ∩ T ∩ S,  ∑ j ∈ z ∩ T, cⱼ).

The shared bits have to agree. Once they do, the left message supplies the bits on T and the right message supplies all other bits. Cancellation makes the new total equal a exactly when the two original partial sums on T agree. See `gluing` and `CopyMap.Covers.blocks`.

One can calculate every cut rank from three subset-sum distributions. Partition active labels into left only L, shared W and right only R. Let Nₓ(t) count subsets of X of sum t. For a finite group the exact formula is

    ∑ t, N_W(t) · |{u : N_L(u) > 0 and N_R(a−t−u) > 0}|.

For a group of q elements this costs O(qm + q²) arithmetic operations after forming the three lists, with m active labels. The statement in `width_formula` uses compatible sums, so it works without subtraction. A full input cube has exactly 2^|W| classes. For a ternary equation, if R contains at least two checked labels the width is 2^|W| times the smaller of 3 and 1 + the number of checked labels in L. See `ternaryWidth.full_right`.

### Exact optimum

Suppose there is one ternary check on k ≥ 4 labels. Let b count **checked** labels with at least two physical occurrences. The best possible maximum cut rank is

| b | 0–2 | 3–4 | ≥5 |
| --- | ---: | ---: | ---: |
| Optimum | 3 | 4 | 6 |

The result allows arbitrary repetition. In the ternary indicator stability theorem the copy multiplicities are odd. At minimum weight the optimum is one if no active label repeats and two otherwise. These conclusions apply unchanged to all pairs of distinct local biases. See `CopyMap.Covers.width_iff`, `cube_width_iff`, `LinearWidth.iff_bias` and `Indicator.physical_width`.

* **Upper bound.** Keep each label together. Put pins and unchecked blocks first. Put half the repeated checked blocks on each side of the singly occurring checked blocks. A cut splits at most one label. If that is an unchecked block the left has seen no check. For a split checked block there are two values of that label and at most three private sums. For b ≤ 4 one side has at most one other checked block, giving at most four live states. For b ≤ 2 one side has no other checked block. Between blocks there are at most three states.
* **Lower bound.** At the first cut with two checked labels visible, at least two others are still unseen. Hence three sums are necessary. If b ≥ 2t+1 for t = 1 or 2, stop just after the first occurrence of the (t+1)st distinct repeated checked label. This new label is shared, and there are at least t other checked labels visible on each side. In the t = 1 case one side has at least two others because k ≥ 4. Reserve the shared bit. One can assign t of the remaining checked labels to one side and two different ones to the other, since together the two sides contain at least t+2 other labels. Forgetting observations while maintaining coverage cannot raise the width (`width_mono`). The coarser cut therefore certifies at least 2(t+1) states. This argument permits arbitrary interleaving.

**A sharp separation already at second weight.** Take m+2 labels, check five for sum one modulo three, and make three physical copies of each. On n = 3(m+2) wires the indicator has degree at most n−m and weight 5·2ᵐ/4. The optimum is six. With one occurrence of every label on the left and the others on the right, every witness needs its own state. The cut rank is exactly 5·2ᵐ/4 even after independent two-bias queries. See `Triplicate.second`, `Triplicate.best`, `Triplicate.split` and `Triplicate.split_bias`. This is a lower bound for a specified interface. The good order computes the same function cheaply.

## Polynomial degree from observations

What makes a constrained witness space easy to recognize? Fix an arbitrary field K, a finite state set X and any family V of readings X → K. The readings can be redundant. They can also identify distinct states. A function has observation degree at most d if it belongs to the span of products of at most d readings, allowing repetitions. Constants have cost zero. For Boolean readings this is the least degree of an extension to the whole Boolean cube on the readings (`Observation.power_bits`). Two states that look identical but have different answers prevent any finite degree.

Three basic rules give a way to transfer lower bounds between representations.

* Substituting readings of cost at most e multiplies the degree bound by e (`pullback`). This degree is the least increasing family of linear spaces containing the constants and readings at levels zero and one and respecting multiplication (`least`).
* A signed table µ proves a lower bound d if it annihilates all products of fewer than d readings but pairs nontrivially with the target. For a nonzero target of finite degree there is always a certificate at its exact degree (`exact_iff`). For a product of nonzero targets on independent state sets, if each reading is local to one component, the degrees **add exactly**. Multiply the certificates. Each cheaper product uses too few readings in at least one component, so the pairing vanishes (`Exact.tensor_exact`). A joint reading can invalidate this conclusion.
* If an indicator is defined by equations qᵢ = 0, each of observation degree at most eᵢ and taking at most bᵢ distinct nonzero values, the degree is at most ∑ bᵢ eᵢ (`equations`). Multiply 1 − qᵢ/a over the possible nonzero values a. This generalizes the step used for ternary systems and works over infinite fields as well.

These are standard polynomial and duality arguments. The observation formulation keeps the hypotheses on access explicit. In particular a lower bound obtained this way concerns the specified readings and equation representation.

### An origin and one Hamming layer

Suppose the observed Boolean patterns consist of the origin and all k-sets of n positions, 0 < k ≤ n. A simple example is the empty set and all triples in the six positions of the conference calculation above. The indicator of the origin has exact observation degree

    min(n − k + 1, r),    r = least positive i with C(k,i) ≠ 0 in K.

In characteristic zero r = 1. In prime characteristic p it is the full p-part of k, including r = 1 when p does not divide k. Consequently the triples over the ternary field require degree three. This is the origin case of the single-layer closure theorem of [Srinivasan and Venkitesh, Theorem 1.5](https://arxiv.org/abs/2111.05445). See `FullLayer.origin_power`, `FullLayer.characteristic` and `FullLayer.characteristic_zero`.

For the upper bounds either test absence from a fixed set of n − k + 1 positions, or subtract the elementary symmetric polynomial of degree r divided by C(k,r) from one. The lower bound has a useful local form. Write d for the minimum. For **every** A of size k + d − 1 and every polynomial h of degree less than d,

    h(∅) = ∑ h(T)    over all k-sets T in A.

Indeed, the signed difference of these two sides vanishes on all zero-cell tests on fewer than d positions. Avoiding such positions leaves k + t available positions for some 0 ≤ t < d. Vandermonde's identity gives C(k+t,k) = 1 in K. Consequently any low-degree h nonzero at the origin must be nonzero on at least one k-set inside **each** A. Use `InitialZeros.certificate`, `InitialZeros.recover` and `InitialZeros.hits`.

## Polynomial closure of arbitrary unions of Hamming layers

An application to [Srinivasan and Venkitesh, Question 1.4](https://arxiv.org/abs/2111.05445). Let E be any set of weights from 0 to n. Suppose all we know about a degree-at-most-d polynomial on the Boolean cube is that it vanishes on the layers in E. On which other layers is zero forced? The union of the forced layers is the **degree-d Zariski closure** of the original set, taken inside the Boolean cube.

The following criterion works over every field of prime characteristic p. It uses binomial coefficients modulo p and linear systems with at most (n + 1)² rows and columns each. It allows arbitrary layers including both boundary regions and arbitrary n, d. The field can be infinite. The statement concerns the closure of a symmetric input set under **all** degree-bounded polynomials.

### The test

For a target weight j outside E, try each integer s between 0 and min(d, j, n − j), inclusive. Set N = n − 2s, D = d − s and J = j − s. Keep the weights i between 0 and N with i + s in E. Call this set H.

Build a box of counts for N bits by the following rule. Begin at weight w = 1.

1. With t bits remaining set m = max(0, ⌊(t + 1)/p⌋ − 1), a = min(t, p − 1), b = t − a − pm.
2. Append two slots with capacities a and b, both of weight w. Each slot ranges from zero to its capacity, inclusive.
3. If m is positive continue with t = m and w multiplied by p. Otherwise stop.

Index both rows y and columns r by vectors of slot values. Write W(y) for the weighted sum of its entries. Use the entry

    B(y,r) = ∏ᵢ C(yᵢ,rᵢ)   in the prime field.

Restrict to columns with W(r) ≤ D and rows with W(y) in H ∪ {J}. Ask whether a combination of the columns equals 1 on all rows of weight J and 0 on all rows of weights in H.

**The layer j is outside the closure if and only if at least one of these systems is consistent.** The same arithmetic prescription gives a combinatorial test using minors. Appending the required column must leave the largest size of a nonzero minor unchanged. A minor counts even minus odd perfect matchings modulo p when row y and column r have ∏ᵢ C(yᵢ,rᵢ) parallel edges. Elimination avoids enumerating the matchings.

The Lean definition is `LayerClosure.Witness`. Its equivalence to failure of pointwise closure is `closure_iff`. The bound on box size is `Grid.compress_bound`. The executable version is `closureWeights`, with correctness theorem `LayerClosure.correct`. All are available by importing `Mettapedia.Combinatorics.WitnessRigidity.ClosureAlgorithm`.

### Why the test works

**Exchange.** A separating polynomial need only be nonzero somewhere on the target layer. If it is constant there, scale the constant to 1. Otherwise two inputs on that layer differing by one exchange have different values. Take the difference of the restrictions 10 and 01 on those two positions. A surviving monomial loses at least one variable. The difference separates the shifted target in dimension n − 2 with degree at most d − 1. Conversely multiply a separator on the smaller cube by the difference of the two removed bits. This lifts it without imposing anything on the extreme layers. Iterating gives the range of s above (`exchange`, `delta_degree`, `descend`, `ascend`).

**Averaging.** We now have a prescribed value on each of several whole layers. For a block of u equal-weight bits average over inputs having a given count y inside the block, keeping every other coordinate fixed. This is possible whenever C(u,y) is nonzero for every y. A monomial using r of the bits becomes C(y,r)/C(u,r). The inverse construction for a count polynomial expands C(y,r) into the elementary symmetric polynomial of degree r. This uses no division by u!. The two operations preserve the existence of an interpolant with the given degree bound (`Regular.cube_interval`). In the presence of arbitrary additional factors this follows from `Transfer.prod`. Algebraically the two matrices R and P in a transfer preserve weights and degrees, the rows of R sum to one, and R times the source evaluation table equals the target table times P.

**A carry.** The block size 2p − 1 has all binomial coefficients nonzero modulo p. Lucas's theorem factors its binomial table. For y = y₀ + p y₁ and r = r₀ + p r₁ the entry is C(y₀,r₀) C(y₁,r₁), where the high digits are bits. The low digit ranges from 0 through p − 1, so it can also be represented by p − 1 equal-weight bits. This replaces p of the original bits by one of weight pw while retaining p − 1 ordinary bits. The degree cost wr and the layer weight wy are preserved exactly (`carry`, `carry_many`).

**Size.** When no further carry is possible at this scale, split the remaining bits into blocks of sizes a and b below p and average separately. At a nonterminal step a = p − 1 and b = (t + 1) mod p. Thus the number of grid points is at most (a + 1)(b + 1)(m + 1)² ≤ (t + 1)² by induction. At the terminal step (a + 1)(b + 1) ≤ (t + 1)². For each target there are at most n + 1 systems. Dense elimination uses O((n + 1)⁷) field operations per target, O((n + 1)⁸) for all targets by separate tests. These are arithmetic upper bounds for the procedure. Lean proves correctness and the matrix size bound. The operation count is an analysis of the algorithm.

**Base field.** A separator over an extension descends by applying a prime-field linear functional taking its nonzero value to 1. The functional passes through the expansion since Boolean monomials have values zero and one (`additive_degree`, `Separates.prime_field`).

### Two errors a symmetry argument can make

* Over the ternary field take n = 2, E = {0, 2}, j = 1. The polynomial x₁ − x₂ separates in degree one, but degree one cannot give 1 on the entire target layer while vanishing at both ends. This is why the test includes s > 0.
* Over the same field take n = 4, E = {3}, j = 0. No symmetric polynomial of degree two separates, since C(3,1) and C(3,2) both vanish. The polynomial (1 − x₁)(1 − x₂) separates. This is why the box can have more than one count of a given total weight. Adding weight 2 to E forces vanishing at 0 in degree two.

The single-layer and sufficiently large interior cases were proved in [Theorems 1.5 and 1.6 of the original paper](https://arxiv.org/abs/2111.05445). A [separate argument recorded on ProbXiv](https://probxiv.com/problems/on-vanishing-properties-of-polynomials-on-symmetric-sets-of-the-boolean-3) uses inclusion matrices for the interior case without a dimension threshold. The proof here uses exchange, normalized averaging and a base-p digit decomposition. The contribution proposed here is the resulting criterion and checked algorithm for unrestricted E. No claim of priority is needed for the proof, and the criterion does not assume the structured factorization from Conjecture 4.5.

### A rank criterion and explicit separating polynomials

There is a stronger form of the test. On the same box, compare the rank of the rows of weights in H with the rank after adjoining **all** rows of weight J. Use columns of cost at most D in both cases. The original j lies outside the closure exactly when some s gives a strict rank increase (`LayerClosure.closure_ranks`). A linear combination zero on H and nonzero on **one** row of weight J suffices. That conclusion requires a lift which preserves a particular nonzero value.

Here is a surjection from the Boolean cube to the box. It uses no averages.

1. For the a, b and m above, count the first a bits into r.
2. Process the next m groups of p bits in order. With T the number of ones in this group, output one high bit ⌊(r+T)/p⌋ and keep (r+T) mod p as the next r.
3. Return r and the count of the last b bits. Recurse on the high bits if m > 0.

Each step preserves total weight. For surjectivity work backwards. A prescribed remainder and high bit specify the sum r+T in [0,2p−1], which can always be split into parts in [0,p−1] and [0,p]. To see degree preservation, a basis term with new remainder index u and high bit exponent v in {0,1} pulls back by Lucas to C(r+T,u+pv). Vandermonde's identity expands this into products C(r,i)C(T,k) with i+k = u+pv. Reusing the same remainder is important. Independent arbitrary assignments to low bits with a given sum would carry additional information. See `Factor.carry_run`, `Grid.factor` and `Factor.detect`. Averaging is still used for the opposite direction of the closure criterion.

For each s, order columns by cost and eliminate on the rows in H once. Reduce every remaining row up to its first new pivot. Its cost is the first degree cutoff at which that row escapes the span. Set the new coefficient to one, other free coefficients to zero and solve backwards for earlier pivots. Compose with the surjection and multiply by the s differences x₁ − x₂, x₃ − x₄, and so on. The smallest total cost over s gives a **minimum-degree separator on the original bits**. One elimination per s now gives all targets and degrees in O((n + 1)⁷) dense field operations, excluding the time to write expanded truth tables.

`layer_closure.py` implements this constructive method independently. From the tools directory run

```sh
python3 -B layer_closure.py 6 2 0 3 6 --show 1
```

This asks for the binary closure profile when E = {0,3,6}, with a witness for weight 1. The minimum degree there is two. The generated polynomial agrees with the parity of all six bits plus the second elementary symmetric function on the first five. This case is also discussed in the [counterexample to the structured-witness conjecture on ProbXiv](https://probxiv.com/problems/on-vanishing-properties-of-polynomials-on-symmetric-sets-of-the-boolean-2). The Python function `separators(n,p,layers)` returns one entry per weight. `None` means the weight belongs to the prescribed set. Each other entry gives a sample assignment, a list of grid coefficients, the number of exchange pairs and an evaluator.

## Sharp costs for observing every subfunction

Here the witnesses are outside assignments. The observable is the entire residual Boolean function on a distinguished block. Fix a binary AND/OR tree with c block leaves and n outside leaves. Each occurrence gets a fresh variable and either polarity. The weight counts the raw outside bits before negation. A band has the form k through k + w inclusive.

[The Nečiporuk block bound](https://opengoat.com/c/pnp/t/782a146ba5721e332e9f5c584f51e03604e2fa309eca9459f665410c782e2e7c) limits the number of distinct residual functions to 2^c + 1. Its general De Morgan version, including repeated variables, was already checked by OpenGoat. The following refines the read-once case, motivated by the [question on a single Hamming layer](https://opengoat.com/c/pnp/t/94c016da6823b2c43fc8e380c6be7226575ff205526282d368a67885adbc6888). The tree here is encoded directly with products of assignment spaces. The Lean results use this model independently of the hub's formula library.

**Sharp band theorem** (`DeMorgan.sharp_band`). Some tree attains the full bound inside some band of width w if and only if

    c + 1 ≤ n,    c + 2 ≤ n + w,    5c ≤ 3n + 2w.

In particular for c ≥ 2 the minimum n for a single weight is ⌈5c/3⌉. For one block leaf it is 3. In the next table each variable occurs once, ~ means negation, and a through g are outside. Every row uses k = 2 and w = 0.

c | n | formula
--|---|--------
2 | 4 | (a ∨ (b ∧ x)) ∧ (~c ∨ (~d ∧ y))
3 | 5 | (a ∧ x) ∨ ((b ∨ y) ∧ ((c ∧ ~d) ∨ (~e ∧ z)))
4 | 7 | (a ∨ (~b ∧ x) ∨ (~c ∧ y)) ∧ ((d ∧ ~e) ∨ (~f ∧ z) ∨ (~g ∧ w))

The last formula uses w as a variable name. AND composes full examples because each component can be set to neutral when omitted. Adding triples to these rows gives all block sizes at least two. Allowing one more weight lets us add a block leaf x at the price of just one outside leaf a via AND with (a ∨ x). A three-outside example on two block leaves starts this construction for bands of width at least one. `BandExamples` checks the base cases by kernel reduction. `BandProducts` and `SharpBand` prove the composition laws and include the degenerate cases.

**Why full observations cost extra.** Label a live (nonconstant) restriction by the nonempty set of block leaves surviving simplification. At a gate with absorber a and neutral bit e, a live output determines both child codes. A missing child has code e. A live child can be read off by setting all the other child's block literals to e. Testing all block literals at either common value detects constants. `Formula.eval_iff` proves that two assignments yield the same Boolean function exactly when their codes agree.

For each of the two costs, number of ones or number of zeros, take a minimum within each fiber. Write L for the two componentwise maxima of these costs over live codes, and N(b) for the two costs of producing constant b. Let A be the sum of L's entries and U(b) the sum of the componentwise maximum of L and N(b). The two minima may use different witnesses. For a live output, costs add across its uniquely determined pair of children. To force e the two costs also add. To force a take the cheaper of the two ways of forcing one child to a. With two block-containing children the parent L is the componentwise maximum of

    L₁ + L₂,    L₁ + N₂(e),    N₁(e) + L₂.

Every subtree of a full tree attains every live code. In such a subtree with c positive and b attainable, put Q = n + 2U(b) − 5c and D = U(b) − A. The simultaneous induction in `Diagram.balance` proves Q ≥ 0, Q ≥ D − 1 and, when both constants occur and D > 0, Q ≥ D + 1. It also proves n + 2A ≥ 5c − 2 when c ≥ 2.

* With one block leaf, allowing a constant as well as a live outcome gives U ≥ 2. At each extreme assignment one of the two outcomes costs at least one. Each outside subtree on the path to the leaf contributes at least two to n + A. A single literal costs one bit and one unit of enabling cost, and a larger subtree has at least two bits. Each new attainable constant needs a gate on this path. Thus n + A ≥ 2 with one constant and ≥ 4 with both.
* At a branch both children must attain e. For b = e the parent U is at least the sum of the child U values, while A dominates both mixed sums A₁ + U₂ and U₁ + A₂. This gives the bound on n + 2A by adding the two mixed inequalities. If a is attainable one child also supplies a. Its stronger inequality cancels the slack of the other child unless its D is zero, in which case A already dominates U₁ + U₂.
* An outside guard increases n + A by at least two. For c ≥ 2 it restores n + 2A ≥ 5c.

Full coverage in a band implies U(b) ≤ n + w, proving the third inequality. The first is counting. With width zero the two extreme assignments are lost, ruling out n = c + 1 for c below two. For larger c the third inequality already gives the second at width zero.

`Diagram.fiber_iff` also proves that every fiber realizes every weight between its endpoints. A live or neutral fiber is a product. For an absorber it is a union of cylinders which intersect whenever both are nonempty. This gives a six-integer summary per tree for deciding full coverage in any prescribed band, with infinity allowed. `Diagram.band_iff` proves the threshold test and `Diagram.spread` bounds the distance between two full bands. When 5c = 3n + 2w, there is at most one possible band position in any fixed tree.

### Prescribing every branching gate

Keep the block leaves and suppress gates whose block leaves lie entirely on one side. The remaining ordered tree T has AND or OR on each internal node. Outside leaves are counted by **occurrence**, including repeated variables. The [question about mixing both kinds of gate](https://opengoat.com/c/pnp/t/a4363345cf7b36cc44f8d4c55368b329308159a9e3e0ef559d4f7ba7a0195acc) has a smallest example with neither sharing nor negation.

    (((a ∨ x) ∧ (b ∨ y)) ∧ c) ∨ (d ∧ z)

The induced tree is (x ∧ y) ∨ z. In increasing binary order of abcd from 0000 to 1111 the hexadecimal residuals, with bit x+2y+4z storing the corresponding value, are

    00 f0 88 f8   00 f0 aa fa   00 f0 cc fc   00 f0 ff ff

These are nine functions. Two branching gates require three block leaves, and nine functions require at least four outside variables.

**Exact minimum for each T.** Write c for the number of block leaves. Charge one for an edge changing gate type when the entire child subtree is monochromatic and has a gate. If there are no charges, charge one for the whole tree, including a one-leaf tree. Let q be the resulting number. Then the minimum is c+q (`BlockTree.optimum`). For c ≥ 2 every integer from 1 to ⌊c/2⌋ occurs as q (`BlockTree.spectrum`). The upper bound uses disjointness of charged subtrees, and attaching opposite-colored pairs attains it.

For a child below a parent of type b, require all live outcomes and the parent's neutral constant. Count extra occurrences by a fee. A leaf has fee zero. At a node of type a, sum the children's fees under a. If a differs from b, raise a zero sum to one. At the top also raise a zero sum to one. This recurrence is equivalent to the charge rule. The live outcomes already require both child demands. If a positive fee was paid, that child can also supply the absorber. Otherwise an extra outside literal supplies it when needed. The information bound forbids supplying all outcomes with only c occurrences. This proves both optimality and a construction with fresh outside variables. The lower bound survives any identification of outside variables, since freeing them can only increase the set of outcomes.

**Every sample spans.** At the minimum, select any one outside assignment per outcome. Whenever three vertices of a coordinate rectangle are present, add the fourth. This generates the whole outside cube. A rectangle has diagonals with the same unordered bit pair in every coordinate. As a result no proper system of affine constraints over any field can retain all the outcomes. In particular any identification of two outside occurrences, with either relative sign, loses at least one outcome. The same holds for fixing even one occurrence. See `Induces.completion`, `Induces.wires` and `Induces.span`. The last theorem allows sums of arbitrary one-bit readings into an abelian group.

The stronger induction (`Least.rigid`) requires all live outcomes and any chosen set of constants, minimizing occurrences for that demand. It also finds a live outcome with just one representative. A block-free sibling must be a single essential guard. Its neutral setting gives the entire smaller cube by induction and its other setting must occur at least once. At a fork, fix each child's unique representative in turn to generate two perpendicular slices. At most one child can be the sole supplier of a required absorber. Fill the other slice first and complete a rectangle to transfer the absorber witness to the desired slice. Two complete perpendicular slices generate their product.

**One extra occurrence can change the answer.** For (x ∧ y) ∨ (u ∧ v) the minimum is six outside occurrences. Five distinct variables cannot suffice at that minimum. Seven occurrences can use just five variables and give all 17 outcomes. Replace the last factor of the right pair by a test on its own two selectors.

    ((a ∨ x) ∧ (b ∨ y) ∧ c) ∨ ((d ∨ u) ∧ (e ∨ v) ∧ (¬d ∨ ¬e))

### How much sharing can extra occurrences buy?

Retain T and q from the preceding section. With budgets of n outside occurrences and m distinct outside variables, equality in the block bound requires

    n ≥ c+q,    m ≥ c+1,    n+m ≥ 2(c+q).

The third inequality is `Induces.exchange`. For each c ≥ 2 and 1 ≤ q ≤ ⌊c/2⌋ there is **one fixed branching tree** attaining all three bounds jointly, in the sense that every feasible pair of budgets works on it (`tradeoff`, `joint_region`). The sufficiency claim concerns this family. Necessity holds on every tree.

Take an OR of q AND-pairs and c−2q singletons. Give a singleton one selector. Use at least one pair of the first type and choose the type separately for every other pair.

| Two block leaves x,y | Outside occurrences | Distinct bits | Available outcomes |
|---|---:|---:|---|
| (a ∨ x) ∧ (b ∨ y) ∧ d | 3 | 3 | 0, x, y, x ∧ y, 1 |
| (a ∨ x) ∧ (b ∨ y) ∧ (¬a ∨ ¬b) | 4 | 2 | 0, x, y, x ∧ y |

Each exchange saves one distinct bit and costs one occurrence. One direct guard anywhere supplies the constant one for the whole formula.

**The rank behind the tradeoff.** Collapse each maximal subtree with no block leaves to one binary control, its output. Pick any set of outside rows hitting every outcome. On these rows the control vectors have affine dimension at least c+q over **every field** (`Controls.rank`). This can exceed the number of input variables, because a control may be a nonlinear function of several variables.

The same triangular certificate works in all fields. List row pairs and controls so that pair i agrees on all earlier controls and differs on control i. The matrix of differences has diagonal entries ±1 and zeros below the diagonal. Such a list of length c+q always exists.

* More than 2ᵏ distinct outcomes suffice for k+1 pairs. Pick a separating control, then recurse on the larger side (`many_probes`).
* At a fork test one child on all rows, then test the other on rows where the first child keeps all its block leaves alive. All controls in the first child are fixed there, and every live outcome and the required neutral outcome of the second remain available. Thus the two lengths add. If an absorber is required, test a child supplying it first. It supplies both constants and all live outcomes, so the first rule supplies an extra pair when the two fees vanish.
* On an edge with a new control, first consider its neutral slice. If a required constant cannot be seen in that slice, use the new control as the first test with a witness of that constant. The remaining probes fit inside the slice.

This is why counting distinct residual functions alone misses the extra cost. No two selected controls can be the same bit, even up to negation. With g control occurrences there are at most n−g compound ones. Thus the certificate length is at most g and at most m+n−g. Adding these inequalities gives the result. In Lean, `Wired` permits dependence among the m source bits and `Wire.sides` reduces the condition to one literal or a constant per occurrence.

### Which weights work?

For c ≥ 3 the same method gives an exact inverse theorem for the two prices. Suppose every code must have a witness costing at most P ones, and also a witness costing at most Q zeros. These witnesses can differ. `DeMorgan.thresholds_iff` says such a tree exists exactly in this region, where s = min(P,Q).

    n ≥ c+1,    2s ≥ c,    n+s ≥ 2c,
    n+P+Q+s ≥ 4c,    n+2P+2Q ≥ 5c.

This separates two quantifier orders. For the union of weights i through j take P = j and Q = n − i. If **each layer separately** must supply the entire family take P = i and Q = n − j. These statements follow from the interval property in `fixed_iff` and `every_iff`. Two consequences are

* A prescribed weight k works exactly if 3n ≥ 5c and its distance from the nearer endpoint of [0,n] is at least max(⌈c/2⌉,4c − 2n). For six block leaves and ten outside variables only 4, 5 and 6 are possible. Even here a given tree can realize the full bound at only one weight.
* For w + 1 consecutive weights each supplying the full family, the minimum n is max(⌈(5c+2w)/3⌉, w + 2⌈c/2⌉). A centered interval works. See `prescribed` and `consecutive`.

The individual price bounds follow by charging a singleton child at least one unit to supply both a live code and the neutral constant. For the asymmetric inequality `Diagram.directional` gives one orientation twice the cost of the other in the branch induction. Capping the larger price by n gives the bound on n+s.

For sufficiency, swap signs to put P ≤ Q. When 2P > c, remove an AND factor consisting of a singly guarded literal. This subtracts one from all four parameters. On 2P = c remove two block literals with outside cost 3, 4 or 6 according as n < 2c, 2c ≤ n < 3c or 3c ≤ n. They consume (1,3), (1,2) or (1,1) of the budget. The inductive tree supplies the zero if needed. The new factor supplies live codes and one. The base cases use three and four block literals, with padding at a mixed-sign pair via `Diagram.Grows.mixed`.

`restriction_builder.py` constructs witnesses with fresh names. From the tools directory run

```sh
python3 -B restriction_builder.py 6 10 5 5
python3 -B restriction_builder.py 6 12 4 5
```

The first realizes all 65 functions at weight 5. The second realizes all 65 separately at each weight from 4 through 7.

### Rigidity and the distribution of witnesses

The [OpenGoat multiplicity question](https://opengoat.com/c/pnp/t/b24ddbc6dcda8d6f1964cbcfc4f6772a881212365dbb6a2c3165798f6180deb3) asks how uniform the residual functions can be. One-way communication is a classical perspective on the block method, as in [Klauck](https://doi.org/10.1137/S009753970140004X). Here the message is the exact residual function, and the inputs to the sender are the outside bits.

**An obstruction at every size.** Whenever both constants occur, their two fibers contain subcubes whose dimensions add to n − 1. Descend to an outside leaf that can force either outcome by choosing a child that supplies both constants. At each level its sibling can supply the neutral constant. For one of the two outcomes this sibling must be fixed there. For the other it can be left completely free. Thus the product of the two multiplicities is at least 2^(n−1), and the peak multiplicity is at least 2^⌊n/2⌋. See `Diagram.two_faces` and `peak_lower`.

**Complete histogram at minimum outside cost.** Assume n = c + 1 and all 2^c + 1 residual functions occur. Then every fiber is an axis-aligned subcube. The two constant fibers have dimensions u,v with u + v = c, and every live fiber has dimension at most max(u,v). Every pair u,v is possible. The minimum peak is therefore **2^⌈c/2⌉**.

At a gate each child has to supply its live outcomes and the neutral constant, hence needs at least as many outside as block leaves. Some child must also supply the absorber. That child has the only spare leaf. The other supplies each nonabsorbing outcome exactly once. This repeats all nonabsorbing cells of the full child and enlarges its absorbing cell by the same factor. `Full.split` and `Full.geometry` formalize the argument, including factors containing no block leaves.

In particular the entire histogram can be generated by a binary word of length c. Start with two cells of size one. At each step duplicate every cell, then merge the two copies of the chosen constant cell. A factor with m outside leaves in the preceding argument corresponds to m repetitions of the same bit. Conversely, every word is realized. Start from a fresh outside literal. For bit 0 replace F by F ∧ (a ∨ x), for bit 1 by F ∨ (a ∧ x), with fresh outside a and block x each time. This gives an exact representation theorem, `Diagram.realizes_iff`, tested by all integer functions of the fiber size.

**Simultaneous extremizers.** Let T be the sum of φ(size) over all cells. Increasing a constant dimension k transforms T to 2T + Δ(k), where Δ(k) = φ(2^(k+1)) − 2φ(2^k). Whenever Δ is nondecreasing the alternating word minimizes T and a constant word maximizes T. To see the effect of order, write W for the sum of increments taken so far, without position weights. At each prefix W sums two initial segments of the same nondecreasing sequence. Balancing the segment lengths minimizes W and putting the whole length in one segment maximizes W. Now T − W evolves by doubling and adding the old W. This proves both inequalities.

Applying this to all excesses φ(x) = max(x − t,0) gives majorization. For example, the sum of the largest k entries is the minimum over nonnegative integer t of k·t plus the sum of the excesses. The minimizing threshold can be taken to be the kth largest entry. `Realizes.majorization` proves the excess inequalities. The conversion to sorted partial sums here is elementary.

For uniform outside assignments the entropy loss from c + 1 bits is the mean log₂ fiber size. The mean fiber size itself is the sum of the squared multiplicities divided by 2^(c+1). The integer scores in `CollisionCost` give the following exact values after normalization.

Block size | Minimum entropy loss in bits | Minimum mean fiber size
---|---|---
2s | 3(1 − 2^(−s))/2 | 1 + 3s/4
2s + 1 | 3/2 − 2^(−s) | 3/2 + 3s/4

The maxima are c/2 and (2^c + 1)/2 respectively. Thus an optimal peak multiplicity can still grow exponentially even as the entropy loss stays below 1.5 bits.

**Sharp stability.** If the mean fiber size is less than 3/8 above its minimum, the entire multiplicity histogram equals the alternating histogram. The gap is attained at every c ≥ 3. In `CollisionGap` the first unbalanced step from an odd prefix 2s + 1 incurs an extra 6·4^s in the sum of squared sizes. Later rebalancing can erase the difference in W, while the accumulated difference in T − W survives. Starting with the word 110 and then balancing gives the sharp examples. See `Realizes.stability`, `Full.near_optimal` and `stability_sharp`. All of these statements concern counts of fibers of each size. They allow many different trees with the same histogram.

### What one extra outside variable can cost

For n outside leaves and c block leaves let **s = n − c**. Suppose all 2^c + 1 restrictions occur. Call the assignments giving one restriction a fiber. In the following bounds a subcube fixes arbitrary outside bits, leaving all others free.

Representation of one fiber | Sharp worst case at fixed s ≥ 1
---|---
Union of possibly overlapping subcubes | 2^(s−1)
Linear combination of subcube indicators over a field | 2^s − 1
Disjoint union | One at s = 1, unbounded already at s = 2

The same upper bound for linear combinations works over every commutative ring. The coefficients in the construction are signs. For probabilities, a term is a product of the probabilities of its pinned bits. The complete table of probabilities when each bit can independently take either of two distinct biases determines the pointwise indicator. In fact the two rows on one bit are independent and the product transform is invertible. Thus a fixed linear combination answering even these restricted queries has exactly the same subcube cost. See `Diagram.surplus`, `summary_iff` and `summary_sharp`.

**Proof of the upper bounds.** A code specifies a constant or the nonempty set of surviving block leaves. Any nonabsorbing outcome at a gate has unique child codes. Its fiber is a product. The absorbing outcome is the union of two cylinders. If both children have both constants, inclusion–exclusion turns lengths x,y into x + y + xy. Adding one makes this multiplicative. Cover sizes just add. Otherwise one needs a simultaneous induction for subtrees having all live outcomes and at least one constant. Their two bounds are both 2^s. With only one child supplying the absorber the other side is free. If a parent with just one constant has two children supplying it, one of the children has no block leaves. Splitting on its assignments preserves the weaker bound. A bare block leaf has no constant and can only meet an entirely outside sibling, whose cells on j bits have partitions of size at most 2^(j−1). These cases are in `BoxBranches` and `Surplus`.

**Three tests.** We use the classical rectangle and fooling-set techniques reviewed by [Sherstov](https://web.cs.ucla.edu/~sherstov/pdf/mfcs-disjointness.pdf). The specific cost parameter here counts outside leaves in excess of block leaves.

* Start with an outside t and successively take OR with (aᵢ ∨ ¬bᵢ) ∧ xᵢ, using s − 1 block leaves xᵢ. The all-live fiber has t = 0 and b ⊆ a. A box can contain at most one diagonal point a = b since the two crossed pairs would also have to satisfy inclusion. At s = 1 use the zero fiber. See `cover_sharp`.
* Take the AND of s gates tᵢ ∨ (uᵢ ∧ xᵢ). The complement of its zero fiber tests whether the zero sets of t,u are disjoint. The matrix has rank 2^s, being a tensor power of an invertible Boolean OR matrix. A box contributes at most one to rank and the complement costs one extra constant. This works over every field. See `expansion_sharp`.
* Take the AND of two independent copies of the all-OR history of length k. Each copy has a singleton zero fiber on k + 1 bits. Their union of cylinders has 2^(k+2) − 1 points. A disjoint union of subcubes adds powers of two, so the binary digit sum forces k + 2 pieces. Testing the first differing bit in one group attains it. Here s = 2 for every k. See `partition_barrier`.

For a single probability, the original tree is an important control. Given a target code, multiply probabilities at product steps and use x + y − xy at absorbing steps. This takes at most one visit per node with independent inputs. The bounds above concern flat representations. The distinction between decomposable products and deterministic alternatives is central in [Darwiche's work on model counting](https://arxiv.org/abs/cs/0003044).

### When negative coefficients matter

Let s groups of m ≥ 2 independent bits each have one winning word apiece. The **Tribes function** accepts if at least one group wins. This includes an OR of s disjoint conjunctions of width m, with arbitrary literal signs. It also occurs as the zero fiber of a full read-once formula on sm outside and s(m−1) block leaves. Just take the AND of s all-OR histories as above.

The following minima hold for **the same Boolean function** at every size. Write F₀ = 0, F₁ = 1, Fⱼ₊₂ = Fⱼ₊₁ + mFⱼ.

Representation | Minimum number of subcubes
---|---
Union | s
Linear combination over any field | 2^s − 1
Nonnegative combination over any ordered field, s odd | Fₛ + 2mFₛ₋₁
Nonnegative combination over any ordered field, s even | (m+1)Fₛ
Disjoint partition | Same as the nonnegative minimum

Both linear minima still apply if a fixed list of terms need only answer all independent two-bias queries. Use `Tribes.cover_iff`, `span_iff`, `summary`, `optimum`, `queries`, `tiles_iff` and `tribes_fiber`. The two easy minima use a private assignment per group and a rank test on two selected bits per group. Additional bits in that test agree with the winning word.

**An example.** With five groups of width ten, one needs five terms to recognize membership, 31 signed terms to add probabilities, and 551 terms with nonnegative coefficients. For fixed s the latter grows as m^⌊s/2⌋. At m = 2 it equals 2^s − 1. Exponential gaps between ordinary and disjoint sums of products have a long history, including the example attributed to Sasao in [Bernasconi et al.](https://arxiv.org/abs/1204.5306).

**A certificate for the hard direction.** On each group keep the winning word and its m Hamming neighbors. Give them labels 0 and −1 respectively. On the product grid score a point with label sum k by h(e+k), zero elsewhere. Use e = 0 for odd s and 1 for even s. Set

    h(0) = 1,    h(1) = 1 − m,    h(i+1) = h(i) + m h(i−1)    for every integer i.

Then h(2) = 1 and h ≤ 1 on all integers. For m = 2 it alternates. For m ≥ 3 the third and fourth forward values are nonpositive and stay so. Backward absolute values stay at most one by the triangle inequality.

Every subcube scores at most one. For one group a box missing the winning word keeps at most one neighbor. A box containing the winning word and j neighbors acts by h(i) + j h(i−1), a convex combination of h(i) and h(i+1). Both operations preserve the recurrence and upper bound, so they compose across all groups. The score of the whole event is h(e+s) − m^s h(e−s). Expanding the recurrence gives the two displayed Fibonacci expressions. This lower bounds the total coefficient mass in every exact nonnegative expansion. Each coefficient is at most one since each subcube is nonempty. See `BalanceSequence`, `FibonacciCost`, `BoxProbes` and `Spokes`.

**Saturating the certificate.** At the group level fix wins, fix failures, or leave groups free. A fixed failure splits into m disjoint boxes by first differing position. Each resulting physical box acts by a shift of d − b, for d free and b failed groups. Thus we want d = b for odd s and |d − b| = 1 for even s. The odd case is exactly the interval shape in [Biró, Howard, Keller, Trotter and Young, Theorem 2.1](https://doi.org/10.1016/j.jcta.2009.07.008).

`Probe.Colors.compose` gives a version for arbitrary binary trees. Color the accepted inputs red and blue. Maintain four partitions, for red, its complement, blue and its complement, with respective shifts i, j, −i, −j. Start at (0,1) by coloring a single win blue. Combine with parameters k,l on the right when k − l = i + j. Give the left color priority. If A,B are the left colors and X,Y the right colors, red splits into A × ¬X and ¬B × X. Its complement splits into ¬A × ¬X and B × X. Interchange the colors for blue. The new parameters are i+l,j+l. Swapping the two left colors when the right group count is odd maintains (0,1) at odd sizes and (1,0) at even ones. All boxes in the resulting disjoint partition therefore score exactly one.

The interval shape and two-color idea come from the cited theorem. The compositional shift law, the matching two-sided certificate and the inference interpretation are the synthesis here. No priority claim is needed for the proofs.

### When independent products save terms

For each of several independent factors take a Tribes event, on disjoint variables with a common width m ≥ 2. Require all factors to hold. The group counts can differ. The cover and signed minima multiply exactly, by `ExactCover.prod` and `ExactSpan.prod`. The latter uses an invertible minor of the event itself, obtained by deleting the all-ones border from the complementary rank test.

**The nonnegative and disjoint minima still agree, but can fall far below the product.** For a factor with s groups put

* fₛ = Fₛ + 2mFₛ₋₁ if s is odd,
* fₛ = Fₛ if s is even.

Let E be the number of even factors. The exact joint minimum is

    (product of fₛ over all factors) · (4m+1)^⌊E/2⌋ · (m+1)^(E mod 2).

`Joint.optimum` proves both inequalities. `Joint.queries` applies to fixed nonnegative combinations on two-bias queries. The effect comes entirely from pairing even factors. Two factors of two groups each cost m+1 apiece, and exactly 4m+1 jointly. At m = 15 one can replace 256 terms by 61. The savings compound across independent pairs. `gain` gives a factor at least 4^k on k such pairs, `joint_fiber` realizes them as a single zero fiber.

**Lower bound.** The previous certificate is a linear operator on solutions of the recurrence. An odd factor acts as fₛ times the identity, an even factor as fₛ times the operator T given by (Tu)(i) = 2u(i+1) − u(i). The recurrence gives T² = (4m+1)I. Evaluate on h at zero for even E or at one for odd E. This gives the displayed score while every box still scores at most one.

**Upper bound.** Odd factors have a partition of shift zero. Split an even factor into an odd number of groups with colors R,B and a final win event W. Form three disjoint parts

    A = B × ¬W
    L = (R × ¬W) ∪ (¬B × W)
    C = B × W.

Here A,L have shift −1 and C has shift zero. A ∪ C and L ∪ C both have shift +1. For the latter use R × free and ¬R × W. Given a second such triple X,Y,Z, the joint event partitions into five regions

    A × (X ∪ Z),   (A ∪ C) × Y,   L × (Y ∪ Z),   (L ∪ C) × X,   C × Z.

Every region has shift zero. The unpaired final triple can be partitioned using A and L ∪ C. `Probe.Triple.cross` proves the key pairing step and `Recode` transports the result between different bracketings of the inputs.

A related phenomenon for fractional biclique partition was studied by [Ghosal and Karrenbauer](https://arxiv.org/abs/2502.06730) and [Herrmann and Karrenbauer](https://arxiv.org/abs/2612.13174). There the allowable sets are arbitrary supported row-column rectangles, and the fractional objective is total coefficient mass. Here they are subcubes of the bit inputs. Our lower bound on mass is attained by disjoint boxes, so it also gives the exact number of terms. The formula above concerns the subcube model.

### Which equations can be shared across copies?

Consider a product P of nonempty predicates Pⱼ on independent state spaces. Each block comes with any family of readings over a field. Global readings are the union of the local families, with no restriction on products between blocks. The degree-d closure Hⱼ consists of states satisfying all local equations of degree at most d valid on Pⱼ. For coordinate readings this is the [finite degree Zariski closure of Nie and Wang](https://www.sciencedirect.com/science/article/pii/S0097316515000473).

**On the product of Hⱼ, every valid equation of degree at most d+1 is a sum of valid local equations of that degree.** Fix any b ∈ P. The value at x is exactly

    f(x) = ∑ⱼ f(b with block j replaced by xⱼ).

For the proof subtract the right side. The remainder vanishes on P. In each one-block section it has degree at most d, since a monomial of degree d+1 in that block alone cancels and all mixed terms lose at least one degree. One can thus extend the zeros to Hⱼ one block at a time. This also proves that the global degree-d closure is the product of the local ones. Every sum of valid local equations is available, so the description of restrictions is exact. See `Observation.hull_product`, `split_on_hull` and `traces_product`.

A consequence concerns representing P over a finite field of size q by equations of degree at most d+1. Allow arbitrarily many equations of degree at most d for free. Choose any family of probes in each Hⱼ, and new signals on these probes such that each valid local equation of degree d+1 costs at most e in signal degree. If the local indicators on the probes have signal degrees kⱼ and are nonzero there, then the number t of paid equations satisfies

    ∑ⱼ kⱼ ≤ t(q−1)e.

Indeed the defining equations restrict to signal degree at most e. Interpolate each zero test and multiply. The opposite inequality on the resulting degree comes from tensoring local witnesses. This is `Observation.equation_lower`. The polynomial method has a close relative in [Bishnoi and Clark on restricted-variable Chevalley–Warning theorems](https://arxiv.org/abs/2201.11236). The use here of the next degree on the closure lets us change readings for the lower bound without charging for mixed monomials or lower-degree equations.

### Conference sections cost three equations per pair

For r copies of the ten-bit example, the **exact** minimum number of quadratic equations with free affine equations is ⌈3r/2⌉. This is about equations on the original bits, without auxiliary variables. Unrestricted Boolean circuits lie outside the model.

* Each block has a probe at one good point and one at each bad diagonal point. Valid quadratics read as sums of colors over the corresponding triples. Good maps to the empty set. All probes satisfy the affine equations. The signal degree separating the empty set from all triples is three by the Hamming layer theorem. Hence 3r ≤ 2t even if the quadratics mix arbitrary pairs of input bits.
* Enforce the duplicate bits by equalities. Use one equation per block to count hits in the first half of the six positions modulo three. On survivors, each bad triple is an entire half. A second quadratic counting hits at positions 0 and 3 then takes value one on either bad half and zero on good inputs. Sum these tests in pairs, using a final single test if needed. No two ones can cancel. More generally, `Observation.pack_boolean` allows p−1 conditional Boolean tests per equation in characteristic p.

See `ConferenceSection.copies_lower` and `copies_exact`. Directly using the degree-seven indicator on each block would give no such bound with the affine equations free. The local change of readings is essential to this proof.

### How many false positives does one fewer equation force?

Keep all good inputs, allow any number of valid affine equations and take t valid quadratic equations. Count every accepted **physical** word that should be rejected. Whenever 2t < 3r, there are at least

    2^r           for odd r,
    6 · 2^r       for even r.

`ConferenceSection.extra_lower` proves both inequalities. The odd bound is sharp for every odd r when t = ⌈3r/2⌉ − 1. The even bound is sharp at r = 2. Sharpness for larger even powers is open here.

For odd r, keep all ties and the r local first-half tests. There are now twelve good choices per block with second signal zero and two bad choices with second signal one. Take one reference block and pair the remaining blocks. On each pair, set the sum of its two signals and the reference signal to zero. Three bits sum to zero modulo three exactly when all agree. This accepts the good product and precisely the 2^r all-bad choices. For r = 2, count hits across both blocks at positions {0,3} in one equation and {1,2} in another. No lone bad triple passes. The two count vectors for two bad triples cancel in exactly 24 ordered pairs. See `one_short` and `totals_sharp`.

**A general amplification inequality.** Let v be a target on a finite alphabet over a field, measured using readings V and point weights w. Charge a discrepancy z a nonnegative integer N(z) with N(0) = 0, N(1) ≤ 1 and subadditive and submultiplicative costs. The score of a discrepancy is ∑ₓ w(x)N(z(x)). Hamming cost works. Over a prime field the least nonnegative residue is often stronger because it distinguishes the two signs.

Suppose M > 0 tests μ annihilate every function below degree D, all have pairing σ with v, and at every x their total cost is at most a w(x). Suppose all degree-at-most-d functions differ from σ^(r−1) v by score at least b. On r ≥ 1 independent copies with product weights, every f of degree at most (r−1)D+d satisfies

    a^(r−1) score(f − v^⊗r) ≥ M^(r−1) b.

Contract all but one block against independently chosen tests. The result has degree at most d, as any contrary separating functional on the remaining block would tensor to a contradiction. Each contraction of the target equals σ^(r−1) v. Bound the score by bringing the cost inside the sums and products, and sum over all test choices. This proves `Observation.contract_power` and `ValueCost.amplify`. The tests can overlap. No distance or transitivity assumption on the alphabet is needed.

**In the application**, one compressed symbol stands for the twelve good words and twenty others stand for the twenty bad triples. Valid affine equations vanish on every diagonal word. Every valid quadratic is insensitive to the choice among the twelve good representatives by the section formula. Its cost on the triple signals is one. The joint zero test therefore has degree at most 2t in those signals. Its difference from the target is exactly zero or one, so residue cost gives the number of false positives with weights 12 at the origin and 1 elsewhere.

For each of the six symbols, give coefficient one to the ten triples avoiding it, minus one to the origin and zero elsewhere. These tests have order three, by the layer identity. Each triple appears three times, so a = 3, M = 6 and σ = −1.

* For odd r the last block has degree at most two and the target has sign +1. Getting the origin wrong costs at least twelve. Otherwise the ten terms of every test must sum to one on the triples. Summing the resulting six lower bounds and dividing by the overlap three gives b = 2.
* For even r the last block has degree at most one and the target has sign −1. With the origin correct, on each triple T the discrepancy is −1 + ∑ᵢ∈T aᵢ. The least nonnegative residues sum to at least twelve. After subtracting the last color from all six, there are only 243 possibilities. The kernel checks them in `burden_ge`. Thus b = 12.

The larger error count for even r reflects both the extra degree of deficit and the sign. These are one-sided bounds requiring all good inputs to pass. In particular 2^r can be small compared with the 12^r good inputs.

## Priority order, deletions and weighted solutions

Suppose each constraint has a distinct name. Smaller names come first. At a state x in a domain D ask for the first k failed names in S, in order, or equivalently ask for the first failure after ignoring any set of fewer than k names. To recover the list by the second method, delete the answers already seen. Conversely at most k−1 answers can disappear.

Write C(D,k,S) for the union of the lists over x in D. This is the unique least subfamily preserving the answers. In particular it preserves the solution set and every weighted sum over it after the deletions and any further restriction of D. The operation has exact laws

    C(E,m,C(D,k,S)) = C(E,m,S)                          E ⊆ D, m ≤ k
    C(D,k,C(D,k,S) ∪ C(D,k,T)) = C(D,k,S ∪ T).

In the second law chunks can overlap. A repeated name denotes the same constraint with the same priority. See `Priority.condition`, `merge`, `preserves_reports` and `Preserves.weighted`.

**Exact size in terms of chain length.** A chain has a witness for each name failing it and passing every earlier name. Each successive difference C(D,j+1,S) ∖ C(D,j,S) is a chain. At a witnessing state any earlier failure would itself be in C(D,j,S). Conversely, replace each member of a chain by k consecutive named copies. Every copy is then reported on some state. Thus when repetitions are allowed the worst size is exactly k times the maximum chain length. This observer is sensitive to order, which can separate chain length from ordinary non-redundancy. See [Carbonnel on chain length](https://www.lirmm.fr/~ccarbonnel/papers/chainlength.pdf) and [Brakensiek, Guruswami and Putterman](https://arxiv.org/abs/2609.17914).

**Sharp bound for a prescribed solution set.** Let V be a finite-dimensional space of field-valued functions on the states. Assume that for each violation there is a function in V nonzero there and zero on every state in D passing that constraint. It may depend on the violation. Write H(A) for the dimension of V restricted to A. If the common solutions in D are E, then

    |C(D,k,S)| ≤ k (H(D) − H(E)).

Within a chain the certificates evaluated at the respective witnesses give a triangular matrix with nonzero diagonal. All certificates vanish on E. Rank-nullity now gives the bound (`Priority.Certifies.gap`). This generalizes the linear independence argument in polynomial sparsification, see [Chen, Jansen and Pieterse](https://arxiv.org/abs/1809.06171).

For k positive, the bound is attainable for **each** realizable E if all single equations from V are allowed. The possible E are precisely the subsets of D relatively closed under these equations. On the space of readings on D vanishing on E, choose a basis of evaluations at actual points. Dualizing gives equations whose values there form the identity matrix. Each equation now has a private witness. Repeat each k times. Dropping even one name changes the solution set after deleting its k−1 siblings, so even preserving feasibility at every input under deletions requires all the names. This is `ClosedOn.private_eqs` and `ClosedOn.sharp`. The bound counts retained names. It does not bound the bits to encode each name or the cost of deciding membership in E.

**Efficient summary for explicit rows.** Represent a state by a column of features, and a constraint by a block of rows required to vanish on the column. Relax the states to all linear functionals on the row space. For k = 1 the least summary on this larger domain selects a name exactly when its block increases the span of earlier rows. Run this greedy selection k times, each time on the remaining names. The result always includes C, has at most k times the feature dimension many names, and obeys the same merge law, even with overlaps. See `greedy_iff` and `Models.summary`. Two choice properties suffice for mergeability. A chosen name survives restriction to a menu still containing it. Deleting only rejected names leaves the choice unchanged. These properties persist under selecting again on the residual menu. This uses classical [path-independent choice](https://www.sciencedirect.com/science/article/abs/pii/S0165489604000770).

`priority.ordered` interleaves the passes in one scan of a sorted stream. A block enters its first accepting pass, which processes **all** its rows. With dimension d the bases use O(kd²) field elements besides the current block. For arbitrary order, `priority.summary` sorts and deduplicates the names first. Merge by passing the union of local names to the same routine with their original blocks.

There are two sources of slack. With feature column (1,x), testing the first coordinate against zero always fails. Adding tests of every other coordinate gives d greedy names against one actual first failure. Even over the entire ternary plane, take the four rows u, v, u+v, u−v in that order. Two passes select all four. The last row can never be in the first two failures, because on each nonzero column at most one row vanishes.

## From small support to a dichotomy for Boolean constraints

Take **any** ternary-valued function f on n bits of degree at most d, n = d + m. Let P accept exactly its nonzero values. If the weight is at most 3·2ᵐ/2, exactly one of these alternatives holds.

1. P is the solution set on the Boolean cube of a system of affine equations over the three-element field.
2. One instance of P realizes binary NAND by plugging in constants, either variable, or their negations, allowing repetitions.

See `Corner.dichotomy`. There is no bound on arity. The function can be signed. In the strict interval an indicator is always in the first case, while a signed function may already be in the second. For instance the complement of the middle layer on four inputs is the nonzero set of the sum of the bits minus two. Pinning two inputs to zero gives NAND. This form has degree one and weight ten, giving ratio 5/4.

**Why corners matter.** Call a rejected Boolean point in the ternary affine hull a hole. A corner is a rejected point y with y = a + b − c coordinatewise for three accepted points. Such a point is always a hole. These identities are the same in bit and sign coordinates. For the four points c,a,b,y in order, each coordinate must be constant or a signed copy of one of the two input bits. Conversely every NAND substitution gives such a corner (`nand_iff`). This uses the signed substitutions of [Chen, Jansen and Pieterse](https://arxiv.org/abs/1809.06171), where the corresponding notion for OR is cone-definability. The operation a + b − c restricted to Boolean results is a partial Mal'tsev operation. The result here uses the small weight hypothesis and **one fixed field**.

**Why a single corner is insufficient for the proof.** Write the bits as signs ±1. After adjoining an affine reading L as a new sign, a hole can still be represented only when L is nonzero there. A corner can disappear in this way too. For a relation P write x ⇒ y if every affine reading nonzero on P and at x is also nonzero at y. Call P stable when every hole x implies some corner y.

`Corner.stable_iff` gives a characterization for arbitrary Boolean relations. P is stable exactly when, on the graph of **every** finite set of affine readings nonzero on P, the absence of corners implies affine definability. For necessity, if one hole implies no corner, adjoin one reading per corner killing it and preserving the hole. The extended hole still lies in the affine hull. Any corner upstairs would project to a surviving corner downstairs. For sufficiency, any corner implied by the projected hole survives all the new readings at once. In fact stability itself passes to the graph and through lossless affine projections with unused coordinates (`Extension.stable`).

**Proof for small supports.** Below the endpoint a lossless projection gives the nonzero set of an affine form. At a rejected point x consider the increments of the form when one bit is flipped. If two nonzero increments have nonzero sum, these flips and their union witness a corner at x. Otherwise every accepted point changes exactly one active coordinate. That count is affine, so x is outside the hull.

At the endpoint use the quadratic projection and adjoin a reference sign. Normalizing a rectangle by this sign preserves the pattern of two plus coefficients and one minus coefficient, possibly permuting the three points. Multiplying an affine reading by the reference sign makes it affine in the enlarged coordinates and preserves its zeros. Thus stability descends.

It remains to check the eleven homogeneous orbits of density three eighths. Coordinates outside the frame can be held fixed at the proposed hole. Of 266 holes on the active frames, 264 are corners. The remaining two, words 2 and 29 of the five-sign orbit `0x8898d9daa2e3`, both imply corner 4. In the following table integers denote bit patterns with the first coordinate in the low bit.

| x | (a,b,c) | (u,v,w) |
|---|---|---|
| 2 | (5,22,23) | (20,1,17) |
| 29 | (5,8,9) | (1,20,17) |

All six entries in each row are accepted. Pointwise over the field, y = a+b−c = u+v−w and x = a+c+u+w. The latter is affine since four equals one. If a valid reading vanishes at y, its values on a and c cancel, as do the values on u and w. It must vanish at x. This proves x ⇒ y without enumerating the possible extra coordinates. See `Survives.two`, `certified` and `stable_frame`.

### Exact priority costs for each nonconstant predicate

Fix a nonconstant P in this dichotomy. Use arbitrarily many named constraints on N variables, each one a signed substitution into P. At each assignment report the first k failures. In the first case set q = 1, in the second q = 2. The exact worst number of original names that must be retained for k ≥ 1 is

| P | Unrestricted | At least one common solution |
|---|---:|---:|
| Affine equations | k(1+N) | kN |
| Realizes NAND | k(1+N+binom(N,2)) | k(N+binom(N,2)) |

These are maxima, with both upper bounds and attaining constructions in `Priority.maximum_dichotomy`. The two expressions agree for N below two. The strict indicator case always uses the first row (`maximum_strict`). Repetitions have different names.

The proof works more generally. Suppose degree-q equations capture all violations and a single signed substitution realizes the negative clause on q variables, which forbids all ones. Then the answer is k times the number of squarefree monomials of degree at most q, omitting the constant with a satisfiability promise. In our application, two quadratic equations together with affine equations suffice in the NAND case. Every nonconstant predicate realizes the unary negative clause by switching between an accepted and a rejected input. The constant false constraint follows by pinning. For general q use `ExactDegree.maximum`.

### A prescribed domain and a prescribed solution set

Let D be a downward closed collection of subsets of the variables, interpreted as the positions set to one. Let E ⊆ D be downward closed too. For any family A of monomials over any field, the rank of their evaluations on D is exactly |A ∩ D|. Terms outside D vanish, and the remaining evaluation matrix contains a triangular matrix with diagonal one. The family A need not be downward closed.

With certificates in their linear span, E is realizable on D exactly when each x in D outside E contains a term from A outside E. Indeed, restrict the rank bound to all subsets of x. If no such term occurs, there is no rank drop and hence no possible first failure there. Conversely, forbid every term in (A ∩ D) ∖ E. In decreasing cardinality order each forbidden term is itself a witness against the preceding terms. Taking k consecutive copies forces the full count

    k |(A ∩ D) ∖ E|.

This gives both the realizability criterion and the exact maximum at every realizable pair D,E. For signed instances of the predicates above take all terms up to degree q. Pinning unused arguments of the negative clause realizes every required test. See `rank_faces`, `Captures.relative` and `Clause.sharp`. Downward closure is used here for exact attainment on prescribed solution sets. The general upper bound by restriction ranks holds without it.

## A mixed-characteristic obstruction at seven quarters

Read integers as bit sets with coordinate 0 in the low bit. Take the seven words

    A = 127, B = 112, C = 76, D = 62, E = 61, G = 43, H = 23.

Their ternary indicator has exact degree five (`Seven.degree`, `Seven.tight`). Its normalized weight is 7/4. The twisted mass and all seven twisted first moments vanish. No single field supplies a system of affine equations for this support.

* In characteristic two the missing word 1 is B+C+E.
* In every other characteristic the missing word 0 is (B+C+G+H−2A)/2.

Both are affine combinations in their respective fields (`Seven.hole`). Yet the conjunction of the following three affine tests is exact (`Seven.system`).

| Field | Equation |
|---|---|
| binary | x₀ + x₁ + x₄ + x₅ + x₆ = 1 |
| ternary | x₂ − x₃ − x₄ + x₅ = 0 |
| ternary | x₀ + x₁ + x₃ + x₄ − x₆ = 0 |

Every such conjunction excludes NAND as a signed substitution. On two inputs an affine equation satisfied at 00, 01 and 10 also holds at 11 in every field. Thus the previous single-field dichotomy fails at 7/4. This alone leaves the interval between 3/2 and 7/4 open.

### The logarithmic term in a linear bound

On n Boolean variables suppose every constraint can be defined by affine equations using a common list of r fields. The choice of field can vary from one rejected point to another within a single constraint. Write ℓ = ⌈log₂(n+1)⌉. For r ≥ 1 and a common solution, **at most k(rn − (r−1)ℓ)** names suffice for exact first-k reporting. With no promise add k. See `Priority.Explained.upper`. This is a chain bound for arbitrary mixtures of such predicates.

Here is why the sum of ranks overcounts. Fix a solution a and orient every variable column to take value zero there. Include the zero column. For a set D of rows containing a, let c count distinct oriented columns on D. Consider the sum of the r affine evaluation ranks on D, minus (r−1)⌈log₂ c⌉.

1. One new row at most doubles c. If it distinguishes two previous equals, **all r ranks increase**. The equality between oriented columns is an affine equation over every field. So the expression never falls, and increases by at least one whenever the row violates any affine test holding on the old rows.
2. Starting at a, add chain witnesses in reverse order. Each is separated from all the previous rows by some equation. Extend the resulting domain to the whole cube, where c = n+1 and every rank is n+1. Subtract the initial value r. When no solution is given, remove the last chain member and use its witness as a common solution for the others.
3. Apply the chain bound to the successive layers of the least summary. Repetition of each name k times attains the factor k.

**Sharp for two fields.** The seven-word predicate realizes z = x XOR y by the signed inputs (¬z,¬z,y,¬x,x,¬y,z) in increasing coordinate order. Inputs (x,x,¬y,¬y,z,z,1) impose z = x+y as ordinary integers. For **any** two-field predicate with both of these substitutions the upper bounds are exact for each n and k (`mixed_maximum`, `Seven.maximum`).

For the construction, take p = ⌊n/2⌋ old bits, a new bit b and s = n−p−1 links zᵢ with distinct old endpoints xᵢ. Test all s parity sums first, then all s ordinary sums, then pin b to zero. A single link set to one witnesses a parity failure. To witness an ordinary sum failure set just its endpoint and b to one among the input bits, and use all the prescribed parity outputs. To witness the pin failure take b and all links equal to one, all old bits zero. Every old assignment extends through this block with b zero and the links equal to their endpoints. Recurse on p. The length satisfies L(0) = 0 and L(n) = 2s+1+L(p), giving L(n) = 2n−ℓ. A constant contradiction supplies the optional final test.

In the terminology of [Chen, Jansen and Pieterse](https://arxiv.org/abs/1809.06171), joint affine presentations give balanced relations. Linear sparsifiability of balanced languages is established there. [Brakensiek, Guruswami and Putterman](https://arxiv.org/abs/2609.17914) distinguish chain length from non-redundancy. The calculation here concerns the exact chain length with signed substitutions, and hence the sharp size for reporting ordered violations. It gives no matching lower bound for preserving only the conjunction.

## Every variable order for a sparse ternary quadratic

Suppose a ternary quadratic q on a Boolean cube of size N is nonzero at most 7N/16 times. At **every** partition of the variables into X,Y the mixed matrix has rank at most seven. There are at most 6,561 distinct functions of the remaining bits, even keeping the actual values 0,1,2. The bounds apply to a projection below seven quarters enlarged to exactly m+2 physical coordinates, with any prescribed pivot of size m. The two extra coordinates require ambient room. No particular order of those m+2 bits is needed.

Here is the quantitative estimate in `QuadraticCut.Cross.bias`. In fact take any table a(x)+b(y)+B(x,y) with B bilinear of rank r. Give a zero the score 2 and a nonzero the score −1. Write T for the sum of all scores. Then
`(T/(2N))² ≤ (3/4)^r`.
For a fixed suffix y the square of the sum over x is at most twice the sum of the scores of the pairwise differences. The slack is exactly three times the squared difference between the two nonzero frequencies. Cauchy–Schwarz averages over y. In a pairwise difference, b cancels. An affine function with t nonzero slopes has absolute mean score at most 2·2⁻ᵗ by the two-point recurrence. Retain r independent mixed rows. For any k of them the probability that the two prefixes agree on those readings is at most 2⁻ᵏ, by elimination on a Boolean cube. Expanding the product of the r factors (1 + agreement)/2 gives (3/4)ʳ. Now T/(2N) ≥ 11/32 and (3/4)⁸ < (11/32)².

The prefix offset and r slope readings determine every answer. Conversely two different continuation functions require different states in any deterministic computation that preserves the full signed answer. `QuadraticCut.start`, `advance` and `finish` give the weighted recursion over a commutative semiring. One state has two outgoing edges. The proof of `collected` includes multiplicities, complemented copies and pins when the projected inputs are a copy basis. This last assumption matters if other affine outputs can depend on several bits.

The executable `quadratic.py` stores the entire slope tuple and merges equal continuations. For n bits and peak width W it uses O(n²W) elementary operations to build the diagram and O(nW) semiring operations per query. It reports all three masses, so the support mass is the sum of the last two. The width estimate concerns the projected variables. Copies spread across a prescribed physical cut can still require exponential width.

The method draws on the off-diagonal exponential-sum argument of [Holden Lee, Section 4](https://arxiv.org/abs/1509.08896) and the restricted-input theory of [Gowers and Karam, Proposition 2.11](https://arxiv.org/abs/2209.04932). The calculation here uses exact integer scores, bounds the mixed rank directly on each specified cut and connects the estimate to weighted continuation states. We do not know the optimal constants.

## From ternary observations to literal readings

Here is a separate structural result with no low-weight hypothesis. Start with Boolean inputs S, each carrying a vector in an r-dimensional space over F₃. An arbitrary predicate of their sum selects the accepted input words. This sum is called the syndrome. There may be any number of extra output bits. Each has an affine formula over F₃ on the inputs, required to be Boolean only on the accepted words.

**Fix at most 3r common input positions and the residual syndrome. On every resulting nonempty branch, every output is a pin or an optionally complemented copy of one remaining bit.** The input part of the branch is an entire fibre of a single sum. All outputs share the same control positions, even across different branches. There are at most 24ʳ branches. See `Syndrome.Saturated.compile`. In particular the dependence on the number of outputs need not be exponential, even for dense affine readings. With an already known freely extendible set Y, only r additional positions in Y need be fixed. The rest of the inputs may figure arbitrarily in the predicate in this version (`Saturated.reduce`).

### Why a single basis suffices

1. **Reserve a completion.** Choose any attained accepted syndrome. Its indicator has degree at most 2r. Pick an inclusion-maximal monomial with nonzero coefficient. Its mixed derivative is a nonzero constant on all remaining bits Y. Hence every assignment on Y extends by the reserved positions. Equal sums on Y have exactly the same completions.
2. **Look within one sum.** Every affine output, restricted to Y and stripped of its constant, misses a ternary value on each sum fibre. Otherwise any common completion would produce a forbidden output. Two disjoint changes of input, each preserving the sum and changing the output, would give all three values on a rectangle of four words. This is the obstruction `Thin.conflict`.
3. **Choose one basis A** of the columns on Y. For each output separately, interpolate its coefficients there by a linear functional p. If all other coefficients agree with p, the output depends only on the fixed positions and the sum. Otherwise take a disagreeing coordinate i. Every ternary coefficient is the difference of two bits, so the column of i is a difference of two subset sums on A. This gives a sum-preserving change on A together with i that changes the output.
4. **Use the obstruction a second time.** On the complement of A and i there can be no such change. Interpolate again on a basis of that complement. A discrepancy there would give a disjoint second change. Hence this second functional agrees on every remaining coordinate except possibly i. Only A needs to be fixed. The second basis is used inside the proof and can vary with the output.

After conditioning, an affine function of one bit that is Boolean on the surviving words is a constant or a signed copy. For a forced bit, an illegal value at the other bit causes no problem. `Syndrome.Reduced.weighted` sums products of unary weights over the keys, using one coefficient of the additive enumerator on each branch. With n inputs and m outputs this takes O(24ʳ(m+n·3ʳ)) semiring operations after compilation. Zero weights allow further evidence without a second structural analysis.

The proof combines the Boolean degree method, column interpolation and the elementary ternary rectangle obstruction. The simultaneous choice of controls, the second interpolation after a discrepancy and the following matching example are the specific results here. For comparison, the [work on Boolean juntas on a slice](https://arxiv.org/abs/2203.04760) studies low degree on fixed Hamming levels. Our domain allows every predicate of several ternary sums. The residual syndrome remains available to the decoder.

### Constructing the reserve

For a response g on an additive monoid and columns cᵢ, keep suffix sets of attainable sums. At bit i replace g by g(v)−g(v+cᵢ) if that difference is nonzero at some attainable suffix sum v, and reserve i. If the test fails, the current response ignores i on that suffix. The final mixed difference is constant and nonzero for every assignment to all skipped positions. The field and commutative additive monoid are arbitrary in `scan_constant` and `scan_sound`. For one ternary target `scan_target` bounds the length by 2r. This selects an inclusion-maximal monomial. It need not have maximum degree. The Python implementation caches suffix sets and computes each derivative table once.

### An exact obstruction to further compression

For k components take five inputs (s,a,b,c,d) per component, impose a+b=s and s+c+d=1 in F₃ and add the output b+d. Each component has four choices. The first pair contains a single one when s=1, and the second pair contains a single one when s=0. Their second positions give a Boolean reading which is neither constant nor any signed input on the four words. If a component has no control, those words can vary independently of the rest at the same key. So every component needs a control and the independent choices produce at least 2ᵏ keys. The selectors attain both bounds.

Thus **exactly k controls and 2ᵏ nonempty branches** are needed with 2k checks on this family. See `Syndrome.Selector.enough`, `many`, `reduced` and `optimal`. This lower bound concerns decompositions by fixed inputs and the given residual sum with literal outputs. Arbitrary counting algorithms can exploit the independent product directly.

## Weighted inference throughout the open seven-quarters interval

Take a ternary polynomial of degree at most d on d+m Boolean variables, with nonzero weight w and 4w < 7·2ᵐ. For **arbitrary independent weights on all physical bits**, including repeated bits and extra affine readings, the support mass admits a linear-size arithmetic circuit over a commutative semiring. The following two forms are proved in `Syndrome.degree_inference`. The branch choice and all structure can be fixed before choosing weights.

* A copy basis of at most m+2 physical inputs has a quadratic nonzero test with at most 6,561 distinct signed continuations across every input cut. Collect the weights and use the forward recursion.
* On at most m+2 inputs, condition on at most six of them and the values of three ternary linear forms on the remaining inputs. At most 1,728 nonempty branches result. Each branch is an entire fibre with literal outputs, so `Syndrome.Reduced.weighted` needs a 27-state scan per branch.

For the proof use the parity twist and keep a pivot of size m. With room for two extra coordinates, enlarge the lossless projection to exactly m+2. Its quadratic nonzero test q has density below 7/16. If the projection is a copy basis the cut-rank estimate applies. With less room one can keep all the bits and the degree is at most one.

### Why the other case uses only three sums

Let an output h be affine and Boolean on the nonzeros of q, with no description as a constant or signed copy. Two coefficients of h must be nonzero. We can choose one outside the pivot because every assignment to the pivot extends. Call the two sites i and j. At every assignment of the other bits some choice of these two makes h equal 2. At that choice q is zero.

Compare two assignments of the other bits having the same contribution to h and the same mixed slopes of q at i and j. The two continuations of q differ by a constant, since the quadratic part on i and j is the same. Their common forced zero makes that constant zero. These three linear readings therefore determine the entire continuation. At most one pivot bit was used, so applying the one-basis argument on the remaining pivot costs at most three more. Together with the two extra coordinates this fixes at most six.

In fact this case needs **no density hypothesis**. Any nonempty quadratic support on S allows all assignments on at least |S|−2 positions by the maximal monomial argument. See `Syndrome.affine_outputs` and `Syndrome.sparse_inference`.

The Python entry point `affine_inference.compile_support(q, outputs)` takes the quadratic on the retained inputs and the affine formulas for the other bits. It can use the three-sum construction even if a formula with two nonzero coefficients happens to simplify on the accepted set. Output legality is a promise. The structural existence proof and counting identities are in Lean. The circuit size follows by counting transitions. The bounds concern semiring operations and exclude the costs of recovering input formulas, reading dense coefficient arrays and arithmetic on growing numbers.

## Learning the affine equations and the entire signed table

Let D be the index of a given nonzero coefficient at degree d, Y its complement, |Y| = m. Assume the value of the coefficient at D is supplied. Under the same strict seven-quarters promise a **fixed** set of coefficient queries suffices. Read all other coefficients at degrees d and d−1 that delete at most two sites of D. The exact number of queries is

    d(m+1) + binom(d,2) binom(m+1,2).

The sum counts the one- and two-deletion grids, respectively. See `LocalMoments.requested_card` and `LocalMoments.interpolate`. The latter determines the function over F₃, including signs, even though no values at points are supplied.

### Why these readings suffice

Write f for the parity twist and h for an unknown affine equation. Test the zero faces of f·h on sets of size m−1 and m containing at most one site outside Y. Smaller sizes already vanish. These tests are linear in the coefficients of h. A bit column j in row T reads the zero-face mass at T minus the mass at T ∪ {j}. Complementing the face sets and changing signs gives exactly the available coefficient data.

1. For each projection to Y or Y plus one site, passing the tests gives order at least m+1, with weight below 2ᵐ⁺¹. Thus each projection vanishes. Within **each cell** the mass and first moments of f·h are now zero.
2. A nonzero restriction of f·h in a cell would need at least four points. The cell has at most four, so h would be nonzero everywhere on its support. Then h² = 1 there. Pairing f·h against h would give the nonzero mass of the cell and also zero, a contradiction. Thus the kernel consists exactly of the affine equations. More generally, over any field a cell of size at most 2ᵏ⁺¹ and nonzero mass works with moments through k if the reciprocal of h on the nonzeros can be represented there in degree k. See `LocalMoments.detect`.
3. Take a column basis extending the constant and pivot bits. At most two more columns are needed. The projection to these bits is injective on the support. All nonconstant coefficients of its parity-adjusted table are known by the signed expansion. Only with two extra bits can the constant be missing. Two different constants would give supports together covering all 4·2ᵐ projected inputs, more than the weight budgets allow.

### From the oracle to independent weights

`probe_recovery.recover(n, top, lead, read)` uses integer bit masks. It eliminates the pivot columns explicitly, then row-reduces on the d remaining columns with a basis of at most two rows. With two extra columns it counts the three values of the quadratic with constant zero. The unique value occurring on more than 9/16 of inputs is shifted to zero. A constant shift preserves continuation widths, so this also takes polynomial time. `value(mask)` restores both parity signs and checks the affine equations. `partition(weights)` counts the support with the original physical bit order. The code assumes the degree and weight promises.

The probe budget counts individual squarefree coefficients. It excludes the cost of locating a nonzero leading term and of evaluating the oracle itself. The Lean results establish determination, the moment tests and the counting identities. The Python implementation of elimination and circuit construction is independently tested.

## Which coefficient probes are indispensable?

The answer is **every one** of the fixed probes above, even to determine only the support. In `LocalMoments.probes_iff`, a set works exactly when it contains the whole requested set. `LocalMoments.optimal` shows that distinguishing supports with leading value one and weight at most 3·2ᵐ/2 already forces the full set. Adaptive procedures need a separate analysis.

Write X(T) for a squarefree monomial, M = 2ᵐ. For each requested index T the following two tables differ in exactly that one coefficient.

* Delete one site from D, optionally inserting one outside site. Compare X(D) with X(D) − X(T). Both have weight M and their supports differ.
* Exchange two sites of D for two outside sites. Use the same comparison. The overlap of the two monomials has size M/4, so the second table has weight 3M/2.
* Delete two sites i and j and insert just one outside site. Set g = X(D) + (xᵢ+xⱼ)X(T). Compare g and g − X(T). When X(T) is one, the restrictions are the two opposite diagonals on i,j, up to sign. Off that face both equal X(D). Both have weight 3M/2.

### An adaptive lower bound even for ordinary counting

Restrict the inputs to the reference X(D) and just its double exchanges. They all take value one at the supplied witness D. The **exact** deterministic query cost of finding the support size in this family is

    N = binom(d,2) binom(m,2).

This allows adaptive inspection of any individual coefficient. The reference transcript must see every double exchange. With finite uniform coins and success at least two thirds on every input the exact worst-case depth is ⌈N/2⌉. These are `LocalMoments.exact_count`, `count_randomized` and `randomized_count`. The lower bounds apply also to the larger signed class. The matching counting upper bounds here concern the restricted family.

For the randomized bound keep only seeds answering the reference correctly. On each, at most k alternatives can change the answer in k queries. Summing over the good seeds gives at least (N−k) times their number of errors across the alternatives, with the subtraction truncated at zero. At most a third of all seeds err on any given alternative. Hence k ≥ N/2. For equality partition the indices into two balanced pools. With three equally likely seeds, either guess the larger weight or search one of the two pools and answer according to whether it contains a nonzero. The general argument with separate reference and alternative errors is `QueryTree.star`.

This exhibits a change at **three halves**, assuming a known leading term. Below it, the earlier adaptive method learns the entire signed table in O(dm+d) probes. Including equality forces Ω(d²m²) probes even for the count when both dimensions grow. The obstruction uses signed outputs. A Boolean indicator is a more restrictive promise.

## Sharp stability all the way up to twice minimum

For a nonzero ternary table of order m let M = 2ᵐ and write m+r for the affine dimension of its support over F₃. Equivalently r is the minimum number of extra bits needed in addition to any prescribed pivot for affine recovery. Even an arbitrary encoding into ternary scalars followed by an affine decoder needs m+r scalars.

**If r ≥ 2 the weight is at least (2 − 2¹⁻ʳ)M. Every step is sharp for signed tables.** At r = 1 the sharp factor is 5/4, attained by the four-site example. This gives a logarithmic dependence on the distance from twice minimum. With δ = 2 − w/M > 0, the bound is r ≤ 1 + log₂(1/δ).

| Weight strictly below | Extra coordinates at most | Degree after projection at most |
| --- | ---: | ---: |
| 5M/4 | 0 | 0 |
| 3M/2 | 1 | 1 |
| 7M/4 | 2 | 2 |
| 15M/8 | 3 | 3 |
| 31M/16 | 4 | 4 |
| (2 − 2⁻ᵏ)M, k ≥ 1 | k | k |

See `Filtration.rank_weight`, `Pivot.stability`, `Vanishes.stability_iff` and `DegreeLE.stability`. For degree d on d+m bits the description consists of affine reconstruction equations and a polynomial nonzero test on m+k or fewer retained bits. The test has degree at most k, and hence at most ∑ᵢ₌₀ᵏ binom(m+k,i) monomials. The representation theorem also applies to indicators. This bound alone says nothing about the time to count a general high-degree test.

### A family attaining every step

Exchange r coordinates of D for r new coordinates to form T. Use X(D) − X(T) and change signs by parity for the order formulation. The two faces each have M points and meet in M/2ʳ points. Their intersection disappears. For r ≥ 2 the remaining points still include an edge along **every coordinate outside D ∩ T**. An affine equation valid on the support must have zero slope in each such direction. The affine dimension is exactly m+r. This construction works for every d,m ≥ r. See `LocalMoments.sharp_scale`. [Boolean indicators attain precisely the first three steps](nonlinear/boolean). [Three extra bits suffice for every indicator below twice minimum](nonlinear/boolean/interior). See `BoundaryRank.reversible` for affine encoding, affine decoding and cubic validation on one code.

### Proof of the general inequality

Put L(0) = 0, L(1) = 1/4 and L(r) = 1 − 2¹⁻ʳ for r ≥ 2. More generally, if a space of r independent weighted centered readings consists of tables of order at least m+j−1, then

    w − M ≥ 2ʲ M L(r).

This is `Filtration.Family.uniform`. The case j = 0 applied to the full space gives the result. Orders below zero impose no conditions.

1. For r ≤ 3 and j ≤ 2 use the three-dimensional filtered estimate. At j ≥ r and r ≥ 2 the joint support bound alone suffices. For r = 1 and j ≥ 3 the ordinary minimum distance suffices.
2. At m = 0 it remains to exclude w ≤ 2ʲ when 3 ≤ j < r. Over **any field**, a space of order j−1 on at most 2ʲ points has dimension at most j+1. If dimension j+1 ≥ 4 is attained then every varying coordinate bisects the support, with each half the support of a minimum word in the space. For the proof, a side smaller than half has image dimension at most j−1 by the joint support estimate. The opposite side thus supports at least two directions of full order. Its size must be at least three quarters of 2ʲ, forcing the small side to have dimension at most one by the same estimate. With at least three full-order directions on the other side the small side is now below minimum, forcing its image to be zero. All j+1 or more directions would live on fewer than 2ʲ points, contradicting the joint support estimate. For balanced halves use induction at order j−2 on each image. Each rank is at most j, so a nonzero kernel word fills the opposite half. See `Carries.twice` and `Carries.half_word`.
3. Return to F₃. On either half the full word f·g has order at least two. Pair with g, which is affine. Every nonzero g squares to one, so the mass of f on that half is zero. This contradicts the nonzero mass required by the empty pivot.
4. Split on a pivot bit. Take the smaller **rank** s of the two images, and write a = r−s. The other side contains the kernel of dimension a at one higher relative order, since these readings live entirely on that side. The two branches use M/2 as unit. No loss gives the estimate immediately. For a ≥ 3 the induction works because L(s) + 2L(a) ≥ 2L(r).
5. Losing one or two directions is where the filtered estimate matters. In units of 2ʲM/2 the other side needs at most (3+a)/4. At j = 0 or 1 include the lost directions in any three-dimensional subspace on that side and apply the filtered bound. If both ranks are two, both kernels have dimension two and the induction suffices. At j ≥ 2 a single lost direction has zero self-pairing in every cell, so at least one point there lies outside its support. Two lost directions use the joint support bound instead.

The shape of the extremal example has a close precedent in the binary theory of trades. [On the volumes and affine types of trades, Proposition 17](https://arxiv.org/pdf/1810.02296#page=9) relates volume to **binary** affine rank via the Kasami–Tokura classification. The theorem here concerns ternary affine dimension and arbitrary ternary coefficients with moment constraints modulo three. The two problems share a numerical envelope on the difference-of-faces examples. A binary classification cannot simply be applied to the ternary indicator of weight five, for instance.

## The least fixed observations of the affine hull

Let r ≥ 2 and suppose w < (2 − 2⁻ʳ)M. Supply the degree-d monomial D and its nonzero coefficient. Define J(a,r) = ∑ᵢ₌ₐʳ binom(d,i) binom(m,i). Indices at distance i exchange i sites of D for i outside sites.

**The affine equations have a unique least fixed query set.** Its size is

    J(1,r) + d + binom(d,2)m.

Read all top-degree exchanges through distance r. At degree d−1 delete one site, or delete two and insert one. This lower-layer radius stays at **two**, even as r grows. Each query is necessary on the promise, in the sense that omitting any one from a fixed set defeats even a decoder given every other coefficient of the entire polynomial. See `LocalMoments.least_affine` and `affine_card`.

### How the lower layer stops growing

The first two deletion grids give the mass and first-moment tests of f·h within every pivot cell, for f the parity twist and h any affine candidate. If the tests vanish, then the mass of f·h² in each cell is zero. Since nonzero ternary values square to one, each cell must contain a zero of h on the support. Thus f·h has weight at most w−M, **strictly below M**.

Test now at order m on all sets using at most r−1 coordinates outside the pivot. This uses only the top coefficients through distance r. Every such projection is zero by the improved weight bound. Each cell restriction of f·h therefore has order at least r. The cell has at most 2ʳ witnesses by stability, including at least one zero of h. The minimum weight rules out any nonzero restriction. The converse follows by multiplication. See `LocalMoments.two_tests`.

For necessity, every exchange or single deletion breaks a pin of the reference monomial. In the two-deletion, one-insertion example, equality of the two removed bits holds on exactly one of the two supports as a universal equation. These examples separate the affine hulls themselves.

### Signed recovery and adaptive counting

For **the entire signed table**, reading both highest layers through radius r suffices. Their joint cost, excluding the supplied coefficient, is

    ∑ᵢ₌₁ʳ binom(d,i) binom(m+1,i).

The readings force a common affine decoder. The difference of any two candidate tables has projected order at least m+2 and weight below 4M. It must vanish. `LocalMoments.signed_budget` produces a query tree with unrestricted processing of the answers.

The implementation `affine_hull(n, top, lead, read, radius)` uses the least set for the affine equations. `recover_signed` takes a second batch on the selected projection to recover its coefficients directly. With t ≤ r extra retained bits it reads at most ∑ᵢ₌₀ᵗ⁻¹ binom(m+t,i) additional entries, possibly below degree d−1. This gives deterministic polynomial time for each fixed r. The radius-two `recover` uses the constant shift method to stay within the least set and also compiles support counts.

Even ordinary support **counting** requires at least J(2,r) adaptive probes, with the witness D supplied. Each exchange at distance 2 through r gives a different answer from the reference and changes only its own coefficient. At two-thirds success on every instance the lower bound is ⌈J(2,r)/2⌉. See `LocalMoments.count_budget` and `random_budget`. In particular for fixed r and growing d,m, the deterministic lower bound and both recovery budgets agree to leading order. These are oracle bounds for signed tables. Reading a coefficient can itself be costly in a different input representation.

## Least fixed probes for the support and signed table

Fix the leading monomial D and its nonzero value. Write d = |D|, m = n−d, M = 2ᵐ. The input is a ternary polynomial of degree d, with at most B nonzeros. A class (a,b) deletes a sites of D and adds b outside sites, so it has binom(d,a) binom(m,b) entries. Ignore empty classes.

**The following sets suffice to recover every signed value. Each individual probe is indispensable even for distinguishing supports with supplied leading value one.** No restriction on processing time is imposed. The answers are to be read at a fixed set of indices, before looking at their values.

| Budget | Read these classes |
| --- | --- |
| M ≤ B < 5M/4 | (1,0) and (1,1) |
| 5M/4 ≤ B < 3M/2 | The preceding two and (2,2) |
| 3M/2 ≤ B < 2M | (a,a) and (a,a−1) for 1 ≤ a ≤ min(r, max(3,m)), with r = 1 + ⌊log₂(M/(2M−B))⌋ |
| B = 2ᵏM with integer k ≥ 1 | Every coefficient in degrees d through d−k except D, plus (k+1,0) |

See `LocalMoments.least_below`, `least_dyadic`, `Least.support` and `Least.signed`. The two sides of `Least` are deliberately asymmetric. Sufficiency allows arbitrary nonzero leading values. Necessity uses only value one. The earlier theorem for affine equations concerns a different output.

### The first fixed versus adaptive separation

Let i,j be removed sites and y,z the two added sites, writing site names also for their bits. Put A = D ∩ T for this exchange T. Take

    H = X(A) (i+y+z−1) (j+y+z−1).

The two polynomials H + X(T) and H − X(T) differ at just T. Each has one witness on i,j for each of the first three patterns of y,z when X(A) = 1. On y=z=1 they select opposite diagonals. Both have weight 5M/4. There are binom(d,2) binom(m,2) such probes. Adaptive interpolation below 3M/2 can still inspect at most d−1 extra top coefficients after the first exchanges. Thus the fixed cost jumps at five quarters, before the adaptive lower bound at three halves.

### A last free input can make a coefficient necessary

Suppose T has degree d−1. Write a = |D ∖ T| ≥ 3. If m ≥ a, choose j outside D ∪ T and i in D ∖ T. Put A = D ∖ {i}. The two tables

    X(A)(i+j−1) − i X(T),       X(A)(i+j−1) + (1−i) X(T)

differ only at T. Each loses exactly twice the overlap on its cancelling faces, giving weight (2 − 2¹⁻ᵃ)M. At a = 3 and m = 2 there is no spare bit. The two inserted bits y,z still give a construction. Use X(A)(i+y+z−1) and add i X(T) to one table and (i−1) X(T) to the other. Each has seven nonzeros.

When m ≥ 3 **all** degree-(d−1) terms deleting m+1 sites can be omitted simultaneously. This sufficiency argument works over every field. The moment tests give the difference order m+1 inside each pivot cell. Any changed cell therefore consumes at least 2M points of the total weight. Since both inputs weigh less than 2M and meet all M cells, a disagreement forces one changed cell, with M points of each support there, disjoint, and a common singleton in every other cell.

Every affine prediction L must be Boolean on the remaining cell as well. Test L(L−1) against the original signed mass. Only this cell could contribute, its mass is nonzero and the test degree two is less than m. Map its whole fibre to the predicted point, leaving every other witness fixed. This is affine on the support. The difference from its pushforward has order at least m. If the point was missing, that difference would have M+1 hits, forbidden by the first gap for M ≥ 8. Both tables must therefore contain the same point. See `Window.saturated` and `must_hit`.

### A single deeper fibre at a power of two

For B = 2ᵏM, equality of the k+1 full coefficient layers puts the difference at order m+k+1. If nonzero, its weight must be exactly 2B, so the two supports are disjoint. Every pivot cell now contributes at least 2ᵏ⁺¹ hits. The pure deletions test the all-zero pivot cell at one higher order. This would give at least twice as many hits in that cell, exceeding the total. See `one_deeper` and `dyadic_recovery` over arbitrary fields.

For necessity over the ternary field, split the face X(T) = 1 into its two parity classes on D ∖ T when T is a proper subset of D. The two signed tables come from adding or subtracting X(T) from X(T) times the product of 1+xᵢ on the removed sites. Each has exactly half the face. For a lower-degree T with an outside site use X(D) − i X(T) and X(D) + (1−i) X(T), choosing i in D ∖ T. The two added terms each cost at most half the budget.

### What happens to indicators at twice minimum?

On 2m+1 bits, m ≥ 1, use a selector bit to demand that either the left m bits are all one or the right m bits are all one, according to its value. This Boolean indicator has exact degree m+1 and weight 2M. Its support contains an edge along **every** direction, hence has full affine dimension. Even an arbitrary encoding followed by affine decoding needs 2m+1 ternary scalars. See `full_dimension_indicator` and `Filtration.readings_upper`. The same set is a disjoint union of two simple cubes. The obstruction is specific to the form of decoding.

## Every integer budget

The previous table extends to **all** budgets. Write 2ᵏM ≤ B < 2ᵏ⁺¹M with k ≥ 1. Read the full coefficient layers from d through d−k, excluding the supplied entry D. Of the terms T of degree d−k−1 read exactly those for which

    B ≥ (2ᵏ + 1)M − M/2ᵇ + ε,     b = |T ∖ D|.

Here ε is one if k = 1 and b = m ≥ 3, and zero otherwise. Ignore negative degrees. Below M the promise is empty. The Python functions `probes` and `size` implement the full schedule.

In Lean `LocalMoments.least_all D B` proves that this is the unique least fixed set. Apply `.support` or `.signed` to test any proposed query family by set inclusion. Sufficiency is for arbitrary nonzero leading values and necessity already holds at one.

### Why there is a threshold

Take two admissible tables agreeing in the full layers, with difference of weight W. If they differ, some term on the next layer differs, since the following distance is 2ᵏ⁺²M > 2B. Take such a term minimizing b. After the parity change, the order bound gives W ≥ 2ᵏ⁺¹M. The earlier local moment argument gives at least L = 2ᵏ⁺ᵇ⁺¹ hits of the difference in each changed cell. Each unchanged cell still costs at least two points across the two supports. Thus

    2B ≥ W + 2(M − W/L) ≥ 2ᵏ⁺¹M + 2M − 2M/2ᵇ.

This part works over any field. See `first_change` and `Window.price`.

Over F₃, pure deletions are forced by the parity pair. With b positive, an unused pivot site allows the same two polynomials as in the one-free-input construction above. Their weights are exactly (2ᵏ + 1)M − M/2ᵇ. With b = m ≤ 2 use the tilted sum, repeating the inserted site when m = 1. In all cases the pair X(D) − i X(T), X(D) + (1−i) X(T) works at (2ᵏ + 1)M.

### When the last unit matters

Now b = m ≥ 3 and the two faces meet only at the all-ones word. To remove the last unit, put a Boolean function q on the m+k+1 removed bits. It must take value zero on the all-ones word and accept exactly half the words less one. For k ≥ 2 a cubic suffices. Use one selector and a ternary sum of signed bits on the others. Two residue classes have counts differing by one. Orient the sum to put the all-ones word outside the smaller class. Select the smaller class on selector one and the complement of the larger on selector zero. The residue checks are quadratic. Then X(D) + X(T)q and X(D) + X(T)(q−1) split the T face evenly, since X(D) supplies the missing corner. See `off_by_one` and `cubic_pair`.

For k = 1 a different construction cannot win that unit either. At B = 3M−1 the bounds force one changed pivot cell. It has disjoint sets of 2M points on each side. All other cells are common singletons. The twisted difference is a minimum word of order m+2. Its projection onto a pivot of that size gives a bijection with the cube and alternating mass. Correct one side of the changed cell by subtracting its mass at the affine prediction from the other cells. The corrected table has order m. Project, undo parity and normalize. This gives a quadratic agreeing with a half-cube indicator except at one point where the value changes. It is Boolean everywhere, since q(q−1) has degree at most four on m+2 ≥ 5 bits and cannot have a single hit.

But a Boolean quadratic on four or more bits cannot have weight half plus or minus one. Split off a bit, calling the restrictions u and v. The difference is affine, so either the restrictions coincide or they disagree on at least half the smaller cube. The counts of common zeros and common ones must differ by one. The two sets are supports of the quadratics

    1 − (u−v)² ± (1−u−v).

Each nonempty set has at least one quarter of the smaller cube. If both are nonempty and the restrictions differ, both sets must have exactly that size. If either is empty the other would be a singleton, also impossible. Coincident restrictions give even weight. See `agree_gap`, `half_partition` and `Window.below_three`.

## A signed extremizer that no affine indicator lift can preserve

The two punctured faces attaining the dimension bound above expose a sharp distinction. Complement their moving bits, fix the shared free coordinates, and delete constant coordinates. The result consists of all nonempty subsets of one of two disjoint r-element blocks.

**For r ≥ 3, in any field of characteristic different from two, an affinely equivalent Boolean indicator on N bits has degree at least N−1.** This includes adjoining arbitrarily many output bits specified by affine formulas on the support. Over F₃ the degree N−1 is attainable in a suitable realization. The signed difference on the original 2r bits has degree r. Thus this extremizer cannot supply high-rank indicators by affine recoding. Other support shapes remain possible.

Here affine equivalence means each set of bits can be read by affine formulas from the other on the allowed words. If a cost-c selector cuts a larger indicator down to such a configuration, the original degree is at least N−1−c. Use this with c = m−r for the shared free bits of the exchange example. See `Petals.Chart.two_cubes`, `section_penalty` and `sharp_pair`.

### A complete degree test for any number of disjoint blocks

Use t pairwise disjoint nonempty blocks. At least one must have size three or larger. Take the nonempty subsets of one block at a time, omitting the common origin. Call an input direction active if an odd number of physical output formulas have nonzero slope on it. Let R be the set of active directions.

* Degree at most N−1 holds exactly when the sum of 2^|A| over blocks A disjoint from R equals t in the field.
* For m ≥ 2, degree at most N−m holds exactly when t is zero in the field and **each** block has at least m active directions.
* Every profile is realized by keeping each input bit and duplicating each inactive bit once. Pins can fill unused positions. In particular three disjoint triples over F₃ attain order three without any copies, while two triples cannot attain order two even after arbitrary affine recoding.

See `Petals.Chart.first`, `higher`, `replicate` and `realize_high`. The assertions concern N minus the degree, so the number N of output positions may change.

For a proof let h be a physical output. Its affine extension has h(h−1) zero on the punctured block of dimension at least three. A quadratic cannot hit the missing point alone, so h is Boolean at the origin too. Every step in a direction with nonzero slope toggles the output. The parity of the output word therefore has one common initial sign and changes precisely in active directions. The parity sum over a full block is zero when it has any active direction. Otherwise it is 2^|A| times the initial sign. Remove the initial sign once per block to get the first test.

For order at least two, fix one private bit to zero. This changes only the sum on its own block. The total must stay zero. A block with no active bit would lose half its nonzero mass, so all block sums must vanish. This forces t to be zero in the field. Fixing every active bit of one block to zero detects that block, proving necessity of the active count. Fewer fixings leave an active bit in each block, proving sufficiency. Affine maps in both directions preserve vanishing order on the projected masses.

The size condition matters. On two pairs of bits let a and b count the selected bits in the respective blocks. Adjoin a+b−1 and a−b−1 modulo three. On the allowed points these are Boolean. At the missing origin both give 2. The resulting six-point indicator on six bits has order two after twisting, as the finite check below verifies.

## Which signed tables come from indicators?

There is an exact test on **any** finite support, without a weight hypothesis. Let g be a signed table over a field K of characteristic different from two. Its nonzeros are ±1, automatic over F₃. We want an indicator on possibly more bits, in affine correspondence with the support of g, such that projecting its parity-twisted masses gives g. This is stronger than preserving only the zero set or the order.

List the affine K-valued functions taking values in {0,1} on the support. Write each column of values on the support over the **binary** field. Make a target column with a one precisely at each negative entry of g.

**An indicator realization exists if and only if the target is in the binary span of the columns.** Equivalently, on every subset where all columns have even sum the number of negative signs must be even. A single violating subset rules out all affine recodings, regardless of how many outputs they add. See `SignCode.checks_iff`, `Realizes.checks`, `signed_iff` and `ternary_iff`.

Necessity follows because the negative signs are exactly the parity of the output bits. For sufficiency, keep every input bit. Subtract their parity from the target over the binary field. This stays in the span, since the original bits are legal columns. Realize the remainder with a subset of a column basis and attach those readings as output bits. At most one extra bit per support point suffices. Projection in both directions preserves all vanishing orders on the signed masses and the number of witnesses (`Realizes.order`, `Realizes.weight_eq`). In particular, order at least m gives an indicator of degree at most N−m in the resulting N variables when m ≤ N.

### A connectivity shortcut

Enlarge the support to all points where **every** legal reading remains Boolean. This contains its degree-two closure, by testing h(h−1) for each reading h. Join points differing in a single bit. If the original witnesses lie in one connected component of this larger graph, the test reduces to ordinary **binary affine interpolation** on the input bits. Every legal column toggles along a given direction either on every edge or on none, according as its K-slope is nonzero or zero. Subtract the corresponding binary linear form. The remainder is constant along paths, so the column restricts to a binary affine form on the support. Conversely the coordinate columns and the constant one are always legal.

Consequently any successful realization can now be replaced by pins and copies alone (`SignCode.connected_iff`, `copy_iff`). Two punctured triples give a concrete negative certificate. In each triple take the two singleton words on its first two coordinates and the word with both selected. Together these six words have even sum on every binary affine column, yet the signed difference with parity has three negative entries there. With two pairs the previous six-point example instead requires extra affine readings.

### When do four witnesses suffice?

There is a sharp shortcut independent of the dimension. Assume the characteristic of K is different from two. Above **11/16 density** in the Boolean cube, every legal K-affine reading is binary affine on the support. Thus a signed table has an indicator realization precisely when every four support words with XOR zero contain an even number of negative signs. One failing quadruple excludes every affine encoding. See `SignCode.interpolate`, `dense_iff` and `four_iff`.

Here is why the support threshold is higher than the threshold for binary interpolation alone.

1. For a legal affine reading h, let E be the words on the whole cube where h fails to be Boolean. This is the support of h(h−1). It has density below 5/16. The sharp gap for degree two gives density at most 1/4.
2. Call a direction active when its slope is nonzero. A square on two active directions must contain an error. Otherwise both parallel edges in the first direction toggle, in opposite senses, contradicting the common nonzero slope. Every such square therefore has **exactly one** error by averaging.
3. At a good point subtract, in the binary field, the parity of the active inputs from the output bit. This quantity is unchanged along each good edge. Pick an active direction i. For every location in the other coordinates, use the value at either good endpoint of the i-edge. On any active move j there is a good j-edge between the two fibres by step 2. On an inactive move both endpoint values and validity are unchanged. The chosen value is therefore constant. The argument includes the case of just one active direction by assigning a default to entirely bad fibres. A constant reading is immediate. This proves binary interpolation directly, with no connectivity assumption on the original witnesses.
4. The four-word condition is the Freiman homomorphism condition of order two on a subset of the binary vector space, in the terminology of [Gowers and Milićević](https://arxiv.org/pdf/2002.11667#page=2). Above density 2/3 every three translates of the support intersect. Thus for any displacements a,b there is a path with consecutive steps a,b on the support. The output difference on a pair depends only on its displacement by the four-word condition. The path shows this dependence is additive, hence linear. Evaluation at any one point fixes the constant. This elementary extension argument is `Four.binary`. The bridge from K to the binary field in steps 1–3 is essential.

**Sharpness.** On four bits take g(x) equal to the weight of x modulo three. It is positive at weights one and four and negative at weight two, giving 11 words. The reading g−1 is legal and gives exactly the desired negative column. The full word, the pair {0,1} and the two singletons {2} and {3} have XOR zero but exactly one negative sign. Thus the four-word check alone would incorrectly reject this realizable table at equality. See `SignCode.sharp_density`.

### Agreement at a missing point

For an affine map from any parameter cube into the original cube, count parameter words with multiplicity. Suppose **more than 3/4** map to witnesses. Every legal reading stays Boolean on the entire parameter cube because the error polynomial has degree at most two and weight below its minimum. If the signs are realizable, a single global extension of the negative column is binary affine on all such cubes simultaneously. Indeed, represent the column as a binary sum of legal readings and extend each to the whole ambient cube by the indicator that it is nonzero.

If a binary affine prediction is correct on witnesses accounting for **more than half of all parameter words**, it must agree everywhere with the extended column, since distinct affine functions differ on at least half the cube. Two such predictions must coincide wherever their maps agree, even over a missing witness. The maps may have different dimensions and need not be injective. See `SignCode.coherent_extension`, `Predicts.forced` and `Realizes.dense_overlap`.

The two punctured pairs above have density exactly 3/4 in their respective planes. Their signed difference is realizable despite forcing opposite extrapolations at the missing origin. The strict majority threshold also matters. On a full cube the zero function and a nonconstant coordinate agree on exactly half the words.

### Reproducing a certificate

Above density 11/16 the solver skips column enumeration. Read one edge per direction to get a candidate slope vector, fix the constant at the first witness, then check every sign. If two words have the wrong difference for their displacement, split off one coordinate. Find a two-step path with those displacements using the intersection of three translates. Disagreement across the two long pairs gives a violating quadruple. Otherwise one of the shorter pairs must disagree with the candidate. A unit pair can be compared to its original edge. This takes O(n|S|) word operations with n-bit masks and constant-time table lookups, including the final search for an obstruction. The Lean results establish the criterion and guarantee four witnesses suffice. The Python implementation is tested separately.

`sign_code.synthesise(n, table)` takes the desired signed masses over F₃ as a dictionary from n-bit masks to nonzero values. It returns affine rows (constant first) or an inconsistent subset of the support. Set `copies_only=True` to test only the coordinate and constant columns. On smaller supports the implementation branches on each independent affine input row and prunes non-Boolean values on dependent rows. Thus a support of affine dimension r needs at most 2^(r+1) candidate columns. The library search can be exponential. Binary elimination is polynomial in the size of the library.

## When extension counts bias a query

Fix a pivot Y of m visible bits. Every visible world has at least one witness extending it. Write k(y) for the number of such extensions and let q be any Boolean query on the visible bits. Compare one vote per world with one vote per witness. The same independent bias on each visible coordinate applies in both calculations. A witness inherits its visible world's prior weight.

`ExtensionCount.fromCells` passes the actual finite sets of extensions to [the witness probability theory](../witness-weights). It uses `QuantaleWeakness.bennettWeakness`, the cardinality of an extension, once per observation. Counting ordered pairs in the extension would square the count. Here the prior weights are summed over distinct witnesses.

**Whenever these two answers can differ under a full-support product prior, a discrepancy can already be seen by fixing some visible bits and making the others fair and independent.** For the following table take a nonzero signed ternary table with pivot Y, M = 2ᵐ and weight w. The number of fair bits needed is bounded independently of m at any fixed ratio below two.

| Condition | Fair bits sufficient to expose a discrepancy |
| --- | ---: |
| w = M | No discrepancy is possible |
| w < 3M/2 | 2, sharp |
| w ≤ 3M/2 | 4 |
| w < (2 − 2⁻ʳ)M, r ≥ 1 | 2jr, where j is the least integer with 3ʲ ≥ 2ʳ |
| w = 2M | All m can be necessary even for indicators |

The bounds apply to a discrepancy when one exists. A face with a discrepancy conversely implies one for some strictly interior prior. It suffices to approximate every pin by a sufficiently large finite odds ratio. See `ExtensionCount.preserves_iff`, `stable_iff`, `endpoint_iff`, `thin_iff` and `twice_global`. The table limits how many bits have to stay free in a certificate. Finding the right pins may still require an exponential search in m.

### Why fair coins suffice

The earlier `WitnessWeights.safe_iff_quiet` says that on full support the averages agree under every independent prior precisely when no coordinate can influence both q and k. The input witnessing influence can differ between the two functions. Take a face of minimum dimension with a common influence i. Let N be its size and form the integer

    E = N ∑ qk − (∑ q)(∑ k).

The change in probability is E divided by N ∑ k. With no common influence, E is zero by splitting on a bit and applying induction. In the minimal conflicting face both halves along i have zero error. Each function changes on exactly **one** edge parallel to i. Indeed a changing q-edge and a changing k-edge must be opposite in every other bit. Any agreement would allow one more pin. Fixing either edge now determines the other one.

Write Δq, Δk for the values at the zero end minus the values at the one end of those respective edges. Expanding E across the split gives E = Δq Δk, which is nonzero. Moreover the top multilinear coefficient of k on this face is ±Δk. See `FairTest` and `FairError`. This reasoning applies to arbitrary positive counts. The field only enters the dimension bound.

### How many digits of the count matter?

Retain r extra bits by affine recovery. On the projected support membership is the nonzero test on a ternary polynomial g of degree at most r. Therefore k(y) is the sum of those tests over the extra bits. If the count is between 1 and 3ʲ, a nonzero difference between two counts cannot be divisible by 3ʲ.

Every integer-valued test of a degree-r ternary polynomial has multilinear degree at most 2jr modulo 3ʲ. The underlying cyclic difference bound is a special case of [Clark and Schauz, Theorem 4.7](https://arxiv.org/pdf/2201.02763#page=16). In this case two successive differences of a function on three residues yield a constant plus three times another function. After 2j+1 differences the result is zero modulo 3ʲ. To compose the test with g, add its monomials one at a time. Each new difference can require at most r more input bits. A bit left unused cancels the alternating sum. Summing over the extra bits preserves divisibility. See `cyclic`, `residue_dvd`, `counts_dvd` and `Minimal.error_dvd`.

Consequently a minimal face has dimension at most 2jr. In particular at w ≤ 3M/2 we have r ≤ 2 and k ≤ 3, so one digit suffices. Ignoring higher digits in general fails. With two visible bits y and two extra bits z, the polynomial y₁y₂ + z₁z₂ has counts 1,1,1,4. The first ternary digit is constant.

### Exact changes below three halves

Here the counts are one or two. The doubles are the level set of an affine ternary prediction. Along a direction that changes the count, the slope is nonzero and both ends of a parallel edge cannot be doubles. At the minimal face all the unchanged edges therefore have counts one and one. The changed edge has counts one and two. Thus ∑ k = N+1 and |E| = 1. The absolute probability change is **1/6 on an edge or 1/20 on a square**.

For the sharp example, require four bits to sum to zero modulo three, observe the first two bits, and ask whether both are zero. The counts in binary order are 1,1,1,2. Every edge is unbiased. The full square gives probabilities 1/4 and 1/5. Lean checks the example directly in `FairCorners`.

### Failure at twice minimum

Use one selector to require either all m visible bits or all m hidden bits to be one. This indicator has degree m+1 on 2m+1 bits, and 2M witnesses. Each visible world has one witness except the all-ones world, which has M+1. The query singles out the all-zero world. On every proper face the query or the count is constant. On the full cube the probability changes from 1/M to 1/(2M). This proves the claimed obstruction in all positive dimensions.

For the signed difference of two disjoint m-site monomials with m ≥ 2, the exceptional count is M−1 and the weight is 2M−2. Again every bit must be left free. Thus linear growth in r is necessary along the sharp dimension steps. Whether the quadratic upper bound in r can be improved remains open here. See `OppositeCorners`.

### Finding a smallest certificate

`fair_faces.smallest(answer, counts)` returns a minimum-dimensional face or `None` if every product prior is safe. For each coordinate, mark the parallel edges where the query changes and run a multi-source breadth-first search in the cube of these edge positions. Stop at an edge where the count changes. Two edges at distance h fit in a face of dimension h+1, and every conflict arises this way. The minimum over all directions gives a face to which the proof applies. This costs O(m² 2ᵐ) mask operations on the explicit tables and O(2ᵐ) storage. `interior` replaces its pins by finite odds and verifies the sign of the change with exact rational arithmetic.

## Independent finite checks

Run `python3 -B check_small.py` and `python3 -B check_systems.py` in this directory with Python 3.10 or later. No third-party libraries are used.

* On up to six bits, an exact multilinear coefficient transform and a separate generator of block partitions, residues and flips give identical sets of 4,704 indicators in the open interval. At second weight 3,696 use four checked bits and 304 use five.
* For affine systems, normalize a column basis to the identity, orient each other nonzero column by complementing its bit, and enumerate remaining column multisets and all targets. The ranks are 1 to 3, the respective upper bit counts are 10, 12 and 10, and the lower counts are 2r + 2. Unused bits factor out. These are 2,037,495 normalized cases including infeasible targets and possible equivalent systems. Of 36,084 in the open interval, 15,183 have second weight, split 10,206 and 4,977. The recognizer recovers the check directly from the solution columns and verifies its full support.
* `python3 -B check_ranks.py` includes zero columns and every rank through seven bits. The 3,279,863 normalized cases recover the first three levels when present, the upper limit, and the complete open-interval spectrum.
* `python3 -B check_fields.py` solves the signed moment equations by row reduction for selected primes and all strict-interval cases on four or five bits of orders two and three listed in the script. It checks all 57,504 admissible pivots of 10,384 tables up to scaling. A separate histogram check tests 3,394,807 normalized affine coefficient and target cases over fields of orders 2, 3, 4, 5, 7, 8, 9, 11 and 25, in dimensions up to 8, 10 or 12 depending on the field.

* `python3 -B check_layers.py` compares the same 10,384 signed tables with independent generation by oriented layers and output columns. The tables agree exactly up to scaling. It also checks 1,430,611 affine reads by enumeration. At n = 5, m = 2 there are 2,560 ternary supports of size five, of which 2,080 survive over the field of five elements. None of the 160 ternary indicator supports survive.

* `python3 -B check_counting.py` independently tests 2,800 compositions and 25,200 weighted instances over seven cyclic groups, including observations, signed weights, infeasible patterns and 1,598 feasible patterns of zero prior mass. It enumerates the physical assignments directly.
* `python3 -B bench_counting.py` measures exact integer totals and all marginals with distinct labels, unit columns and target zero. One Python 3.10.12 run gave 33.73 μs for the shared sweep versus 3,207.80 μs for direct enumeration at 12 labels. At 64 labels the sweep took 192.45 μs versus 3,676.27 μs for repeating the table pass per bit. Direct enumeration won at four labels, 6.24 μs against 11.52 μs. These are medians of five batches and timing depends on the machine. The output sizes at 4, 12 and 64 labels were 7, 25 and 141 bits for the total.

* `python3 -B check_interpolation.py` compares the local readings with a full Boolean Möbius transform. It checks every input for every nonzero top monomial of the 10,384 signed tables and 4,704 ternary indicators above, plus 360 generated minima. The ternary cases also check recovery with a seed and compilation to a weighted counter.

* `python3 -B check_queries.py` enumerates arbitrary anchored graphs before testing degree and the pivot. Exact minimax over all adaptive deterministic trees reproduces both query bounds for eight dimension pairs through six bits. It also checks the six-coin strategy against every surviving input.

* `python3 -B check_binary.py` constructs the actual linear encoders using `binary.py`. It checks all 1,100 simple labeled graphs on zero through five vertices for 18 nonuniform biases and a fair control. It compares 19,800 recovered answers to direct independent-set counts, and fully enumerates 63,896 codewords across ten small graphs as a separate test of path elimination. On the ten-vertex complete graph it also checks four biases on an encoder with 833 inputs and 1,665 outputs. The oracle emulator enumerates vertex assignments and has exponential cost in the vertex count.

* `python3 -B check_states.py` compiles all 57,504 nonzero top monomials of the 10,384 signed tables with `layer_count.py`. Of these, 4,896 charts use an extra residue column. Exact support, totals and all unnormalized marginal pairs agree with direct enumeration. It also checks 40,416 seeded ternary charts, 1,899 charts of additional minima and oriented layers, and binomial probabilities and marginals on 127 and 384 bits. Rational elimination checks the two-bias rank identity at all 76 balanced cuts of the sharp examples and 1,016 cuts of arbitrary tables. Setting both local probabilities equal collapses the transformed table to a constant.

* `python3 -B check_order.py` compares `read_order.py` with direct sets of suffixes and a subset recurrence minimizing over all permutations. It checks 294,383 cuts on 289 instances, including signed columns, even and odd repetitions, pins, free labels and infeasible targets. The optimum histogram is {0: 6, 1: 1, 2: 2, 3: 171, 4: 99, 6: 10}. Another 6,144 cuts test eight cyclic groups. On 366 wires in the triplicate family the grouped maximum is six and the split cut has 5·2¹¹⁸ live states. These last numbers come from subset-sum distributions.

* `python3 -B check_endpoint.py` enumerates 53,600 ternary Boolean indicators at the endpoint through six bits and 12,736 signed tables modulo scaling for (n,m) = (4,2) and (5,3). It checks 474,168 pivots, 158,816 with triples. The affine dimension reaches m + 2 for 30,240 indicators and 11,056 signed tables. Elimination on monomials finds that quadratic equations suffice in every tested case. The affine projection alone gives a quadratic **inequation**, which by itself gives an equation of degree four.

* `python3 -B check_spins.py` executes the finite proof above, comparing packed ternary arithmetic with direct evaluation for every linear mask and every representative. It tests the weight of each surviving extension independently. It also checks quadratic closure and counts the affine reads for each active endpoint representative.

* To check the optional hint generator, run `python3 -B spin_certificate.py DIR` with an empty output directory. The generated `SpinCatalogue.lean` and `SpinHints.lean` should match those in the WitnessRigidity module directory. The build and kernel replay use only the checked-in sources.

* `python3 -B check_golay.py` verifies the matrix identity, enumerator, polynomial identity, pair distances and absence of copy pairs in the sharp example. It independently computes indicator degree eight by Möbius inversion on all 4,096 inputs.

* `python3 -B check_equations.py` enumerates vanishing quadratics up to scale in all 18 small active classes. The conference case has 121 such nonzero directions. It reconstructs the interpolation data and counts the zero triples in each of 243 normalized colorings. Exactly 20 colorings attain the lower bound of two. The data printed by the program are the constants used in `SpinEquations` and `TwentyTriples`.
* `python3 -B check_observations.py` computes interpolation degree by growing a linear basis of readings and their products. It checks all 144 origin and layer pairs through eight bits over four prime fields, 6,455 signed moments, 400 independent products with redundant observations and two failure controls per field.
* `python3 -B check_closures.py` compares the minimum separating degree from the box systems with elimination on full Boolean evaluation tables. It checks every E and target through eight bits over fields of orders 2, 3, 5 and 7. All 32,776 answers agree. Restricting to symmetric polynomials misses the minimum 5,457 times. Requiring a constant nonzero value on the whole target without taking exchange derivatives misses it 3,982 times.
* To check the executable Lean solver against full tables, run `lake env lean --run ../../tools/witness-rigidity/ClosureExamples.lean > closures.txt` from the Lean project, then `python3 -B ../../tools/witness-rigidity/check_closures.py --compare closures.txt`. This checks 3,336 entire closures including every set of layers and every degree from zero through n for n ≤ 5. The comparison uses the full Boolean table independently of the box recurrence.
* `python3 -B check_separators.py` verifies 12,850 grid round trips. It evaluates all 16,388 returned separators for every set of layers and target outside the set through eight bits over the four fields. The checks include forced zeros, an explicit nonzero assignment, degree recovered from every truth table by finite differences and optimality by comparison with full matrix ranks. Another 862 examples through sixteen bits cross-check degrees with the constant-target recurrence.
* `python3 -B bench_closure.py` compares the constructive grid search with elimination on full Boolean tables for E given by weights congruent to 0 or 2 modulo five. One run at n = 10 over the ternary field used at most 27 grid points versus 1,024 cube points. Times were about 0.9 ms and 420 ms respectively. The full method won at n = 2. At n = 80 the grid search alone produced 5,737 terms across the separators in about 3.3 s with at most 972 grid points. These are sample Python timings. In the largest cases only the example assignments are evaluated.
* `python3 -B check_bands.py` checks all 179 nonempty parameter triples 0 ≤ c ≤ 4, 0 ≤ n ≤ 7, 0 ≤ w ≤ n. The dynamic program counts ordered formula trees by profile, including multiplicity from the two gate labels and all outside sign choices. It checks the total against the Catalan formula. For c = 4, n = 6 it finds zero full single-layer trees among 33,456,783,360. At n = 7 it finds 2,119,680 among 726,490,152,960. A separate truth-table calculation prints each weight-two witness and the outside pairs giving each residual function. Each hexadecimal table uses x as the low input bit.
* `python3 -B check_thresholds.py` checks all 568 budget pairs over c = 3, 4 and 0 ≤ n ≤ 7 with both prices from 0 to n + 1. It compares with all attainable profiles, then checks every fiber of all 205 generated witnesses by truth tables. A further 244 boundary tests go up to twelve outside bits. For 1,500 seeded boundary cases with up to 349 block leaves a tree traversal checks both prices.
* `python3 -B check_histograms.py` prints the full multiplicity tables on two, three and four block leaves and checks that the witness fibers are subcubes. It enumerates ordered tree shapes, gate labels and block positions, suppressing signs because they permute input rows. At c = 4 it finds 8,768 full trees among 46,126,080 and precisely six histograms. All attainable histograms agree with binary word generation through c = 4. Integer log and collision scores, including the stability gap, are checked for all 16,383 words of length through 13, and sorted partial sums through length nine.
* `box_fibers.py` compiles explicit subcubes or computes a probability on the original tree. `python3 -B check_surplus.py --bench` checks 5,736 fibers on 710 trees against independent truth tables and rational weights. It checks sharp ranks in characteristics 2, 3 and 5, and the inclusion fooling sets, through s = 7. The optional benchmark times queries after compilation. With s = 8 the second family above used 58,975 satisfying rows, 255 signed terms or one tree traversal. In one run those took 81.4, 5.29 and 0.082 ms respectively. At s = 4 direct rows and signed terms both took about 0.19 ms. These timings depend on Python and the choice of arithmetic.
* `python3 -B tribes.py 10 5` reports the exact partition size. Add `--show groups` for the symbolic intervals or `--show bits` for the disjoint bit patterns. `python3 -B check_tribes.py` verifies 6,177 intervals on all group patterns through s = 14 for three tree shapes, tests exact rational dual inequalities on all 152,802 physical boxes across 12 small instances and independently minimizes seven by exact cover search.
* `python3 -B tribes_products.py 15 2 2` compares separate and joint compilation. Add `--show bits` to print the 61 subcubes. `python3 -B check_tribes_products.py` checks all 1,023 ordered compositions through ten groups, 72 physical products through 12 bits and 3,375,432 dual inequalities. At width 15 with eight two-group factors the formulas give 4,294,967,296 terms separately and 13,845,841 jointly. These are counts, with no need to materialize either list.
* `python3 -B check_traces.py` recomputes the two local tests from the conference matrix, verifies separation degree on the full triple set and after each single-symbol omission, and checks all 33,824 diagonal words for one to three copies. Eliminating the full quadratic evaluation matrices on the good words, including mixed monomials, gives nullities 5, 10 and 15.
* `python3 -B check_errors.py` checks the six moment certificates, all 729 unnormalized affine colorings, all 55,696 pairs of attainable two-equation histograms and the odd constructions through fifteen blocks. Eight of the histogram pairs achieve the minimum 24.
* `python3 -B check_priority.py` compares the least summary with direct deletion on 149,796 cases, covering all ordered truth tables on three states with up to five constraints and k from zero through three. It checks 3,840 seeded block instances over four fields against explicit dual enumeration, overlapping merges and deletion counts. Another 1,020 cases test sharpness with private witnesses.
* `python3 -B check_corners.py` enumerates affine equations, admissible readings and signed two-variable substitutions on all eleven homogeneous endpoint representatives and 58 choices of reference sign. It checks 1,136 distinct intersections of surviving holes counted separately by chart and verifies both exceptional pairs of rectangles.
* `python3 -B check_priority_degree.py` tests all 43,008 combinations of allowed monomials and nested downward sets on three variables. Of these 19,360 are realizable. It also checks all 4,096 signed substitutions from a four-bit residue test and all 32,768 from the five-bit boundary example into three variables, giving 38 and 128 distinct relations respectively.
* `python3 -B check_mixed.py` enumerates all domains reachable from the cube by intersecting homogeneous binary and ternary equations through six variables. Translation by a common solution suffices, and one violated equation per step suffices. The exact maxima for n = 0,…,6 are 0,1,2,4,5,7,9. At n = 6 there are 77,613 domains. A separate construction evaluates the actual seven-bit constraints on all their chain witnesses through n = 128.
* `python3 -B check_block_trees.py` compares the charge rule with an independent search over available constants on every ordered branching tree through eight leaves. It also checks the two mixed examples and rectangle closure for 2,883 selections across 145 assemblies and demands through three leaves, modulo outside order and signs.
* `python3 -B check_block_tradeoff.py` tests 55 boundary constructions through ten block leaves, with 161,304 source assignments and affine ranks in characteristics 2, 3 and 5. Splitting a guard and tying inputs with either sign gives 268 tight cases with two identifications. All 672 further ties tried where the information bound still permits equality lose outcomes.
* `python3 -B check_filtration.py` checks all 88,573 nonzero degree-at-most-two tables on four bits up to scaling and all 32,160 weight-13 degree-at-most-two tables on five bits up to scaling. It recomputes all pivot profiles for 469 and 20 orbits under bit flips and permutations (1,804 and 136 pivots). All 19 pivots of the sharp seven-word example attain equality at rank three. The split example tests tightness with lost cancellation. The five-bit family includes cells of size four at 13/8.
* `python3 -B check_bias.py` checks 442,865 cuts of 88,573 nonzero four-bit quadratics up to scaling. Among the 4,348 passing the density threshold the largest width is six. It also checks 352 tables up to ten bits with exact rational weights. A 512-bit dense square minus one uses three states at peak and 1,533 nonterminal states. The sum of twelve independent products reaches 4,096 states with all left endpoints first. In general the latter width is at least 2ᵏ for k products because the remaining linear coefficients reveal every prefix bit.
* `python3 -B check_syndrome.py` enumerates all admissible affine outputs for 169 nonempty one-sum instances (3,526 readings) and 855 nonempty two-sum instances (140,052 readings). The latter run includes all five-column multisets of zero and four normalized ternary directions with every single target. The test compares the mixed derivative on every assignment, the output on every word and weighted counts with and without control trimming. It also checks 128 random predicates and both selector optima through three components.
* `python3 -B check_affine_inference.py` tests both inference procedures on all 4,348 sparse four-bit tables up to scaling, including 89,384 admissible affine readings. It also checks 210 unrestricted random tables through five bits. A product of two affine factors on 512 inputs with two additional residue outputs uses two fixed bits and ten branches. Independent one-dimensional scans confirm its 817-bit weighted count.
* `python3 -B check_probe_recovery.py` checks the exact query set, every point value and a weighted count for all 8,265 leading terms of the 2,361 qualifying four-bit tables up to scaling, and all 208,960 leading terms of 32,160 five-bit quadratics of weight 13 up to scaling. On 76 bits with degree 32 it recovers a product with 29,320,310,074,030 witnesses from 492,480 additional coefficients and verifies the biased count by a binomial sum.
* `python3 -B check_probe_optimal.py` independently transforms the two truth tables for each of 792 single-coefficient separations through eight bits, with D the first d bits by symmetry. It checks every exchange, both weights and all three randomized outcomes.
* `python3 -B check_rank_scale.py` checks 107,389 choices of a four-bit support and order, including 21 maximal-dimension cases requiring bisection. Direct moment matrices test all 1,804 leading terms of the 469 quadratic orbit representatives, plus 350 unrestricted random tables through nine bits. The 33 exchange shapes reach equality through rank 12.
* `python3 -B check_probe_budget.py` compares affine dimensions and all point values at 151 pivots of qualifying four-bit quadratic representatives for radius three, plus 30 shifted exchanges with signed copies through rank six. With d = 10, m = 12 and r = 4 the reference count forces 133,320 probes, the least affine set has 133,990, and the signed decoder uses 621 additional entries on the rank-four example. The radius-two test above also exercises the shared elimination routine.
* `python3 -B check_probe_schedule.py` checks all 3,129 admissible integer budgets up to the cube size through eight bits, and truth-table transforms of 2,259 single-coefficient adversaries. It checks uniqueness on 63,556 signed tables with leading value one, across all pivots through three bits and one four-bit quadratic pivot. It checks twelve last-class prices through fifteen bits, exhausts 177,147 four-bit quadratics, and verifies the selector dimension through m = 9.
* `python3 -B check_petals.py` measures physical parity moments for 7,632 duplication profiles over three primes. It exhausts the affine readings on two triples over F₃ and F₅ and a pair and triple over F₃. The two-pair example has order two, beyond every duplication profile on that input.
* `python3 -B check_sign_code.py` checks all 6,650 nonzero signed tables through three bits, including 144 that require more than copies. Among four-bit ternary quadratics up to scale, all 1,548 tables of weight four through six admit indicator realizations. Of 2,800 tables of weight seven, 2,160 have a parity obstruction. The program checks the inconsistent subsets against a separate affine enumeration and recomputes physical parity moments after successful synthesis.
* `python3 -B check_dense_signs.py` directly enumerates the legal ternary readings for all 2,517 four-bit supports above 11/16 density. It checks all binary affine targets plus single-site and seeded random patterns. The solver returned 80,693 realizations and 51,043 four-point certificates. Among four-bit affine readings Boolean on at least 11 words, 32 over F₃ and none over F₅ or F₇ failed binary interpolation. All failures were at exactly 11 words.
* `python3 -B check_fair_faces.py` compares all 1,679,616 three-bit Boolean query and positive count profiles with counts at most three. It checks all 27 fair faces, all 27 interior odds choices from {1,2,3}, and the minimum dimension from the graph search. It finds 14,532 safe profiles. The other minimum dimensions are one for 1,656,876 profiles, two for 8,112, and three for 96. It also checks the cyclic digit bound at and one block above the degree threshold on 18 examples, plus both opposite-corner families through twelve bits.

## Context and attribution

The [OpenGoat discussion](https://opengoat.com/c/pnp/t/9a5971858b47f4558769e230b393d9ccf8690e74ff6a7dbebad19242c20e3cc4) includes anItalianGeek's ternary argument and TheLarkInn's arbitrary-field first-moment residual. The [certificate statement](https://opengoat.com/c/pnp/t/96314042c9e2aab61a32c6fe84261a1b03228a0f87b6e612ff97993d0d3156a9) concerns the first gap. OpenGoat verified a separate proof by hansontang. The local development gives an independent Lean implementation and extends the argument with the second-moment analysis above. For background on the minimum see [Bishnoi, Clark, Potukuchi and Schmitt](https://arxiv.org/abs/1508.06020). No priority claim is intended.

The distinction between two weights of one code and the union of supports of a two-dimensional subcode is important. [Beelen and Datta](https://arxiv.org/abs/1706.02114) address the generalized weights. Related next-to-minimal weight work includes [Carvalho](https://arxiv.org/abs/1306.4727) and the [later determination for products of subfields](https://doi.org/10.1016/j.ffa.2020.101775). The two-element subset of a field of odd characteristic is never a subfield.

## Reproduction

The modules use Lean 4.34.0-rc2 with Mathlib at `85e3a25e006c35636f0e53b0e9296caca2685bc0`. In the configured `lean/mettapedia` workspace run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.Boundary Mettapedia.Combinatorics.WitnessRigidity.ThirdWeight Mettapedia.Combinatorics.WitnessRigidity.TernarySpectrum Mettapedia.Combinatorics.WitnessRigidity.MarginalQuery Mettapedia.Combinatorics.WitnessRigidity.Anchored Mettapedia.Combinatorics.WitnessRigidity.OneBias Mettapedia.Combinatorics.WitnessRigidity.SharedSupports Mettapedia.Combinatorics.WitnessRigidity.BernoulliReduction Mettapedia.Combinatorics.WitnessRigidity.SharpStates Mettapedia.Combinatorics.WitnessRigidity.Triplicate Mettapedia.Combinatorics.WitnessRigidity.ThreeExtensions Mettapedia.Combinatorics.WitnessRigidity.Differences Mettapedia.Combinatorics.WitnessRigidity.TwoCopies Mettapedia.Combinatorics.WitnessRigidity.ClosureAlgorithm Mettapedia.Combinatorics.WitnessRigidity.ClosureRanks Mettapedia.Combinatorics.WitnessRigidity.PrescribedWeights Mettapedia.Combinatorics.WitnessRigidity.CollisionGap Mettapedia.Combinatorics.WitnessRigidity.LinearProducts Mettapedia.Combinatorics.WitnessRigidity.SevenMaximum Mettapedia.Combinatorics.WitnessRigidity.BlockRank Mettapedia.Combinatorics.WitnessRigidity.SharpSeven Mettapedia.Combinatorics.WitnessRigidity.AllProbes Mettapedia.Combinatorics.WitnessRigidity.PuncturedCopies Mettapedia.Combinatorics.WitnessRigidity.ConnectedSigns Mettapedia.Combinatorics.WitnessRigidity.WitnessProfile Mettapedia.Combinatorics.WitnessRigidity.FairCorners Mettapedia.Combinatorics.WitnessRigidity.OppositeCorners Mettapedia.Combinatorics.WitnessRigidity.FourSigns
lake env lean ../../tools/witness-rigidity/GapStatement.lean
lake env lean ../../tools/witness-rigidity/AllAxioms.lean
lake env python3 -B ../../tools/witness-rigidity/replay.py
```

The Python command also works from an independent project with that Mathlib revision when given the path to `replay.py` in this repository. It recompiles the selected dependencies into a temporary directory, checks the axiom lists, and uses `leanchecker --fresh` on their combined import closure. To focus on one audit, pass its module name, for example `FieldAudit`. The default covers all audit files in this directory.

For the first gap alone, `export_gap.py` combines the checked sources and the three-part statement in a single file with Mathlib imports. In a Lean 4.36.0 project with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, set METTAPEDIA to this repository's root and run

```sh
python3 -B "$METTAPEDIA/tools/witness-rigidity/export_gap.py" > SupportGap.lean
lake env lean -o SupportGap.olean SupportGap.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker --fresh --verbose SupportGap'
```

The exported theorem is `OG.S5014c065806e391d13603408ef3a5130`. The axiom audits for both versions use only propositional extensionality, classical choice and quotient soundness.

In this directory run the 45 finite checks with

```sh
for f in check_*.py; do python3 -B "$f" || exit 1; done
```

The [signed-face enumeration](signed-faces) has its own separate commands. To typeset the report, use `typst compile Rigidity.typ` with Typst 0.14, Lato, Libertinus Serif and DejaVu Sans Mono.
