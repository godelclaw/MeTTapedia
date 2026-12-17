# Yang-Mills Lean Lane

This directory follows Ben Goertzel’s route from the finite Wilson law
through renormalization to clustering at a physical stopping scale.
The proposal in v14 to extract operators through canonical dimension
sixteen is an AI-developed refinement. A full proof must control the
generated action, transport clustering back to fine scales and construct
a nontrivial continuum theory with a spectral gap.

The finite-coordinate repairs use hypercubic quotients and boundary
cochains. Their conditioning and their relation to actual integrated
Wilson weights are separate mathematical questions.

### Testing extraction on a generated interaction

[Appendix M](../../../../../papers/benxiv/goertzel_ym.pdf#page=947)
isolates a disk contribution and tests the full first plaquette
marginal separately. The marginal action has a nonzero remainder
after any finite Taylor subtraction for `0 < β ≤ 2^(-384)` and
`β ≥ 2^22`. In the first interval the paper bounds the change in the extracted
remainder due to a local tag by `2^(-52j)` times its input price after
`j ≥ 1` further steps, with full cycle balls. The identity increments
on matched boxes agree per site up to `4096 · 2^(-287 ceil(h/8))`.
This controls one change through an arbitrary finite history.

[WilsonHistoryExpansion.lean](WilsonHistoryExpansion.lean) checks the
deletion, analytic coefficient and summation estimates.
[WilsonExtractionResponse.lean](WilsonExtractionResponse.lean) checks
the actual two-layer Haar integral, the tilted and doubled derivatives,
and the independence test for conditional means. The lattice
instantiation and the character argument are analytic.
[The calculation](../../../../../tools/yang-mills/averaged_extraction.py)
checks the ordered paths giving the leading normalized plaquette
trace `3β^6/65536`, and separates interval bounds on the disk from
numerical two-layer
[observations](../../../../../tools/yang-mills/averaged_extraction_results.json).

At large β a seminorm restricted to small cycle balls misses infinitely
many independent responses of local tags supported on rough fields.
The obstruction concerns arbitrary perturbations of the true prior.
Equation (1220) gives an exact signed test for the missing contribution.
For fixed linear extraction, the weighted row test is equivalent to
a finite covering problem for each choice of signs and frames.

[The far-tail estimate](../../../../../papers/benxiv/goertzel_ym.pdf#page=959)
solves this covering problem for middle plaquettes tested on one
completed output cycle. [WilsonSignedPatch.lean](WilsonSignedPatch.lean)
proves the signed covariance estimate under the full first Wilson
marginal and second kernel at `s = 4β`. A tag vanishing for `βy < b`
and bounded by `exp(σβy/256)` incurs a factor `exp(σ(4u−b)/256)`
times an exponential in the distance. Here `y = 1 − Re U_p`, `u`
bounds the retained plaquette cost, and σ is the rooted source rate.

[WilsonSignedJet.lean](WilsonSignedJet.lean) keeps this spatial rate
for every fixed order of thermal rotations on the same link.
`thermal_cover` fixes the cutoff and coupling floor before the volume
for any positive price. It covers the third and fourth responses after
vacuum and kinetic subtraction, for linear insertions or individual
finite changes. `energy_changes` covers a positive fraction of an
action change bounded by Cβy in the tail.

[The dimension-sixteen test](../../../../../papers/benxiv/goertzel_ym.pdf#page=964)
keeps the first four Taylor powers of the generated plaquette action
and approaches a linear upper bound at large fields. The theorem
`completion_changes` turns its scalar hypotheses into a covering
estimate for the full masked change of one plaquette. This includes
the conditional mean under every intervening law by `moving_eq` and
`quotient_jet`. The paper derives the marginal and coefficient bounds
analytically and gives a separate estimate for derivatives on different
output links. The sufficient cutoff is at least `32R²`
for thermal output radius R.

[WilsonRadialResponse.lean](WilsonRadialResponse.lean) treats the
unmasked tag. The [one-cycle comparison](../../../../../papers/benxiv/goertzel_ym.pdf#page=968)
fixes thermal chord radius 2, completion parameter 1, kernel width 4β
and spatial rate κ/2 before the volume.

* `radial_ratio`, `radial_moving` and `radial_word` push the full
  second posterior to the middle plaquette energy, including the
  change of normalization. `unmasked_charge` keeps spatial decay
  through orders three and four under a one-sided upper bound and
  an exponential growth envelope.
* `shoulder_fourth`, `radial_sandwich`, `dominated_fourthLog` and
  `smoothed_row` verify scalar and summation steps. Given the local
  comparison, input floor and spatial budgets,
  `contract_of_local_comparison` gives 1/4 and the strict comparison
  with 139/512. The periodic and posterior limits supplying the
  comparison are analytic. The complete theorem has no explicit β floor.
* `simultaneous` bounds the ratio of a joint partition to the product
  of single ratios for two changed tags. The differentiated pair sum
  is analytic. The estimate below uses the same normalized measure.

[The cost of completion](../../../../../papers/benxiv/goertzel_ym.pdf#page=977)
is essential. In the growing-volume thermal limit the two new terms
cancel to leading order. Bounding the changed output by the price
of the original Taylor remainder fails. The
[diagnostic](../../../../../tools/yang-mills/averaged_radial.py)
and [data](../../../../../tools/yang-mills/averaged_radial_results.json)
separate symbolic, Gaussian and full-group calculations.

[WilsonConnectedResponse.lean](WilsonConnectedResponse.lean) treats
[finite families](../../../../../papers/benxiv/goertzel_ym.pdf#page=981)
of distinct middle faces on the same one-cycle test.

* `reassemble`, `partition_eq`, `partition_pos`, `recombine` and
  `connected_pair` prove inversion and exact cancellation of the
  completion within the normalized integral. `curl_error` and
  `paired_row` verify the residual and summation steps. The analytic
  comparison uses [finite checks](../../../../../tools/yang-mills/averaged_connected.py)
  with [integer and rational bounds](../../../../../tools/yang-mills/averaged_connected_results.json).
  For sufficiently large β uniformly in volume the completed single
  and pair rows cost at most 10 and 1400, with input at least 200000.
* `harmonic_cumulants`, `slope_split`, `heat_fourth`, `quintic_row`
  and `connected_tail` handle the scalar computations and conditional
  bounds for the recombined term. The analytic [all-order comparison](../../../../../papers/benxiv/goertzel_ym.pdf#page=989)
  bounds the derivative throughout the normalized interpolation by
  1/64 of that term's own price on sufficiently large fine sides
  L = 4h with log log β ≥ L³². Its leading signal scales as L⁻²⁰.
  [Matching the slope](../../../../../papers/benxiv/goertzel_ym.pdf#page=991)
  alone leaves a larger artificial term.
* `cube_row` and `path_growth` check a lower bound for an absolute
  path comparison. Its failure leaves signed estimates open. The
  triple is the first completed order without a small bound.

[WilsonBulkResponse.lean](WilsonBulkResponse.lean) supports the
[bulk comparison](../../../../../papers/benxiv/goertzel_ym.pdf#page=995)
in Theorems 50–51. The comparison is analytic. It uses separate
[finite certificates](../../../../../tools/yang-mills/averaged_bulk.py)
and [recorded results](../../../../../tools/yang-mills/averaged_bulk_results.json).

* `hodge_interval`, `stationary_tenth`, `angle_reversion` and
  `bulk_sign` check steps leading to a positive term c β⁻⁴ x⁵
  in the first marginal for L^(9/2) ≤ β ≤ L^(24/5), L = 4h growing.
  Here x = β(1 − cos θ) and 0.00382 < c < 0.00396 in all six planes.
  The same stationary coefficient occurs for U(1).
* `three_clearance`, `interior_clearance` and `small_support_tail`
  give the scalar and integral estimates used for the original
  change. On this sequence its connected response on the tested
  thermal cycle costs at most 1/64 of the input price through
  three distinct faces for 0 ≤ z ≤ 1 and at all orders for z ≤ 1/24.
* `weighted_variance`, `global_charge`, `forest_bound` and
  `envelope_row` check ingredients of the signed expansion.
  Keeping an explicit large-field term gives a factor 1/4 at all
  orders for sufficiently large β uniformly over h ≥ 3. Use the
  limiter with m = I(R) for this comparison to the thermal price.
  In the growing window only the excess above x/40 remains, entirely
  at 1 − cos θ > 1.3. `connected_restoration` identifies the
  [remaining signed integral](../../../../../papers/benxiv/goertzel_ym.pdf#page=1017).

### Collective large fields

[Appendix N](../../../../../papers/benxiv/goertzel_ym.pdf#page=1019)
tests the same bulk response, at s = 4β with the full first density
and the normalized second kernel. The analytic conclusion is a failure
of (1289) at order five or six on a fixed star of six faces.
It survives projection and signed addition on that patch. The
[finite-range correction](../../../../../papers/benxiv/goertzel_ym.pdf#page=1085)
uses the joint cost on translates of a cube. The resulting one-cycle
price summed over all orders is at most z I(R)/64 for 0 ≤ z ≤ 1.
The proof is analytic with separate integer checks and Lean components.

* [WilsonHolonomyMarginal.lean](WilsonHolonomyMarginal.lean)
  identifies the Haar density of the ordered middle plaquette and
  compares its relative log to the constrained periodic minimum.
  `comparison_window` gives the normalized error ≤ 1280/u when
  1 ≤ u, L ≤ u⁴ and β ≥ u¹⁸.
* [WilsonAntipodalEnergy.lean](WilsonAntipodalEnergy.lean)
  proves angular bounds, costs of splitting paths, geometric incidence
  tests and joint charges. [WilsonPathDispersion.lean](WilsonPathDispersion.lean)
  uses [SignedNetwork.lean](../../Analysis/SignedNetwork.lean) for
  the ordered-path estimate.
  [WilsonCubeCompetition.lean](WilsonCubeCompetition.lean) proves
  the scalar minimum for the staggered family, one-layer estimates,
  a path and mean identity for the reversed link, and the gain given
  a six-face trial cost. The [integer trial check](../../../../../tools/yang-mills/averaged_six.py)
  supplies that cost separately.
  The full antipodal bound 3.77 uses the [tracial certificates](../../../../../tools/yang-mills/averaged_stress.py).
  The [joint four-mark check](../../../../../tools/yang-mills/averaged_hub.py)
  needs both the geometric partition and all 4,720 energy tests.
* [GeometricMomentRigidity.lean](../../ProbabilityTheory/GeometricMomentRigidity.lean)
  turns a finite geometric grid of Laplace transforms into equality
  of laws with a common isolated atom. [WilsonExterior.lean](WilsonExterior.lean)
  applies this to the actual tilted posterior. `six_transition_band`
  gives the location and width from score, trial and energy hypotheses.
  `six_persistence` gives a simultaneous lower bound on value and
  slope over an interval from one signed contrast of the seven changes.
  The Taylor estimate in `SmallThird.cubic` and the integral estimate
  in `six_integrated` connect this contrast to projected prices.
  `VanishingContrast.of_averaged_six` gives the implication from
  small averaged prices under the lower-order reserve hypotheses.
* [WilsonUnmarkedMotion.lean](WilsonUnmarkedMotion.lean) proves the
  unmarked-link stiffness test and selects activated histories under
  the vanishing contrast and limiting probability hypotheses.
  [ExteriorDifference.lean](../../Analysis/ExteriorDifference.lean) proves
  decay improvement at the lattice spectral threshold.
  [WilsonStationaryExterior.lean](WilsonStationaryExterior.lean) derives
  flatness from the exterior stationarity and decay assumptions.
  [WilsonSixFace.lean](WilsonSixFace.lean) gives local boundary prices
  and consequences for the required retention. The full corner
  contradiction and existence of a nonzero signed contrast are analytic.
* [WilsonCollectiveResponse.lean](WilsonCollectiveResponse.lean)
  treats collective corrections, profile optimality with the stated
  slope constraint, cube covers and history estimates.
  `LocalRetention.periodic_comparison` sums the signed score
  over translated cuts given the two local energy comparisons and
  the estimate on each cut. The relative boundary error is 2¹⁰⁶/N
  for N ≥ 16.
  [WilsonHistoryRetention.lean](WilsonHistoryRetention.lean) treats
  a distinct test on integrated log densities including the exact
  downstream kernel. Its minimum retention depends on the permitted
  continuation depths.

The [projected obstruction](../../../../../papers/benxiv/goertzel_ym.pdf#page=1073)
uses a tilt that can vary with volume. It does not settle the endpoint
z = 1 or cancellation between different stars. The activity estimate
through later Haar integrations controls a change at one fixed scale.
Mixed output links, repeated weak steps, crossover and reconstruction
remain open.

### Consecutive extractions

[Appendix O](../../../../../papers/benxiv/goertzel_ym.pdf#page=1091)
measures the next plaquette marginal after changing the first action.
It uses sides L = 8h, 4h, 2h, h and the same normalized kernel at 4β.
Only the asymptotic comparisons require the growing-volume window
L^(9/2) ≤ β ≤ L^(24/5).

* [WilsonRepeatedExtraction.lean](WilsonRepeatedExtraction.lean)
  builds the generated measures and the second extraction.
  The local correction holds back only the excess over the minimum
  unused energy. The joint bound leaves a fraction 10⁻⁷ on every
  history and gives a nonnegative local decomposition for the next step.
* [WilsonRadialTilt.lean](WilsonRadialTilt.lean) treats the Taylor
  coefficients as functions of the earlier tilt.
  [WilsonMixedExtraction.lean](WilsonMixedExtraction.lean) proves
  the mixed response identity, including one-sided differentiation
  through changes in the active correction.
* [WilsonRegeneratedCost.lean](WilsonRegeneratedCost.lean) compares
  the pinned cost to trial and lower bounds with explicit finite errors.
  [WilsonSharedDefect.lean](WilsonSharedDefect.lean) verifies the
  free link pair and the overdraw test for a separate quintic allowance.
  The [shared lift](../../../../../papers/benxiv/goertzel_ym.pdf#page=1104)
  includes analytic estimates and an [integer check](../../../../../tools/yang-mills/averaged_shared.py).
* [WilsonRegeneratedResponse.lean](WilsonRegeneratedResponse.lean)
  proves the Fourier obstruction and weighted comparisons under the
  stated coefficient hypotheses. The analytic passage to the compact
  integral uses finite checks of the [two-step coefficient](../../../../../tools/yang-mills/averaged_regeneration.py)
  and the [terminal response](../../../../../tools/yang-mills/averaged_terminal.py).

The [mixed estimate](../../../../../papers/benxiv/goertzel_ym.pdf#page=1107)
sums all orders of new marks, with one earlier change against arbitrary
earlier sets. It uses exponential weights for the new marks and a
polynomial weight for the earlier change. A common exponential price
fails already for a single pair. The [quadratic calculation](../../../../../papers/benxiv/goertzel_ym.pdf#page=1114)
gives a necessary cancellation for the raw thermal price to decay.

### Stationary source and centered response

[Appendix P](../../../../../papers/benxiv/goertzel_ym.pdf#page=1116)
excludes that cancellation. At every depth the unmodified stationary
plaquette has fifth coefficient between .00311 and .00396 in
1 − cos θ. The [angular enclosures](../../../../../papers/benxiv/goertzel_ym.pdf#page=1118)
include both minimizing shifts, all mean lengths and the infinite tail.

* [WilsonStationarySource.lean](WilsonStationarySource.lean) checks
  the low-frequency inequality, covariance iteration and positive
  floor given the variation estimates. It rules out a vanishing source
  under the fixed-depth limits and sums the response over arbitrary
  skips between changes.
* [WilsonStationaryExtraction.lean](WilsonStationaryExtraction.lean)
  measures fifth Taylor differences from the unmodified density in
  the actual compact history. It proves exact integration, agreement
  without an initial change and a common reserve of 9.5 × 10⁻⁶.
* The [calculation](../../../../../tools/yang-mills/averaged_stationary.py)
  checks compact projection trials by integer Gram matrices and
  gives [rational intervals](../../../../../tools/yang-mills/averaged_stationary_results.json).
  The infinite-lattice bounds and passage to the compact integral
  are analytic.

For fixed depth j ≥ 2 followed by large volume in the same window,
the [centered thermal price](../../../../../papers/benxiv/goertzel_ym.pdf#page=1126)
relative to the first price has limsup at most
(.00396/.00382)(24/65536)(25/65536)^(j−2).
The bound concerns one plaquette coordinate with earlier changes
summed using a polynomial spatial moment.

### Centered response at growing depth

[Theorem 83](../../../../../papers/benxiv/goertzel_ym.pdf#page=1128)
bounds the finite-volume error in the centered fifth coefficient
after division by g⁸ and multiplication by 48^(j−2).
It is O(L^(−1/40) times a fixed power of log L), uniformly for
2 ≤ j, 2^j dividing L and 2^(16j) ≤ L, with L^(9/2) ≤ β ≤ L^(24/5).
The same estimate covers the thermal profiles and their fixed
derivatives on compact intervals.

- [MaxwellAveragedFourth](MaxwellAveragedFourth.lean) bounds the
  counting fourth norm of the iterated ordered path derivative by
  1 + 16j times the input norm. It keeps both endpoint connectors.
- [WilsonGrowingDepth](WilsonGrowingDepth.lean) checks Gaussian
  translation at a pin, the weighted Cauchy estimate from disk
  bounds and the finite induction from the local comparison.
  The sum of the scaled direct rows is at most 72/4093.
  The linear cap is inactive under the proved coefficient test.
- The [compact comparison](../../../../../papers/benxiv/goertzel_ym.pdf#page=1130)
  and its application to the measured laws are analytic.

### Physical source at growing depth

[Theorem 84](../../../../../papers/benxiv/goertzel_ym.pdf#page=1137)
compares the unmodified Wilson fifth coefficient, divided by g⁸,
with the infinite-lattice stationary coefficient in the same window.
For N = 2^j ≤ L^(1/32) the error is O(L^(−7/40)).
The leading correction is 13 β⁴ (N/L)^20 / (467775 νⱼ^10),
with νⱼ the linear pin variance. At β = L^(24/5) the stationary
approximation alone fails already at N = L^(1/25).

- [WilsonPhysicalJet](WilsonPhysicalJet.lean) checks finite iterations
  near a stationary point, equality of lower coefficients under an
  analytic contact bound and a weighted cubic error estimate.
- [WilsonPhysicalSource](WilsonPhysicalSource.lean) differentiates
  the two-variable integral and proves that its negative fifth log
  coefficient is 13/467775. It also checks the angular determinant,
  radial integral bound, scale powers, Cauchy estimate and addition
  of physical and centered errors for the measured pair.
- The [period law](../../../../../papers/benxiv/goertzel_ym.pdf#page=1143)
  and its application to the compact integral are analytic. A
  [finite correction](../../../../../papers/benxiv/goertzel_ym.pdf#page=1147)
  keeps the periods, translated Hessian and a cubic insertion.
  The resulting [intervened profile](../../../../../papers/benxiv/goertzel_ym.pdf#page=1149)
  is uniform through N ≤ L^(1/16). The
  [numerical checks](../../../../../tools/yang-mills/averaged_physical.py)
  test the predicted orders and the oriented area factor.

### Two plaquettes and one period field

In the same window, [Theorem 85](../../../../../papers/benxiv/goertzel_ym.pdf#page=1153)
treats the unmodified Wilson law at two output faces. Their energy
covariance attains inverse eighth-power decay in a transverse cone.
The shared period term is of order (2^j/L)^8. Its coefficient is
5/12 on equal planes, 1/24 for one shared axis and −1/12 on disjoint
planes. The conditional radial connected log has a summable row
on fixed thermal compact sets.

[Theorem 86](../../../../../papers/benxiv/goertzel_ym.pdf#page=1164)
keeps the relative color in the frames inherited from the fine log
slice. Subtracting linear predictions with the full conditional
covariance inverse leaves a summable remainder. For every s < 4
its weighted row differs from the corresponding Gaussian remainder
by O(L^(−1/32)). The [Wilson path test](../../../../../papers/benxiv/goertzel_ym.pdf#page=1166)
detects an inverse fourth-power channel before subtraction. Path
transport and the inherited frame are different observables.

- [WilsonTwoPin](WilsonTwoPin.lean) proves the joint Haar law
  for two framed pins, the diagonal case, the integral split, the
  regression identities and the signed sum over subsets of cuts.
- [WilsonPeriodCovariance](WilsonPeriodCovariance.lean) proves the
  shifted Gaussian square formula, the unit quaternion moments, the
  three period coefficients after the normal integration and the
  weighted row bounds from pointwise estimates.
- The [diagnostics](../../../../../tools/yang-mills/averaged_two_pin.py)
  check the moment matrix, ordered cuts and the periodic Maxwell kernel.
  The compact expansion and its spatial and graph estimates are analytic.

### Three plaquettes and the exchange between pairs

[Theorem 87](../../../../../papers/benxiv/goertzel_ym.pdf#page=1170)
uses the same physical Wilson history and its actual conditional
covariance inverse. The residual third cumulant has a bounded double
row with weight (1 + tree length)^s for 0 ≤ s < 4. For energies its
row error from the shifted Gaussian triangle and the three remaining
open paths is O(L^(−1/32) M^(s−4)), with M the output side. The
physical energy cumulant also has a bounded row below four and
an unbounded fourth spatial moment.

[Theorem 88](../../../../../papers/benxiv/goertzel_ym.pdf#page=1171)
sums graphs that stay connected after deletion of any single edge.
[Theorem 89](../../../../../papers/benxiv/goertzel_ym.pdf#page=1173)
uses a fixed-mean derivative at each fixed number of polynomial
readings. At four marks a separate fit of each reading can miss
[a nonsummable exchange between two pairs](../../../../../papers/benxiv/goertzel_ym.pdf#page=1178).
The extra subtraction uses the response of each pair. The three-mark
prediction can be [updated on independent copies](../../../../../papers/benxiv/goertzel_ym.pdf#page=1179)
of the current field. Exact linear coordinates for the tested Gram
matrix must grow at least proportionally to output volume.

[Theorem 90](../../../../../papers/benxiv/goertzel_ym.pdf#page=1181)
gives a lower bound of a^m ((m−1)!)² for the absolute spatial row
of order m energy responses, for a fixed a > 0 and volume large
after m. One factorial counts cycles and the other counts distance
scales. The [Gaussian log determinant](../../../../../papers/benxiv/goertzel_ym.pdf#page=1182)
has a volume-uniform source disk when kept intact. The bound leaves
[the series after Gaussian subtraction](../../../../../papers/benxiv/goertzel_ym.pdf#page=1183)
open.

- [WilsonThreePin](WilsonThreePin.lean) proves the triple pushforward
  and partition for the normalized chain, the cumulant identities,
  the differentiated fit under its normal equations, posterior product
  updates and a dimension bound from a Gram matrix.
- [GaussianTriangle](../../ProbabilityTheory/Moments/GaussianTriangle.lean)
  evaluates the ordered matrix contraction with arbitrary linear parts.
- [SpatialGraphSum](SpatialGraphSum.lean) gives the finite graph bound
  with pins and the explicit periodic triangle sum.
- The [calculations](../../../../../tools/yang-mills/averaged_triangle.py)
  check labeled pairings, matrix order, posterior composition and
  absolute Maxwell sums. The nonlinear expansion, spatial comparison,
  period restoration, growth estimate and determinant are analytic.

The bounds depend on the number of marks. Control of the updated
kernels in a local norm, summation over orders, running coupling,
weak-to-strong entrance and continuum construction remain open.

### Relation to the physical box test

[Appendix K of the paper](../../../../../papers/benxiv/goertzel_ym.pdf#page=936)
gives an analytic sufficient condition on the original Wilson law.
[CompactTransferGap.lean](CompactTransferGap.lean) supplies the cubic-slice
transfer kernel, symmetry, compactness and Wilson cycle integral. Its
uniform gap theorem assumes strong coupling. The paper derives a separate
conditional estimate on every larger even cube from
`16 log Z(n) - log Z(2n) ≤ 2^(-14)` at fixed bare coupling.
The interpolation between periods, reflected-pair estimate and comparison
of scalar normalizations on two histories are manuscript arguments.
No Lean theorem here supplies the weak-coupling box bound.

The [opening comparison](../../../../../papers/benxiv/goertzel_ym.pdf#page=5)
distinguishes the local development from the external continuum
constructions. Neither the order of limits nor the field normalizations
are interchangeable. The [fixed-depth guide](../../../../../papers/benxiv/goertzel_ym.pdf#page=942)
identifies the retained and integrated variables for each comparison.

Current status:

- The actual full-cell SU(2) kernel now has proved positive continuous
  normalization, Haar and path gauge covariance, exact joint-law marginals,
  covariance transport and every finite weighted-state chain. Its all-depth
  absolute covariance budget retains the original physical Wilson moment
  constant. Reverse Haar normalization remains an explicit reference
  interaction, bounded by `2*s*card(links)` for `s>=0`. The actual quadratic
  gap and complete classical action comparison are uniform in volume and
  depth. The finite-temperature pressure estimate has volume-independent
  thresholds with an extensive additive error. Curvature-relative entropy
  and nonlinear spatial covariance remain open.
- `MaxwellAveragedBlock.energy_le_generatedEnergy` proves a variational
  Maxwell comparison with coefficient one for complete four-dimensional cell
  averaging, before every volume, depth and coarse field. The fine fibers
  are nonempty and gauge transport is explicit. `MaxwellAveragedAnchors`
  preserves the comparison with common-endpoint connectors at every depth.
- `MaxwellPivotBlock.not_uniform_coercivity` rejects the four-rest-path pivot
  repair. Its explicit right inverse has squared mass at most `2/3` of the
  coarse mass per step, giving an energy bound `256*(2/3)^J*mass B` for every
  coarse field. A fixed side-six curved field witnesses the obstruction.
  These are quadratic variational theorems. The replacement kernel now has
  exact compact-group transport; its nonlinear estimates remain obligations.
- `SU2WilsonLargeField.conditional_plaquette_covariance_weighted_sum` proves
  a volume-uniform spatial row bound for the complete covariance of
  beta-normalized plaquette energies under the original Wilson identity-fiber
  law. Constants precede volume and coupling above an explicit positive
  threshold. Large fields, both means, contacts and a nonconstant observable
  are retained. The extension averaged under the actual retained coarse law
  and its second generated-scale extension are also proved below.
- `SU2WilsonLargeField.Retained.averaged_conditional_plaquette_covariance_weighted_sum`
  proves a spatial row bound for the absolute conditional covariance averaged
  over the actual coarse marginal. Its constants precede volume and coupling.
  `plaquette_covariance_transport_remainder_weighted_sum` controls the exact
  discarded contribution for physical plaquette marks. The covariance of
  transported means remains explicit.
- `SU2WilsonLargeField.TwoScale.secondGenerated_conditional_covariance_weighted_sum`
  bounds the second discarded covariance under the actual generated law, with
  both original plaquette marks transported through the first step. Constants
  precede volume and every coupling above an explicit positive threshold.
  `plaquette_covariance_twoStep_remainder_weighted_sum` bounds the total
  two-step covariance change. A separate nonconstant gauge-invariant coarse
  loop survives both integrations. Spatial control of transported means and
  third and later scales remains open.
- `SU2WilsonAssembly.ScaleTwo.sum_scaleAbsoluteCovariance_physicalPlaquettes_le`
  bounds the sum of retained-law averages of absolute discarded covariances
  by `2 exp(Periodic.partitionCost) / TreeGauge.jointSourceScale^2`, before
  volume, depth and every positive beta. This is a nonspatial estimate.
- `SU2WilsonAssembly.ScaleTwo.not_uniform_oddProfile_coercivity` proves an
  actual generated-action obstruction for the anchored ordered block. A
  nonzero coarse field in the next identity fiber has exact fine lifts with
  action cost decreasing as `2^(-J)`, at fixed physical coarse spacing.
  Consequently no positive depth-uniform lower comparison of generated free
  energy divided by beta with coarse Wilson action holds at all sufficiently
  large couplings, even with depth-dependent thresholds. This does not refute
  spatial covariance bounds for transported original marks or a prescribed
  cutoff trajectory.

- `CompletionSteelman.lean` steelmans the five completion inputs from the
  route report.
- The v14 extraction/recombination constant is not derived as written.
  `WilsonBlockMajorant.lean` proves norm-one canonical truncation on concrete
  gauge-invariant finite Wilson observables; `ExtendedExtractionTransfer.lean`
  gives both the basis/dual-jet transfer theorem and a range-only projection
  counterexample; `WilsonPolymerRecombination.lean` proves norm-one regrouping
  by union and refutes the literal total-contact reading of the factor `14`.
- `Dimension16WilsonExtractionCertificate.lean` records the decisive outcome
  of attempting the manuscript-facing coordinate construction. F.4 uses an
  on-shell relation policy while O.9 explicitly selects an off-shell census;
  v14 gives no dimension-16 lattice representatives, quotient basis, dual
  jets, biorthogonality matrix, or conditioning certificate. Appendix I's
  explicit jets belong to the distinct dimension-4 observable sector. Thus
  the source as written cannot instantiate the positive transfer theorem.
- Under Appendix O's other proposed factors, substituting the proved
  extraction factor `1` gives the conditional ledger `C = 5544/5`; depth `15`
  is the least unrestricted two-source depth and `16` the least even depth.
  This is not an actual Wilson RG constant until the remaining analytic factor
  bounds are proved in the same norm.
- OUR repaired finite relation target is now the coordinate-free
  `jointInvariantRelationSubmodule` inside the signed hypercubic invariant
  orbit space. Its off-shell relation submodule embeds in the on-shell one.
  The exact field-eight trace family, a seven-to-eight commutator relation,
  and a field-five commutator separator certify rank at least `11558` for
  either policy. This is a lower bound only: it neither supplies the complete
  relation census nor the joint quotient dimension or conditioning.
- The covariant-commutator row of `HypercubicDimension16CovariantCommutator`
  is a field identity only when the commutator's field has no derivative
  outside the pair. `HypercubicDimension16CommutatorRowEvaluation.lean`
  evaluates rows on gauge backgrounds and shows that the four-field row used by
  the separator has value `64` on a constant `SU(2)` background.
  `HypercubicDimension16LeibnizCommutator.lean` defines the Leibniz-correct row,
  `HypercubicDimension16LeibnizRelationOperator.lean` the corrected operator and
  `leibnizJointInvariantRelationSubmodule`, and
  `HypercubicDimension16LeibnizJointRank.lean` proves rank at least `11558` for
  it. Every row of the corrected operator vanishes after integration on every
  gauge background (the equation-of-motion rows on on-shell backgrounds), and
  the evaluation descends to the corrected joint scalar quotient
  (`HypercubicDimension16LeibnizCommutatorSoundness`,
  `HypercubicDimension16RelationRowSoundness`,
  `HypercubicDimension16RelationEvaluationDescent`). The earlier joint
  submodule is not a space of relations: it contains the Reynolds-averaged
  four-field row, whose averaged background value is `32/3`
  (`HypercubicDimension16RelationEvaluationEquivariance`). The cochain bridge
  and the source-band reduction of the profile correction hold for the
  corrected operator, and the two operators agree on the source bands seven and
  eight (`HypercubicDimension16LeibnizFDIBPCochainBridge`,
  `HypercubicDimension16LeibnizSourceSix`).
- The stopping-scale step. `FreeMaxwellNonClustering.lean` proves that the
  field-strength two-point function of the free lattice Maxwell field is not
  absolutely summable and has no exponential bound, in every dimension `d ≥ 3`.
  `CrossingInput.lean` states the input the stopping-scale step needs (at one
  block scale, uniformly in the volume, a Kotecký–Preiss-small polymer gas over a
  block-product reference measure), proves that it implies exponential
  clustering of bounded block observables uniformly in the volume, and proves
  that it fails for families whose bounded two-point functions approach the free
  field. `FreeFieldNoCrossing.lean` makes this concrete: the periodic Gaussian
  `F₀₁` field of the free Maxwell theory admits no crossing representation that
  reproduces its phase correlations on the tori; that weakly coupled `U(1)`
  approaches this field as `β → ∞` is not formalized. The polymer-gas theory
  these modules use is general and lives in
  `Mettapedia/Combinatorics/PolymerGas/` (Dobrushin and Kotecký–Preiss criteria,
  spatial decay, polymer representations of product measures, the truncated
  two-point function, lattice geometry, exponential clustering), without a
  cluster expansion. `CouplingDrift.lean` checks v14's drift constant (it is `N`
  times too small). `TwistDiagnostic.lean` adds a calibration that can be tested
  at finite coupling: a crossing family whose twisted and untwisted polymer
  representations differ only on polymers winding around the torus has twist
  free energy tending to zero (`PolymerGas/Twist.lean`), so a family whose twist
  free energy stays away from zero is not crossing; the winding hypothesis is
  stated, not derived. `MarginalBlindness.lean` proves that one-site marginal
  criteria admitting a nonzero one-site covariance cannot by themselves imply
  clustering. Its `SU2Blocking` calibration also uses the actual scale-two
  Haar map: a positive gauge-invariant fine density has a constant complete
  coarse density, nondegenerate retained plaquettes and nondecaying distant
  fine plaquette correlations. This engineered density is not the Wilson
  action. `TwistCost.lean` and
  `TwistEater.lean` compare the classical cost of a centre twist: at least
  `2βL^{d-4}` for every `U(1)` configuration, zero for `SU(2)`, where the
  anticommuting `iσ₁`, `iσ₂` absorb it. `StrongCouplingCrossing.lean` proves
  the crossing input at strong coupling: for Wilson-type measures on the tori
  `(ℤ/(n+3))^d` with any measurable plaquette potential in `[0, 2]` and
  `0 ≤ β ≤ β₀(d)`, the connected plaquette activities are Kotecký–Preiss small
  uniformly in the volume, and the Wilson expectations cluster exponentially
  (`PolymerGas/PlaquetteExpansion.lean`, `ConnectedCount.lean`,
  `PlaquetteSmallness.lean`). `StrongCouplingTwist.lean` verifies the twist
  diagnostic in that regime: for a central involution (the centre element `-1`
  of `SU(2)`) the twisted and untwisted activities form a twist-compatible
  crossing family, and the twist free energy of the Wilson measure tends to zero
  as the volume grows. `WilsonReflectionPositivity.lean` proves site reflection
  positivity of the Wilson-type measure at every real coupling, for class
  functions even under inversion and inversion-invariant reference measures.
  `StrongCouplingTransferGap.lean` proves, for every finite gauge group, a
  transfer-matrix gap at strong coupling that is uniform in the spatial volume.
  Proving the crossing input for four-dimensional `SU(2)` at weak coupling is
  open.
- `HypercubicDimension16FDIBPCochainJointBridge.lean` now proves that OUR
  finite derivative-alpha-reduced `F,D`/IBP relation cochains, after the
  physical operator and signed-hypercubic Reynolds average, surject onto that
  same joint relation submodule for either policy, with range equal to the
  whole submodule. Shared off-shell cochains retain their ambient invariant
  semantics on shell. This identifies the finite relation object; it does not
  yet provide the full
  noncommutative Wilson-functional-to-cochain dual jets.
- `HypercubicDimension16WilsonCartanJointMismatch.lean` now gives the exact
  boundary of the existing Cartan Wilson chart. Its raw Cartan restriction
  forgets trace order, so OUR raw restriction of the actual eighth-jet
  coefficient kills the signed incoming commutator pair even though the
  corresponding ordinary trace class is certified nonzero. Independently, no
  map from that `98`-dimensional trace quotient into a `17`-coordinate Cartan
  chart can be injective. This does not rule out the Wilson route; a full
  construction must retain noncommutative trace order and the coupled
  lower-field commutator data.
- `HypercubicDimension16WilsonTraceOrderRepair.lean` proves the first local
  repair requirement. On the concrete seven/eight-field commutator quotient,
  the canonical eight-field trace coordinate cannot descend by itself; every
  descended trace-order correction has a forced, nonzero seven-field value.
  The explicit compensator realizes that value, kills the complete physical
  commutator for either policy, and still detects its isolated eight-field
  trace component. OUR repair data retain this rational coordinate alongside
  the exact Cartan Wilson coefficient packet without identifying the pair
  with a completed noncommutative Wilson functional.
- The support recurrence is reduced to a manuscript branch choice:
  coarsen-then-thicken is uniformly bounded, while thicken-only is unbounded.
- The two-marked centered correlation identity is a named API; a canary proves
  one-marked pushforward does not imply it.
- Actual strong-coupling polymer clustering and lattice Wilson reflection
  positivity are proved. The general OS scaffold still requires these inputs
  for the same generated stopping-scale family, together with controlled
  observable remainders, reflection-compatible kernels and continuum limits.
  The weak-coupling trajectory has not yet supplied that complete package.
- The first load-bearing remaining theorem is
  `FirstLoadBearingYangMillsCompletionInput`, the actual Wilson Yang-Mills RG
  map recursion producing the lattice gap/clustering bridge consumed by OS
  reconstruction.

Main status files:

- `ProofState.lean` records route nodes and current endpoint blockers.
- `Roadmap.lean` records the checked roadmap entries.
- `CompletionSteelmanRegression.lean` protects the five-input classification.
- `ContinuumOSReconstruction.lean` contains the conditional OS/Kirk endpoint.

The continuum mass-gap endpoint remains open until the actual Wilson RG
recursion, support branch, two-marked identity, KP convergence, Wilson
reflection positivity, and OS/subsequential-limit machinery are all instantiated
for the same route.

The incomplete extraction-side mathematics is to extend this local
trace-order-aware cross-sector coordinate to the full repaired joint quotient,
then establish its policy-indexed relation census, sparse rank/conditioning
certificates, and analytic dual jets in the same norm. The recombination-side
mathematics remains the weighted connected-cumulant/tree/KP estimate for the
actual Wilson activities in that same norm.

## Quantitative Wilson boundary contracts

`WilsonEliminationRoutes.lean` carries the actual positive density, reference
probability law, partition normalization and continuous moment functions
through order three. Concrete product integrations define `HaarTransition`;
spatial bounds are separate OSLF predicates. The native diamond asserts the
existence of a successor satisfying the predicate. Its right adjoint is
predecessor-universal, as specified by `haarBox_contract_iff`.

`SU2WilsonAssemblyLocality.uniform_responseContract` proves one common
second/third response contract for both actual Haar stages and every bounded
singleton-collar-local mark family. Its constants precede the volume, marks
and retained boundary values. `uniform_responseContract_reachable` supplies
the concrete integration witnesses. `SU2WilsonEffectiveInteraction` specializes
these statements to original Wilson scores in `uniform_scoreResponseContract`
and `uniform_scoreContract_reachable`.

For `0 ≤ β ≤ beta0 4`, `SU2BoundaryResponse.uniform_scoreThirdArray_envelope`
gives a positive rate `κ`, uniform before all volumes, plaquette masks, pinned
values and three independent rotation frames. If `τ` is the minimum
spanning-tree length of the three links, the bound is
`|Cum₃| ≤ 9 · 256³ · exp(2304 + 2κ) · exp(-(κ/2)τ)`.
Taking `η = κ/4` gives the tree-weighted row budget
`9 · 256³ · exp(2304 + 2κ) · exponentialVolumeBound 4 (κ/8)²`.
Both assembly levels are covered by `uniform_weightedThirdRow`, including
coincident and nearby triples. These are score cumulants. The true third
derivative equals `-β³ Cum₃` for three pairwise plaquette-separated patches.
For arbitrary patches, `thirdDerivative_eq_cumulant_contacts` in both
`SU2BoundaryResponse` and `SU2WilsonEffectiveInteraction` proves the full
ordered derivative at every real coupling. Writing `A_S` for a score and
`J_ST = D_T A_S`, its correction is
`β²[Cov(J_ST,A_V) + Cov(J_SV,A_T) + Cov(A_S,J_TV)] - β E[D_V J_ST]`.
The direct action contact is `thirdContact`, with bound `4096 · |S|` and
support inside the original plaquette collar. Ordered repeated-slot matrix
insertions cover overlapping and coincident links. Its left and right
disjointness lemmas recover the relevant contact cancellations.

`WilsonBoundaryResponse.hasDerivAt_thirdCumulant` identifies the first
higher response required on differentiating this calculus: three third
cumulants containing the derivatives of the marks, minus `beta` times their
fourth cumulant with the action score. The fourth conditioning identity in
`WilsonProjectionComposition.fiberFourthCumulant_staged` retains all fifteen
partition terms under the explicit generated integration maps.

`WilsonLocalResponse.fourthCumulant_ball_clustering` proves four-mark decay
from all seven singleton/pair cuts. For marks bounded by `B` in radius-`r`
balls, its envelope is
`66 B^4 exp(12 exp(r) V(1) + 2 kappa r) exp(-(kappa/6) star)`,
where `star` is the sum of the three distances from the first label and
`V(t) = exponentialVolumeBound 4 t`. At rate `eta = kappa/12`, the weighted
row budget is `66 B^4 exp(12 exp(r) V(1) + 2 kappa r) V(kappa/12)^3`.
`uniform_weightedFourthSeminorm` in `SU2BoundaryResponse` and
`SU2WilsonEffectiveInteraction` specializes this to actual Wilson scores
(`B = 256`, `r = 1`) at both assembly levels, including repeated labels and
independent frames. Rates and constants precede volume, active plaquettes,
boundary data and frames. This fourth-order estimate does not imply an
all-order analytic bound or clustering under the product-constrained block law.

`ResponseData.Contract.transport` proves the quantitative rule
`C₂' ≤ C₂ + D₂` and `C₃' ≤ C₃ + D₃ + E₁ + E₂ + E₃`, where the three `E`
budgets control the three mixed covariances. Direct and staged moment data
agree exactly, with the generated first density explicit. Uniform bounds
`B`, `2B²` and `6B³` hold for projected marks, covariance remainders and
third remainders; each mixed correction in the actual two-stage route has
bound `4B³`. `SU2WilsonAssemblyLocality.uniform_mixedCorrection_bounds` now
proves the three individual spatial sums are uniformly finite. Exact
first-stage locality enlarges singleton collars only to radius-four balls.
Inner pair decay and outer mean-versus-pair decay give the tree envelope
`A · exp(-(κ/2)τ)`, with `κ = min κ₁ κ₂` and
`A = 2B · covarianceEnvelope B κ₁ + 6B³ · ballResponseEnvelope 4 κ₂`.
The weighted budget is `A · exponentialVolumeBound 4 (κ/8)²` at rate `κ/4`.
`uniform_transported_response_bounds` supplies the new conditional second
and third budgets under the generated first density.

`uniform_composed_responseContract` instantiates the transport theorem with
these proved estimates, yielding budgets `C₂ + D₂` and `C₃ + D₃ + 3E` at a
common positive rate. `uniform_scoreCompositionContract` specializes this
certificate to actual Wilson scores at both assembly levels. Every rate
and constant precedes volume, boundary values and rotation frames.

`WilsonPinnedIntegral` proves exact density and mark transport through every
finite nested sequence of retained coordinate sets. The generated density is
averaged at each step; direct and staged normalized integrals agree, and the
partition is preserved. `WilsonProjectionComposition.coordinateRoute` realizes
these maps as existing GSLT routes. In `WilsonDyadicObservableFlow`,
`uniform_nestedResponseContract` bounds the stored original-label pair and
third moments independently of elimination depth, using one direct pinned
Wilson law. Its constants precede the volume, retained sets, mark family,
boundary values and depth. This theorem keeps the original lattice metric;
it does not identify stored moments with derivatives of coarse link products.

`WilsonDyadicGeometry.blockField` defines an actual scale-two map from side
`2(n+3)` to side `n+3`: every coarse link is the ordered product of its two
fine links. `blockField_gaugeAct` proves gauge equivariance;
`blockEdge_injective` proves these pairs share no fine edges, including at
the periodic seam. `dist_blockEdge_zero` proves exact factor-two rescaling
of the circle sup metric at the even base points.

[CutoffScheduleCompatibility.lean](CutoffScheduleCompatibility.lean) proves
that a fixed physical period `p` refined by odd factors `q` has
`2^j | p*q` exactly when `2^j | p`. Thus dyadic histories with depths tending
to infinity eventually fail on every such fixed-period family. The statement
is connected to the existing `scaleIndex_side` geometry; for example,
`4*3^n` never permits a third factor-two elimination. The odd ultraviolet
schedule in the October Wilson construction therefore needs a geometry or
cutoff-limit adapter before it can carry these exact dyadic histories.
This arithmetic obstruction does not identify either family's generated
measure or invalidate its construction. Allowing the physical period to
depend on the cutoff would require a corresponding joint-limit theorem.

`SU2WilsonAssembly.ScaleTwo` constructs the product-Haar block chart: first
halves and unused edges remain fluctuation variables, while second halves
are recovered from the prescribed coarse products. Its positive
`coarseDensity` preserves the full Wilson partition and marked expectations.
It is gauge invariant at every real coupling, and `integrationStep` is an
actual existing GSLT weighted step. `projected_blockObservable` proves that
all coarse-product observables survive exactly, including nonconstant ones.

`SU2WilsonEffectiveInteraction.ScaleTwo` differentiates that same generated
weight under its explicit conditional density `fiberDensity`.
`blockThirdDerivative_eq_cumulant_contacts` retains the score third cumulant,
all three contact covariances and the direct third contact. It holds for
arbitrary real coupling and arbitrary overlapping or coincident patches.
The score and two direct contact bounds are `256 |S|`, `1024 |S|` and
`4096 |S|`, uniformly in volume, boundary and frame. Coarse rotations lift to
second fine links with fluctuation-dependent unitary frames. Their bounded
shift from even anchors costs `exp(2η)` and `exp(4η)` for second and third
spatial arrays while doubling the rate. These metric comparisons do not
assert clustering of the product-constrained law from individual-link pinning.

`WilsonConditionalProjection.PairedHaar.strict_linear_gain` gives an actual
strict gain for centered local interactions under the unweighted block-Haar
average. The norm is the maximum over links of
`sum_(S containing l) exp(a |S|) ||Phi_S||_sup`. A local term can depend after
averaging only on coarse pairs whose two fine edges both belong to `S`.
Consequently its regrouped norm decreases by `exp(-a) < 1` for every `a > 0`,
independently of volume. Locality, Haar centering and the full averaged action
are preserved, and the empty-support component is zero.

`SU2WilsonAssembly.wilsonInteraction` is the actual centered Wilson action,
with norm at most `64 |beta| exp(4a)` for `a >= 0`. Its exponential, multiplied
by the explicitly recorded vacuum factor, is exactly the full Wilson density.
Thus `|beta| <= rho / (64 exp(4a))` puts the starting family in radius `rho`,
uniformly in volume. `ScaleTwo.blocked_wilsonInteraction_zero` proves that its
entire linear blocked interaction vanishes. The operator is nontrivial:
`retainedWilsonObservable` is a gauge-invariant ordered two-by-two Wilson loop,
with Haar mean zero, whose normalized projection is the nonzero coarse
plaquette trace at every real coupling.

The full observable space still has norm-one projection because constants
survive (`WilsonBlockElimination.one_le_project_uniform_bound`). The nonlinear logarithm
has an all-order polymer majorant:
`PolymerGas.sum_weighted_log_coefficients_le` bounds the weighted absolute
subset-coefficient sum through each polymer by its Dobrushin removal weight.
The proof uses the full exponential and logarithm series.
`sum_weighted_norm_log_coefficients_le` controls the sum of uniform norms for
continuous activities, using one boundary-independent negative-activity
majorant. Weighted site incidence controls connected families of arbitrary support size, without a
maximum-degree assumption. `PairedHaar.nonlinear_block_contraction` applies these estimates to the actual
conditional Haar activities. For arbitrary finite nonempty supports and
continuous local interactions with per-link `exp(8 |S|)` budget `R <= 1/2`,
it constructs the full generated interaction `Psi` and an explicit vacuum
constant, reconstructs the blocked density exactly as `exp(vacuum + sum Psi)`,
and proves `interactionNorm 8 Psi <= 4 exp(-2) R`, with `4 exp(-2) < 1`.
Every output term is local and Haar-centered, and its empty-support term is
zero. `effectiveInteraction` is the canonical support-indexed version of the
same construction. These constants precede all volumes and boundary values.
The proof sums the full exponential and logarithm series. Its spatial extension,
`effectiveInteraction_spatial_norm_le`, uses the complete interaction norm

`sup_l sum_(S containing l) exp(8 |S| + eta treeLength(S)) ||Phi_S||_sup`.

`PolymerGas.treeLength` is the infimum of costs of recursive metric networks
spanning the support; auxiliary vertices are allowed. It dominates diameter
and is subadditive along connected overlaps. The actual `halfLink` projection
identifies both halves of each block pair and is nonexpanding, so the same
spatial rate is retained. Disconnected logarithmic coefficients vanish exactly.
For every fixed `eta >= 0`, the same radius `1/2` and gain `4 exp(-2)` apply,
independently of volume and coarse fields. These are bounds on interaction
functions; higher derivative estimates remain separate.
`ScaleTwo.effectiveInteraction_gauge` proves that each extracted term retains
gauge invariance for the actual ordered SU(2) block map.

`ScaleTwo.InteractionState` carries the full local interaction, its vacuum
constant, Haar centering, gauge symmetry and the invariant radius `1/2`.
Its `density_block` theorem identifies the next state's density with the actual
conditional Haar integral. In `WilsonDyadicObservableFlow`, `iterate n j`
performs `j` such steps from torus side `2^j (n+3)` to side `n+3`.
`spatial_norm_iterate_le` gives `R_j <= (4 exp(-2))^j R_0`. The Wilson input has
spatial norm at most `64 |beta| exp(32+4 eta)`, so

`spatialIterationBeta eta = 1 / (128 exp(32+4 eta))`

supplies the radius for every volume and depth. The choice `eta = 1` gives an
explicit positive interval. At `eta = 0`, this recovers the earlier cardinality
threshold `iterationBeta`. All these constants precede volume and depth.

The same radius suffices for spatial clustering. For the complete generated
interaction, `interactionDensity_eq_polymerDensity` is an exact polymer
identity and `polymer_expectation_eq_realExpectation` identifies normalized
expectations. `interactionActivity_small` gives `ActivitySmall` with rate `eta`
and smallness `exp(-3)`. `crossingInput_wilson_iterates` supplies one crossing
input for every pair `(volume, depth)`. For continuous real marks supported on
`S,T`, with `S` nonempty and bounds `B,C`, the generated covariance is at most
`3 B C exp(3|S|+3|T|) exp(-eta polymerDist S T)` in absolute value. The vacuum
factor cancels exactly. `wilson_scaleLift_clustering` proves the same estimate
for the corresponding ordered-product pullbacks under the original Wilson law.

`ScaleFiber` is the explicit product of all Haar fluctuations in the finite
chain. `density_iterate_direct` and `action_route_eq_direct` identify the
staged generated density and marks with one integral over that product under
the original density. The partition is unchanged. `integral_directDensity`, `directProject_succ`
and `expectation_directProject` also hold for every positive continuous input
density, with no input smallness assumption. Every continuous mark, including
every finite product of marks, retains its original expectation. For general
marks, `covariance_directProject` keeps the exact correction
`E_generated[P(FG) - PF PG]`. Its unconditional bound is only `2 B C`, with no
spatial decay. `covariance_scaleLift` removes this correction exactly for
coarse-product pullbacks.
`retainedWilsonLoop_nonzero` proves that a nonzero coarse plaquette trace
survives every finite chain through its ordered-product pullback, which is
gauge invariant and Haar-centered.

`radiusSequence_step` instantiates `AffineRGStepBound` with the actual
interaction norms, gain `4 exp(-2)`, and zero error. The sequence is explicitly
padded by zero after its finite lattice chain ends; it does not posit further
scales on a fixed finite torus. `haarDiamond_interactionContract` supplies a
successor satisfying the strict bound in the existing OSLF forward modality;
`haarDiamond_spatialInteractionContract` supplies the spatial version.
The paired-Haar rewrite constructor itself contains no smallness condition.
This is a contraction of complete interaction functions with exact vacuum
extraction; no finite-coordinate dimension-16 extraction certificate or
analytic comparison with such a certificate is assumed.

The paired chart has explicit independent fluctuation coordinates: its two
fine halves share one coordinate. `ScaleTwo.fluctuationPlaquetteSupport` has
diameter at most 3, site incidence at most 128 and overlap degree at most 512,
uniformly in the torus size. `blockedDensity_gauge` transports gauge invariance
for every continuous generated fine density. The labelled polymer integration
identity keeps these dependency supports distinct from the retained coarse
supports, which contain only complete fine pairs.

The actual one-step Wilson conditional law now has a spatial bound.
`conditionalWilsonInteraction_spatial_norm_le` gives
`128 |beta| exp(4 a + 12 eta)` for its interaction norm with support weight
`a >= 0` and spatial rate `eta >= 0`, uniformly in volume and every retained
field. Thus `conditionalCovarianceBeta eta = 1/(256 exp(32+12 eta))` is a
positive sufficient threshold. If `|beta| <= conditionalCovarianceBeta eta`,
`conditionalCovariance_spatial_le` proves, for nonempty supports and continuous
local marks bounded by `B,C`,

`|P(FG)-PF PG| <= 3 B C exp(3|S|+3|T|) exp(-eta(dist(S,T)-2))`.

The same bound holds after averaging under the exact generated coarse density.
`wilsonPlaquetteMark` centers a plaquette under the original Wilson law and
retains its normalization `z` explicitly. It is gauge invariant, local and
bounded by `2|z|`; for two such marks the prefactor is
`12 |z| |w| exp(24)`. Coincident and nearby plaquettes are included. This is
an estimate for the first actual Wilson step; later steps have generated
interactions and transported marks, and require their own estimates.

The coordinate-rescaling lemmas in `WilsonBoundaryResponse.lean` prove that
an injective coordinate map with `d_fine = s · d_coarse` changes the admissible
exponent to `η_coarse = sη_fine`, without a volume factor. The two-separator assembly
uses the original link metric; scale-two iteration uses the successive coarse
metrics. The concrete scale-two map and its first
three ordered response identities are now proved. Finite repeated scale changes
now preserve the full interaction-function contract with a strict gain. Preservation of spatially weighted derivative
budgets under the successive generated product constraints is a separate
obligation.

A precise all-order target is a uniform bound
`sup_l sum_(l₂,...,lᵣ) exp(η τᵣ) |Cumᵣ| ≤ A · r! · R^(-r)` for every `r ≥ 2`,
with positive `η,R` before volume and boundary data, together with the
corresponding differentiated contact bounds and exact partition-indexed
conditioning identities: sum over every partition of the source marks the
outer cumulant of the conditional cumulants associated to its blocks, using
the generated marginal for the outer law. For this stronger all-order derivative
contract, preservation after extraction and rescaling with gain below one remains open. It does not follow
from the complete interaction-function norm bound. The weak-to-strong
trajectory and the continuum construction remain further obligations.

`StoppingScaleEntrance` records a quantitative entrance obligation on the
actual integrated Wilson density. Fixed `eta > 0` and `0 < rMin <= rMax` precede
the cutoff and volume. At cutoff `k`, the finite depth `j(k)` is independent of
volume, the stopped interaction has spatial norm at most `1/2`, and its physical
spacing satisfies `rMin <= 2^j(k) a(k) <= rMax`. The density identity includes
vacuum normalization. `coarseSpacing` and `physical_anchor_distance` give the
exact units conversion: the rate is `eta/r`, hence at least `m = eta/rMax`.
`uniform_pullback_clustering` makes its rate and prefactor uniform in cutoff
and volume when support sizes and amplitudes are uniformly bounded.

General transported observables can have spatial tails. `AnchoredObservableBound`
records an exact decomposition `F = sum_S f_S`, each piece supported on its
nonempty `S`, with budget

`sum_S exp(3|S| + eta treeLength(S union {x})) ||f_S||_sup <= B`.

`covariance_of_anchoredBounds` proves the bound `3 B C exp(-eta dist x y)`
for two such decompositions under the actual generated law. The number and
sizes of the pieces may depend on volume; their total budgets must be uniform.
`StoppingScaleEntrance.TransportControl` requires these budgets for `PF,PG`,
a physical anchor separation at least `D-delta`, and the independent bound
`|E_generated[P(FG)-PF PG]| <= epsilon exp(-m D)`. Its checked consequence is

`|Cov_original(F,G)| <= (3 B C exp(m delta) + epsilon) exp(-m D)`.

Every constant precedes cutoff and volume. Exact pullbacks satisfy the
conditional-covariance obligation with error zero (`transportControl_pullbacks`).
`covariance_le_of_local_approximation` also quantifies errors from approximating
projected marks by single local functions; those localization errors are charged
explicitly rather than discarded.

`covariance_eq_direct_add_scaleContributions` expands the original covariance
at every finite blocking depth into the final coarse covariance and the sum of
all discarded conditional-covariance contributions. Each contribution uses the
actual generated density and the transported original marks at that scale.
`wilsonPlaquette_covariance_scales` specializes this identity to centered,
gauge-invariant plaquettes at arbitrary positions and any real coupling.

The complete first generated logarithm is identified by
`log_coarseDensity_eq_generated`: its vacuum is
`-beta #plaquettes + effectiveVacuum`, and every extracted interaction
`effectiveInteraction S` remains in the sum. The normalized original mark is
the ratio of the marked and unmarked Haar integrals (`projected_integral`).
Neither the generated action nor its projected marks are replaced by a Wilson
ansatz. This reconstruction identifies the full interaction; it does not by
itself prove that a specified non-Wilson coefficient is nonzero.

There is also a decomposition retaining original plaquette labels:
`log_coarseDensity_eq_plaquetteLogFamily` includes the exact Wilson vacuum
factor and the complete logarithmic cluster family. Fix `eta >= 0` and
`|beta| <= 1/(128 exp(32+4 eta))`. For every volume and designated original
plaquette `p`, `plaquetteLogFamily_marked_spatial_budget` proves

`sum_(A containing p) exp(8|T_A| + eta treeLength(T_A union halfLink(supp p))) ||f_A||`
`<= 2 |beta| exp(24+4 eta)`.

Here `A` is a family of connected plaquette clusters, `p` belongs to its union,
`T_A` is its retained coarse support, and `f_A` is its exact logarithmic
coefficient. The norm is uniform over retained configurations. The tree length
allows ambient connecting vertices. The designated plaquette's location is
kept even when absent from `T_A`. The general compact-group theorem retains
`2 ||Phi_p|| exp(6|supp p|+eta treeLength(supp p))` on the right. These are
one-step coefficient bounds. Identifying and bounding source derivatives as
transported observables remains an additional step.

The second conditional law is now controlled as well. Fix `eta >= 0` and

`beta2(eta) = 1/(256 exp(64+56 eta)) > 0`.

At `|beta| <= beta2(eta)`, the two independent Haar fibers have plaquette
supports of size at most eight, diameter at most seven, incidence at most 128,
and separation at least the original separation minus six. Their complete
conditional interaction satisfies
`spatialInteractionNorm a eta <= 128 |beta| exp(8a+56 eta)`.
The signed identity is `R_direct2 = Q(R_first) + R_second(PF,PG)`, where `Q`
uses the full first generated density. For centered original plaquettes with
normalizations `z,w`, `secondGeneratedCovariance_wilsonPlaquette_le` proves

`|R_second(PF,PG;c)| <= 24 |z| |w| exp(48) exp(-eta (dist-6))`.

The same bound holds after averaging against the second exact marginal.
It is uniform over volume, positions and retained fields, including contacts.
The joint two-step remainder has the sharper prefactor `12 |z| |w| exp(48)`;
bounding it directly preserves cancellation between the two contributions.
These are fixed two-step spatial theorems. The threshold does not assert
arbitrary-depth spatial control of transported original marks.

There is also an unconditional depth-independent budget. For every positive
continuous density and every finite depth,
`sum_i |c_i(F,G)| <= (Var(F)+Var(G))/2`.
`sum_abs_wilsonPlaquette_scales_le` makes this at most `(z^2+w^2)/2` for
the original centered Wilson plaquettes, at every real beta and every volume.
This rules out unbounded absolute accumulation for uniformly bounded marks.
It supplies no decay with separation and no uniform bound for growing
cutoff normalizations.

The remainder can be bounded independently of depth if its per-scale spatial
estimate is uniform. Write `r_i = 2^i a`, `m = eta/rMax`, and `c_i` for the
contribution at scale `i`, ordered from fine to coarse. Fix `A >= 0` and
`D0 > 0` before cutoff and volume. The sufficient hypothesis is

`D >= D0  ==>  |c_i| <= A exp(-eta D/r_i)` for every eliminated scale.

`coarseSpacing_rev` proves the exact relation between each `r_i` and the
stopping spacing. `directRemainder_le_of_physicalScaleBounds` sums the estimates
without a depth factor: away from the diagonal its prefactor is
`A exp(-m D0)/(1-exp(-m D0))`. If the original marks are uniformly bounded by
`B0,C0`, `StoppingScaleEntrance.covarianceRemainder_le_of_scaleBounds` covers
near and coincident points as well, with

`epsilon = 2 B0 C0 exp(m D0) + A exp(-m D0)/(1-exp(-m D0))`.

For the two proved Wilson steps, the common amplitude is explicitly
`A = 24 |z| |w| exp(48+6 eta)` and `D = a dist(supp p,supp q)`.
`twoScaleCovariance_wilsonPlaquette_physical_le` discharges both per-scale
inequalities, and `twoStepRemainder_wilsonPlaquette_physical_le` applies the
depth-sum theorem at `j=2`, `4a <= rMax`, and `D >= D0 > 0`.
The general depth-sum theorem remains conditional beyond those two steps.

This supplies the remainder field of `TransportControl` once the per-scale
inequality is proved. The hypothesis is on the averaged covariance, so a
bound for every retained configuration is sufficient but unnecessary. Uniform
anchored budgets for the final projected marks remain a separate requirement.
The separate absolute-value bounds may lose cancellations between scales;
they are sufficient conditions, not necessary consequences of clustering.
Cutoff-dependent plaquette normalizations are not absorbed into uniform constants.
The contact estimate requires bounded original amplitudes. For renormalized
point fields with growing normalization, uniform contact control is not asserted;
the theorem at positive physical separation does not require those contact bounds.

The necessity of the remainder control is concrete. In
`MarginalBlindness.SU2Blocking`, let `F,G` be Haar-centered plaquette traces
at support distance greater than one and take `W = 1 + epsilon F G`,
`|epsilon| < 1`. Under the actual paired Haar map, `B(W)=1`, `PF=PG=0`,
but `P(FG)=epsilon v^2` and `Cov_W(F,G)=epsilon v^2`, where the fixed
four-link Haar variance `v` is strictly positive. Opposite transverse
plaquettes have distance at least `n+3` on side `2(n+3)`;
`no_uniform_covariance_bound` rules out a volume-uniform exponential bound
at `epsilon=1/2`. Retained coarse Wilson plaquettes still have variance `v`.
This rules out reliance on the coarse density and transported means alone.
The calibration family cannot satisfy the uniform positive-rate small
fine-interaction hypotheses: those would force the exponential bound just
ruled out. It does not refute the actual Wilson trajectory.

`strongCouplingEntrance` constructs an actual entrance family with fixed small
Wilson coupling, `a(k)=2^(-k)`, depth `k`, and stopping spacing one. This proves
the stopping interface is nonempty. `WeakCouplingEntranceObligation` separately
states the unproved target with `a(k) -> 0` and `beta(k) -> infinity`. Its
existence, the needed observable budgets and the uniform per-scale inequality
above along such a trajectory are open. The generated conditional law at scale
`i` has density `W_i(chart(c,f))/W_(i+1)(c)` against fluctuation Haar measure;
its outer average uses the normalized generated density `W_(i+1)`.
Smallness of the final density alone gives neither this bound nor control of
the transported observables. Nonzero observables at each finite cutoff do not
establish a nontrivial continuum limit. Construction, Euclidean covariance,
reflection compatibility and quantum-field reconstruction remain separate.

The reproducible [planar SU(2) diagnostic](../../../../../tools/yang-mills/su2_planar_block_diagnostic.py)
examines a two-dimensional open patch through exact character-convolution
formulas, quadrature and sampled direct/staged Haar integrals. It tests couplings
from zero to 16, checks ordered-product gauge identities, and records generated
non-Wilson logarithmic components. Mode and quadrature refinements and sampling
errors are reported. These finite computations do not certify four-dimensional
uniform bounds. The `--covariance` mode records both terms of the covariance
identity, original and retained variances, and the two-scale contribution sum.
For independent original plaquettes, the nonzero coarse covariance cancels the
averaged conditional covariance; either term alone misrepresents the original
correlation. The planar setting is the open-boundary Euclidean example in
[Kanwar and Wagman](https://arxiv.org/abs/2103.02602); the spatial polymer estimates
are proved separately in Lean. [Ueltschi's cluster-expansion criteria](https://arxiv.org/abs/math-ph/0304003)
likewise require strengthened weighted hypotheses to obtain spatial decay.
For a rigorous example of loss of locality under blocking,
[van Enter, Fernandez and Sokal](https://arxiv.org/abs/hep-lat/9210032),
Theorem 4.1, treats scale-two decimation of the two-dimensional nearest-neighbour
Ising model at zero field and coupling greater than
`arcosh(1+sqrt(2))/2`. Its image has no quasilocal specification. These hypotheses
do not establish a corresponding pathology for compact SU(2); they distinguish
existence of an exact marginal from the uniform locality needed for iteration.

The `--weak-coupling` diagnostic tests beta from 1 to 128 with two discarded
scales, 128/256-node quadrature, character-tail envelopes and independent exact-law
rejection sampling in real arithmetic. It records floating-point and sampling
diagnostics separately; these are not certified error bounds. The raw absolute
discarded sum peaks near beta 2 and falls on the later tested couplings, whereas
its ratio to the original variance rises to about 0.437 at beta 128. Rescaling
the two marks by beta gives a budget about 0.653 at that coupling. Thus small
unrescaled covariance alone does not establish control of renormalized marks.
This two-dimensional, two-step experiment tests neither long-distance decay
nor uniformity over arbitrary blocking depths in four dimensions.

`WilsonMaxwellBlock` tests a necessary weak-coupling property of this same
ordered-product map. At the trivial SU(2) connection its derivative is
`Q A(x,mu)=A(2x,mu)+A(2x+e_mu,mu)`. The eliminated fields satisfy `QA=0`;
the gauge directions removed are exactly `grad(phi)` with `Q grad(phi)=0`.
For every four-dimensional torus of fine side `2(n+3)`,
`uniform_fluctuation_gap` proves

```
sum_p curl(A,p)^2 >= (1/4096) dist_L2(A, fiber-preserving gradients)^2.
```

The constant precedes volume. The norm is the unnormalized sum over fine
links, and each positively oriented plaquette is counted once. An explicit
coordinate-path gauge and a finite Stokes identity on the existing `3^4`
cell prove the estimate; finite Fourier sampling is not used in its proof.
The same constant works for every finite color sum.
`transverseField_not_gauge` exhibits an eliminated field with nonzero
curvature; `physicalSubspace_nontrivial` proves the orthogonal physical
sector is nonzero at every volume. The exact Haar chart's `identityFiberCurve` realizes kernel
variations supplied by differentiable SU(2) paths without changing the coarse
field. This is a gap for fluctuations inside one integration fiber; the
retained Maxwell field is not asserted to have a mass gap.

The normalization is explicit. `potential_eq_matrixSquare` proves
`1-Re tr(U)/2 = (1/4) sum_ij |(U-I)_ij|^2`. For a differentiable link path
with tangent `i a.sigma`, `tendsto_wilsonPlaquette_quadratic` gives the
leading potential `(1/2) sum_color curl(a)_color^2`.
`ScaleTwo.tendsto_identityFiberDensity_quadratic` proves that the full
negative log Wilson density along the exact identity fiber, divided by
the squared path parameter, tends to
`(beta/2) sum_(p,color) curl(a_color,p)^2`.
`tendsto_conditionalAction_quadratic` gives the same limit for the centered
negative log of the normalized conditional density, relative to Haar measure.
`Gaussian.law` is a normalized centered Gaussian for one color on the
gauge-orthogonal eliminated sector. For `beta>0`, its covariance is the
inverse of `beta * curl-adjoint * curl`,
and `Gaussian.variance_le` proves `Var(<u,A>) <=4096 ||u||^2/beta` for
every `beta>0`, uniformly in volume. `curvature_covariance_eq` identifies
local field-strength tests through their exact spectral covariance.

`Spatial.curvature_covariance_eq_projection` identifies the curvature covariance
as `K(p,q)/beta`, where `K=D(D*D)^(-1)D*` is the orthogonal projection onto
the physical curl image. Its diagonal is at most one. The local pair
projection onto `ker Q` gives the finite-range plaquette operator `C P C*`;
`physicalCurl_adjoint_val` identifies it with the physical operator. No
locality is assumed for the gauge-orthogonal projection.
`Spatial.curvature_covariance_decay` proves

```
|Cov(curl(A,p),curl(A,q))| <= exp(1)/beta * exp(-m dist(p,q)),
m = 1/6291456 > 0.
```

These constants precede all volumes, positive couplings and plaquettes.
Distance is the existing circle-sup distance between fine plaquette base
points; contacts and periodic seams are included. Finite propagation and a
geometric approximation to the spectral projection prove the estimate.

`Gaussian.energyMark` is `(beta/2)` times the centered sum of the three
squared curvature colors, under three independent copies of the normalized
law. The Gaussian fourth and mixed moments are independently proved in
`ProbabilityTheory/Moments/Gaussian.lean`, including degenerate laws.
`energyMark_covariance_eq` gives exactly `(3/2) K(p,q)^2`: the beta factors
cancel. The spatial rate is `2m`, with coefficient `C_E=(3/2)exp(2)`.
`energyMark_covariance_weighted_sum` bounds the row weighted by
`exp(m dist)` by `16 C_E exponentialVolumeBound 4 m`; this last volume bound
is `64 (1-exp(-m/4))^(-4)`. The unweighted row sum has the sharper bound
`3/2`, and `exists_energyMark_variance_pos` proves nonzero variance at every
volume and positive beta. This row norm is not identified with v14's
proposed fluctuation factor `1.65`.

`energyMarkWithBackground_covariance` keeps the extra term
`beta K(p,q) sum_a h_p(a) h_q(a)` for an explicitly supplied retained
curvature. If both `beta sum_a h_p(a)^2` and `beta sum_a h_q(a)^2` are at
most `B`, `energyMarkWithBackground_covariance_error` bounds the extra term
by `B exp(1) exp(-m dist)`. Thus even backgrounds of order `beta^(-1/2)`
can change normalized energy covariance by order one. The assignment of
these backgrounds to the nonlinear Wilson fiber is still an obligation.

`ScaleTwo.conditionalLaw` is the actual probability measure with density
`fineDensity n beta (chart n (c,f)) / coarseDensity n beta c`
relative to fluctuation Haar. `integral_conditionalLaw` identifies its
expectation with the existing projection, and `covariance_conditionalLaw`
identifies its covariance with the discarded term. The generic
`WilsonBlockElimination.normalizedLaw` supplies the same identification for
any positive continuous weight on a compact probability space.

`LocalRemainder.potential_quadratic_remainder` proves a local nonlinear
estimate. For four actual SU(2) matrices with Frobenius increments
`delta_i=v_i-I` of size at most `0<=r<=1`, set
`L=delta_0+delta_1-delta_2-delta_3`. Then

```
|V(v0 v1 v2^-1 v3^-1) - (1/4)||L||_F^2| <= (273/4)r^3.
```

The ordered products and inverse corrections remain explicit.
`ScaleTwo.conditionalPlaquette_quadratic_remainder` specializes this to
four links in the exact nonlinear block fiber. At local fluctuation size
`R/sqrt(beta)`, `conditionalPlaquette_remainder_scaled` gives the normalized
error `(273/4)R^3/sqrt(beta)` when `R^2<=beta`. For `delta>0`,
`conditionalPlaquette_remainder_le` gives error at most `delta` once
`beta >= max(R^2,((273/4)R^3/delta)^2)` and `beta>0`. This is a local
pointwise estimate, not a probability bound for an entire small-field volume.

`WilsonBlockGauge` proves the nonlinear counterpart on the exact identity
fiber `B(U)=I`. Its coordinate-path gauge fixes all even anchors and preserves
`B(U)` for every retained field. Each squared Frobenius link deviation after
gauge fixing is at most `64` times the curvature energy in at most eight
plaquettes, of radius at most two and incidence at most `512`. The sharper
slot count gives the global constant `4096`. These constants precede volume;
there is no coupling or small-field premise. The actual gauge derivative is
`A-gradient(gaugePotential A)`. For arbitrary retained fields the relative
local estimate keeps `referenceLift(B(U))` explicitly, with the same constant `64`.

`ScaleTwo.TreeGauge` proves the exact Haar reduction. The gauge depends only
on the original tree coordinates; conditional left/right translations of the
remaining coordinates form a measure-preserving skew product. For every real
beta and retained field c, `integral_conditional_gaugeFix` identifies every
continuous gauge-fixed mark with its integral on the rooted section.
`integral_reducedWeight` preserves the exact normalizer `coarseDensity n beta c`.
`conditionalCovariance_wilsonPlaquette_eq_reduced` applies this to the original
Wilson marks in the discarded-covariance ledger.

The actual identity fiber now has physically normalized moments, uniformly in
volume and at every beta>0. The Haar Ward identity and the two-sided action
comparison give `log_identity_partition_ratio_le`. Exact partial gauge
reduction identifies this constrained fiber with the complete Wilson measure
whose retained skeleton links are pinned to the identity. Site-reflection
Cauchy–Schwarz and unit-cell chessboard dissemination in
`WilsonReflectionPositivity` then prove `conditional_plaquette_source_le`:

`E exp(beta Vp/32) <= M0 = exp(32 log 2097152)`.

The fine period is even for every coarse period n+3, including odd periods.
Reflected plaquette multiplicity is at most 16; the source leaves half the
original Wilson action. All normalization denominators are preserved.
`conditional_scaled_link_moment_le` gives
`E[(beta ||gfix U_l-I||_HS^2)^k] <= Ck = 65536^k k! M0` for every integer k>=1.
The constants precede volume, coupling and position. The sharper first-moment
link bound is `2048*1024 log 2097152`. Earlier Haar-ball concentration estimates
remain available, but physical-scale moments no longer depend on choosing a
fixed-radius event.

`conditional_remainder_l2_le` gives `546 sqrt(C3)/sqrt(beta)` for the
normalized cubic remainder on the whole compact group. Both terms are actual
rooted group increments under the same nonlinear law, with quadratic mark
`Qp=(1/4)||delta0+delta1-delta2-delta3||_HS^2`.
`conditional_energy_covariance_error` gives
`4368 sqrt(C2) sqrt(C3)/sqrt(beta)` for replacing the two beta-normalized
plaquette energies by those quadratic marks in the covariance. This is a
pointwise estimate for two plaquettes, without a spatial weight or Gaussian
measure substitution.

For a specified family A of reflected unit-cell plaquettes,
`conditional_bad_pattern_le_exp` gives probability at most
`exp(-beta s |A|/64)` that every selected action is at least s>0, when
`beta >= max(1,2048 log(2097152)/s)`. The threshold precedes volume and family.
These are marks in one reflection orbit, counted with their actual cell
multiplicities. This tail estimate alone asserts neither a whole-volume
small-field event nor connected covariance decay; the local reconstruction
below supplies the latter through additional exact integration identities.
`not_uniform_identity_centered_flat_background` proves that even flat
retained fields obstruct an identity-centered bound in the fixed anchor gauge:
the second retained link equals c_l exactly, so its scaled mean square is
`beta ||c_l-I||_HS^2`. A relative lift or background minimizer is needed.

`gaugeFix_potential_quadratic_remainder` on `B(U)=I` requires only local
gauge-invariant curvature smallness: squared plaquette deviations at most
`r^2/512` in a neighborhood of at most 32 plaquettes, radius three, give the
same cubic remainder `(273/4)r^3` for the gauge-fixed links when `0<=r<=1`.
For arbitrary retained fields,
`gaugeFix_potential_quadratic_remainder_of_reference` additionally assumes
reference-link increments at most `s`, with `r,s>=0` and `r+s<=1`, and gives
`(273/4)(r+s)^3`. Reference smallness is not inferred from curvature alone.
The global physical moments and integrated remainder above now pay all local
configurations under the identity-fiber law.

The remaining comparison concerns beta-normalized Wilson energies under
`conditionalLaw`, averaged under the generated coarse law. It must retain
the background-linear term and bound spatially weighted local large-field
contributions. The logarithmic coordinates and normalized Haar Jacobian are
now exact in `SU2WilsonCoordinates` and `SU2WilsonSmallField`. A
nontrivial background can change the quadratic operator as well as its mean.
The exact rooted Haar reduction does not identify a Euclidean Gaussian law.
The proved energy-covariance error has no spatial decay; summing its envelope
over partners introduces volume. A weighted row bound on the error, and the
change from the nonlinear law to a specified Gaussian law, remain open.
Later scales also require estimates for generated interactions and transported
marks. Neither weak-to-strong entrance nor continuum construction follows
from these quadratic and normalized nonlinear results.

For v14 Appendix F.3, the new estimates supply actual physical moments and
local large-field costs. They do not yet supply analytic cumulants with radius
loss, control beyond the small retained-link chart below, or Appendix O.6's
fluctuation normalization factor 1.65. The Gaussian covariance row bound 3/2
is a different quantity. Appendix E.1's positive-time heat-kernel block also remains distinct
from the deterministic ordered-product map proved here.

The [Maxwell block diagnostic](../../../../../tools/yang-mills/maxwell_block_gap_diagnostic.py)
removes precisely the fiber-preserving gauge modes in a 16-site Bloch cell.
Refining the coarse momentum grid from side 4 to 6, with additional low
momenta down to `2*pi/10^8` and seeded samples, gives a minimum sampled
eigenvalue about `0.7084974` and eigenpair residuals below `4e-14`.
It also checks ordered quaternion products and the Wilson quadratic
normalization. The `--spatial` mode compares the local pair-projection
formula with the gauge-orthogonal covariance and transforms complete finite
Fourier grids back to position space. Refinement from grid side four to six
gives energy variance `0.2292544` then `0.2292317`; the side-six representation,
idempotence and imaginary residuals are below `8.76e-13`, `6.68e-15` and
`1.70e-17`. These are floating-point diagnostics, separate from the proved
uniform bounds. [Dimock's axial-gauge analysis](https://arxiv.org/html/1410.2798v3),
Proposition 6, provides a related local-coercivity strategy for real Abelian
fields with an averaged block map, principally in dimension three and with
odd block side. Those hypotheses differ from the anchored scale-two map
proved here; its constants have not been imported.


### Nonlinear logarithmic fluctuations and relative centering

`SU2WilsonCoordinates` gives the exact SU(2) exponential chart on the
radius-pi ball in R^3, with normalized Haar density
`J(a)=sinc(||a||)^2/(2*pi^2)`. `SU2WilsonSmallField.sectionConfig` preserves the
original ordered coarse-link products. `law_eq_hamiltonian` identifies the
full logarithmic law with density `exp(-H)/coarseDensity`, where
`H=beta*action-sum_l log J(A_l)` relative to product Euclidean volume.

For the identity retained field, fix
`r*=1/(33554432 exp(4))` and `beta*=1048576 exp(2)` before the volume.
At `beta>=beta*` and `||A||_infty<=r*`, the actual Hessian satisfies

```
(beta/16384) sum_l ||h_l||^2 <= D^2 H(A)[h,h]
                           <=512 beta sum_l ||h_l||^2.
```

`hamiltonian_hessian_local` gives range one in the fine circle sup metric.
The Haar curvature is diagonal; plaquette incidence keeps the perturbation
bound independent of volume. The exact zero action Hessian is the Maxwell
curl form, retaining the Wilson leading coefficient beta/2.
`hessian_mul_inverse` and `inverse_mul_hessian` prove a two-sided inverse.
Its Hilbert operator norm is at most `16384/beta`; with
`eta*=1/33554432` and `C*=49152 exp(1) exponentialVolumeBound 4 eta*`,
`inverseHessian_weighted_row` gives

```
sum_j exp(eta* dist(i,j)) |(H^-1)_ij| <= C*/beta.
```

The indices include all three color coordinates. This is a pointwise
inverse-Hessian estimate. The nonlinear covariance theorem below is proved
separately through bounded-domain tensorization and exact local updates.

`smallFieldLaw` is exact conditioning on the sup ball of radius r.
For `0<r<=pi`, it is a probability measure with density
`exp(-H)/smallNormalizer` on that ball. The original chart probability is
exactly `smallNormalizer/coarseDensity`; there is no asserted uniform lower
bound on this probability as the volume grows.

For retained fields `c_l=exp(B_l)`, the same Hessian bounds hold whenever
`||A||_infty+||B||_infty<=r*`. Define

```
rc = min(r*/4, 1/(196608 C* exp(4))),
beta_c = max(beta*, 3072 C* exp(2)),
bc = min(rc, rc/(12288 C* exp(4))).
```

`exists_analytic_minimum` proves, for every volume, `beta>=beta_c` and
`||B||_infty<=bc`, an actual unique minimum A* on the closed rc chart, with
`||A*||_infty<rc`, `D H(A*)=0` and
`||A*||_infty<=6144 C* exp(4) ||B||_infty`.
`hamiltonian_background_taylor_lower` gives quadratic growth with coefficient
`beta/32768`. The center has a local real analytic stationary continuation
in B. Its analytic neighborhood is not yet quantitatively uniform.
The hypothesis is on link logarithms in the fixed gauge, not merely
plaquette curvature.

`norm_haarPotential_third_le` bounds the one-link Haar third derivative by
`2048 exp(3)` on the unit chart. The full centered exponent satisfies
`|R(h)|<=1024 beta exp(4) ||h||_infty sum_l ||h_l||^2`.
`hamiltonian_background_quadratic_sandwich` gives
`Q(h)/2<=H(A*+h)-H(A*)<=3Q(h)/2` on the centering chart, where Q is half
the full Hessian form at A*. Both the center and Hessian include the Haar
contribution. This pointwise comparison does not bound a partition ratio or
nonlinear covariance uniformly in volume.

The actual ball chart now has a dimension-independent scalar variance theorem.
`ProbabilityTheory.LogConcave` proves the interval Brascamp–Lieb inequality,
the exact marginal Hessian and its Schur lower bound on a fixed parameter
slice, finite-box induction and passage to product balls by convex barriers.
The lower curvature constant is preserved. Local C² extension resolves chart
regularity. The Wilson theorem retains the complete Haar Hamiltonian.

Fix `fluctuationRadius = r*/4`, `C_A = 49152` and
`C_V = 824633720832 exp(8)` before volume, subset and exterior data. For
`beta>=beta*` and `0<r<=fluctuationRadius`,
`smallFieldLaw_variance_le` gives `Var(F)<=16384 E(G)/beta` for globally C²
`F,G` whose Euclidean squared gradient is bounded by G on the doubled chart.
`frozenSmallFieldLaw_variance_le` gives the same inequality for any subset of
free links, with every exterior link of norm at most r and the exact frozen
normalizer.

Actual conjugation symmetries force zero coordinate means in the full
identity-background chart law. The physical-observable bounds are

```
beta E |A_l|^2 <= 49152,
Var(beta V_p) <= 824633720832 exp(8).
```

`V_p` is the actual Wilson plaquette on the ordered section. Its derivative
majorant uses only its four fine links. `exists_plaquette_variance_pos` gives
an integrated-link plaquette with strictly positive variance at every volume,
for any beta>0 and 0<r<=pi. Frozen exteriors retain shifted means:
`beta E |A_l|^2 <= C_A + beta |E A_l|^2`, and their plaquette bound includes
`16384 beta G_p(frozenMeanField)`, where
`G_p(A)=(16 exp(4))^2 sum_(four links) |extendField A|^2`. These frozen
variables are co-tree coordinates within the identity coarse fiber; the
result does not extend to arbitrary retained coarse configurations.

`chart_project` and `chart_fiberCovariance` identify these frozen laws with
the existing exact weighted integration maps. Their generated exterior
weight and conditional-mean covariance are explicit in
`smallFieldLaw_covariance_decomposition`; `chart_plaquette_fiberVariance_le`
instantiates its fiber term with the quantitative bound.
`law_covariance_chart_partition` retains the original chart and complement
probabilities, both covariances, and the product of differences of conditional
means. No small-field approximation of the whole-volume law is inferred.
`frozenSmallFieldLaw_local` proves that admissible exterior changes farther
than one unit from the integrated subset leave its normalized law unchanged,
at every real beta and 0<r<pi.

The same actual law now has a proved spatial covariance budget in
`SU2WilsonSmallFieldSpatial`. The reusable bounded-domain theorem
`LogConcave.euclideanBlock_variance_colours_le` gives the all-L2 constant
`(3+2C/c)^k` for `2^k` colour blocks under the proved chart curvature
hypotheses. The eight colours are direction and site parity; no two distinct
links of one colour share a plaquette. For the Wilson curvature constants, fix

```
K = 16777219^3, gamma = 1/(8K), eta = gamma/16,
C0 = C_V exp(gamma/2), Csp = 16 C0 exponentialVolumeBound 4 eta.
```

`smallFieldLaw_approximate_tensorization` bounds variance by K times the
sum of the eight conditional variances. `variance_heatBath_le` contracts
variance by `exp(-gamma)` per random-scan update. Invariance, symmetry and
positivity are proved for the actual operator. The same K and contraction
hold for any frozen subset whose exterior norms are at most `2r`, retaining
the conditional means. The earlier background-dependent moment budgets
also apply when the exterior norms are at most `r`.

The existing normalized weighted projections have exact colour-wise product
laws, including the Haar density, and continuous representatives on the
compact chart. `compactHeatBath_iterate_ball` proves support expansion by
at most one fine-lattice unit per update. Exact conditional factorization
makes the early covariance corrections vanish for disjoint marks. Combining
`floor(dist/4)` updates with Cauchy–Schwarz and the plaquette variance gives
`plaquette_covariance_decay` and `plaquette_covariance_weighted_sum`:

```
|Cov(beta V_p, beta V_q)| <= C0 exp(-(gamma/8) separation(p,q)),
sum_q exp(eta separation(p,q)) |Cov(beta V_p,beta V_q)| <= Csp.
```

All constants precede `beta>=beta*`, `0<r<=fluctuationRadius`, volume and
plaquette. Separation is the original fine-lattice circle sup distance
between plaquette base sites. Diagonal and nearby terms are included.
`exists_uniform_plaquette_covariance` states this quantifier order;
`exists_nonconstant_plaquette_with_spatial_budget` retains a positive-variance
plaquette at each volume. The result concerns the identity-background
product-ball conditioning. A frozen-exterior spatial row sum uniform in beta
is not inferred from its contraction and shifted-mean budget.

`chart_plaquette_covariance_budget` transports the bound through an actual
selected integration: it bounds the weighted absolute value of the sum of
exterior mean covariance and averaged fibre covariance. It does not give
separate spatial bounds for those two terms. The chart/complement identity
records the terms that a whole-volume restriction would leave unpaid; the
local reconstruction below controls the complete original covariance.

These results supply scalar and spatial fluctuation control on the specified
chart for a concrete version of v14 Appendix F.3 B2/J.6. The independent
bounded-domain proof does not invoke Ascolani–Lavenant–Zanella Corollary 3.7:
its global finite-potential hypotheses do not directly cover the hard chart.
The Hessian ratio `2^23` is not claimed as its tensorization constant here.
The existing Maxwell diagnostic's `--comparison-side 6` mode gives the exact
integer value `-28998` for the all-ones test of `diag(Q)-|offdiag(Q)|`.
This excludes positivity of that tested comparison matrix, not other methods;
it is computation rather than a Lean certificate.

Local reconstruction under the original identity-fiber law and absolute
conditional covariance averaged over the actual coarse law, including the
second generated scale, are proved below.
Analytic cumulants with common radius loss, arbitrary-depth generated-interaction
stability and the positive-time heat-kernel implementation remain separate.
`currentYangMillsSmallField_packet`, `currentYangMillsSmallFieldFluctuation_packet`,
`currentYangMillsSmallFieldSpatial_packet` and `yangMillsWilsonSmallFieldNode`
record the proved scope in `ProofState`.

### Local reconstruction on the original identity fiber

`SU2WilsonLargeField` uses a fixed outer working radius
`r0 = fluctuationRadius/2`, together with an auxiliary inner cutoff
`rho_beta = sqrt(A/beta)`, where `A=2^1100`. The explicit threshold
`betaLF=max(couplingThreshold,A/r0^2)` ensures `0<rho_beta<=r0`.
The original ordered scale-two map and normalized Wilson law are unchanged.

`patternGoodRegion` excludes the radius-two collar of the physical bad mask.
Its actual conditional kernels retain the Wilson action, logarithmic Haar
Jacobian and normalizer; locality permits arbitrary distant bad fields.
Boundary response estimates keep shifted means and exact generated exterior
laws. `markedGoodRegion` additionally keeps both marked plaquette supports.
`integral_patternEliminatedLaw`, `covariance_patternEliminatedLaw` and
`patternEliminatedLaw_bad_event` prove that its generated product-Haar density
preserves all retained continuous moments, their complete covariance and
every physical bad-mask event.

The generated logarithmic density has explicit short terms, reference and
vacuum corrections, large-field action terms and supported normalizer shells.
Shell supports include their dependence on the bad mask. Positive finite
activation labels preserve the exact generated field marginal. The physical
bad union of two replicas obeys a joint tail bound; it is not treated as a
family of independent sites. Original fourth moments pay the replica mark.
The complete diameter-weighted support-incidence row is at most `1/8`.

`reducedPlaquette_covariance_connected_integral` identifies the original
covariance with one half of its connected replica integral. Disconnected
contributions vanish by a local replica swap of the complete selected
density, retaining both normalizers. `FiniteWitnesses.support_patch_connection_le`
first reduces connections to paths of distinct labels before applying the
joint tail bound; its deterministic walk overcount then sums to `1/7`.

Set `R=2^128`, `delta=SU2WilsonSmallField.Spatial.heatBathRate/256` and
`eta=delta/2`. With `E=energySquareBudget`, `C2=thermalLinkMoment 2` and
`P=4*ballCardBound(R+2)`, the explicit constants are

```
D = (16*C2 + (2*E/7)*P) * exp(delta*(2*R+6)),
C = 16*D*exponentialVolumeBound 4 eta.
```

For every volume `n`, coupling `beta>=betaLF` and plaquette `p`,
`conditional_plaquette_covariance_weighted_sum` gives

```
sum_q exp(eta*separation(p,q)) *
  |Cov_{conditionalLaw n beta 1}(beta V_p,beta V_q)| <= C.
```

`conditional_plaquette_covariance_decay` gives the pointwise prefactor `D`
and rate `delta`. The geometry is the original fine circle sup metric on
side `2(n+3)` in dimension four. `exists_original_spatial_covariance_bounds`
puts the positive rate, finite positive constant and positive threshold before
volume, coupling and marks. Nearby and diagonal terms use the original
physical moment estimate. `exists_conditional_plaquette_variance_pos` gives
at least one positive-variance plaquette at each volume and every `beta>0`.
`currentYangMillsLocalReconstruction_packet` and
`yangMillsWilsonLocalReconstructionNode` record both results in `ProofState`.

This is the complete covariance under the original identity-fiber law,
without whole-volume small-chart conditioning. The extension averaged under
the actual retained coarse distribution and the second generated scale follow
below. Gaussian comparison, arbitrary-depth stability, transported means,
all-order cumulants, weak-to-strong entrance and continuum construction still
require estimates.


### Averaged reconstruction under the actual coarse law

`SU2WilsonLargeField.Retained` extends the spatial estimate to physical
plaquette fluctuations averaged over the retained field produced by exact
Wilson blocking. For the ordered chart, write

```
W(c,f) = exp(-beta * S(chart(c,f))),  Z(c) = integral W(c,f) dH_f,
Ztotal = integral Z(c) dH_c,
dnu_c(f) = W(c,f)/Z(c) dH_f,  dmubar(c) = Z(c)/Ztotal dH_c.
```

The shared-background replica law has density
`W(c,f)*W(c,g)/(Z(c)*Ztotal)` against `H_c*H_f*H_g`. Its two reconstructed
fine marginals are the original Wilson law. The replicas are independent
conditionally on `c`; that independence is used only before averaging.
`pairEliminatedReplicaLaw_eq` preserves the inverse conditional partition
through the protected local integration.

`SU2WilsonAssembly.Periodic` proves an all-side finite-periodic partition
comparison. `ScaleTwo.FullSource` gives physical selected-set exponential
moments under the original Wilson law, its coarse marginal and its shared
replicas. These pay both relative-field defects and coarse-curvature
witnesses. The background-relative charts retain ordered products and
periodic holonomies. Protected normalizer shells keep every action and Haar
correction, the common pair bad mask and the coupled bad-pair reference law.
Their complete diameter-weighted support row is at most `1/8`.

`retained_disconnected_generated_integral` cancels disconnected terms at
fixed retained field. `averaged_abs_conditional_covariance_connected_integral`
uses the measurable sign of that field's conditional covariance, preserving
the absolute value inside the coarse average. The surviving physical marked
connection has prefactor `M/7`; the exact replica factor `1/2` gives `M/14`
for separated plaquettes. The physical moment budget `M/2` covers contacts.

With `lambda=RelativeBackground.boundaryRate`,
`delta=retainedSpatialRate=lambda/16`, `R=retainedProtectionScale`,
`M=replicaMarkBudget` and `P=4*ballCardBound(R+2)`, set

```
D = (M/2 + M*P/14) * exp(delta*(2*R+6)),
eta = delta/2,
C = 16*D*exponentialVolumeBound 4 eta.
```

The positive threshold is `retainedCouplingThreshold`. It includes the
relative-chart coercivity, thermal-cutoff and coarse-curvature thresholds.
All constants are explicit and precede volume, coupling, retained fields and
plaquette positions. On every four-torus of side `2(n+3)`, for every
`beta>=retainedCouplingThreshold`, the theorem
`averaged_conditional_plaquette_covariance_weighted_sum` proves

```
sum_q exp(eta*separation(p,q)) *
  integral |Cov_nu_c(beta V_p,beta V_q)| dmubar(c) <= C.
```

`averaged_conditional_plaquette_covariance_decay` gives the corresponding
pointwise bound `D*exp(-delta*separation(p,q))`.
`exists_averaged_spatial_covariance_bounds` records the quantifier order.
`exists_averaged_conditional_plaquette_variance_pos` retains a physical
plaquette with strictly positive averaged conditional variance in every
volume and every `beta>0`.

`plaquette_covariance_transport_remainder_weighted_sum` gives the same row
budget for `|Cov_fine(beta V_p,beta V_q)-Cov_coarse(P(beta V_p),P(beta V_q))|`.
Here `P` is the actual conditional expectation, with the generated density
and its normalization unchanged. This controls the discarded part for these
marks in one Wilson blocking step. The following result controls the second
discarded contribution for the transported original marks. Spatial control of
transported means and general transported observables remains open.
`currentYangMillsAveragedReconstruction_packet` and
`yangMillsWilsonAveragedReconstructionNode` record the combined scope.

### Spatial control at the second generated scale

`SU2WilsonLargeField.TwoScale` treats the actual two-step problem on four-tori
of original side `4(n+3)`. With successive ordered-product blocks, set

```
W0 = exp(-beta*S),
Wi+1(c) = integral Wi(chart_i(c,f)) dH_f,
dmu_i = Wi/Z0 dH_i,
F0_p = beta V_p,  F1_p = P0 F0_p,  F2_p = P1 F1_p.
```

Every `Pi` is the actual normalized conditional expectation. The second
conditional law is `dnu1_c(f) = W1(chart_1(c,f))/W2(c) dH_f`; all generated
interactions and inverse conditional normalizers remain. The main theorem
`secondGenerated_conditional_covariance_weighted_sum` proves

```
sum_q exp(eta2*d0(p,q)) * integral |Cov_nu1_c(F1_p,F1_q)| dmu2(c) <= C2.
```

The marks are evaluated on the second chart, and `d0` is original fine-lattice
separation. The positive rate, finite positive budget and positive threshold
precede every volume, coupling `beta>=beta2`, and original insertion pair.
Nearby and coincident marks are included; there is no whole-volume small-field
condition or uniform-in-coarse-field claim.

The proof first reconstructs the composite scale-four fiber. The local
`TwoScale` results in `SU2WilsonSmallField` and `SU2WilsonSmallFieldSpatial`
retain both eliminated coordinate families and the changed middle-reference
bridges. Original plaquette dependencies have at most eight coordinates and
diameter at most ten. Joint physical sources pay the retained witness
multiplicity of `512`. Protected action corrections, Haar factors and
normalizer shells have a combined weighted support row at most `1/8`.
Disconnected terms cancel at each fixed final coarse field before taking the
absolute average. Physical moments pay the near and diagonal terms.

Write `etaComposite,CComposite,betaComposite` for the explicit constants in
`TwoScale.averaged_conditional_plaquette_covariance_weighted_sum`, and
`etaFirst,CFirst,betaFirst` for those of the preceding `Retained` theorem.
The conditional-covariance tower gives

```
eta2 = min(etaComposite,etaFirst),
C2 = CComposite+CFirst,
beta2 = max(betaComposite,betaFirst).
```

`exists_secondGenerated_spatial_covariance_bounds` records the quantifier
order. The budget increases, the rate is no larger and the threshold no smaller
than at the first step; no contraction is proved by this envelope.

`covariance_twoStep_decomposition` in `WilsonDyadicObservableFlow`, namespace
`SU2WilsonAssembly.ScaleTwo`, retains both discarded terms exactly:

```
Cov_mu0(F,G) = Cov_mu2(P1 P0 F,P1 P0 G)
  + integral Cov_nu1_c(P0 F,P0 G) dmu2(c)
  + integral Cov_nu0_b(F,G) dmu1(b).
```

Direct and staged integration agree. For the original physical plaquette
family, `plaquette_covariance_twoStep_remainder_weighted_sum` bounds the
weighted row of the absolute fine-to-final covariance difference by
`CComposite` at rate `etaComposite` for `beta>=betaComposite`. It leaves the
covariance of the final transported means explicit.

`twoStep_retainedWilsonLoop` separately proves that the fine pullback of each
coarse plaquette trace is gauge invariant, projects exactly to that trace, and
remains nonconstant at every real coupling. This is a different family from
the original fine plaquette energies in the spatial estimate.
`currentYangMillsSecondGeneratedReconstruction_packet` and
`yangMillsWilsonSecondGeneratedReconstructionNode` record the result.

The next discarded term uses `F2_p` under
`dnu2_c(f)=W2(chart_2(c,f))/W3(c) dH_f`, averaged against `mu3`. A further
composite-chart estimate must retain both changed nested reference bridges,
source multiplicities and normalizer shells. Repeating fixed-depth bounds
alone supplies no spatial rates or budgets uniform in depth. The obstruction
below also rules out one proposed uniform action comparison. Spatial
localization of transported means, all-order analytic control, weak-to-strong
entrance and continuum construction remain separate.

### Arbitrary-depth budget and anchored-block obstruction

The density is strictly positive and continuous, and the real marks are
continuous.

In `WilsonBlockElimination.PairedLinks`, the actual increment
`centeredFluctuation F = F - (P F) ∘ block` has conditional mean zero and is
orthogonal to retained marks. In `WilsonDyadicObservableFlow`, namespace
`SU2WilsonAssembly.ScaleTwo`, `scaleAbsoluteCovariance` recursively carries
both the generated density and the transported original marks, with the
absolute value inside the retained-field average:

```
Ai(F,G) = integral |Cov_nu_i(Fi,Gi)| dmu_i+1,
sum_i Ai(F,G) <= (Var_mu0 F + Var_mu0 G)/2,
sum_i Ai(F,F) = Var_mu0 F - Var_muJ(FJ).
```

For original physical marks `beta Vp`, every positive beta, every volume and
all positive finite depths, the sum is at most
`2 exp(Periodic.partitionCost) / TreeGauge.jointSourceScale^2`.
`currentYangMillsDepthBudget_packet` records this nonspatial budget and the
exact final-variance term. It does not give a weighted sum over partner
plaquettes or spatial decay.

The repeated anchored block has a distinct obstruction.
`WilsonMaxwellBlock.PathBlock.sparseLift` extends a coarse axial field by
zero off the embedded transverse anchors and divides its amplitude by
`L=2^J`. Its exact block is the prescribed coarse axial field. The fine curl
energy is at most `12/L` times the coarse link-square mass. Exact Cartan SU(2)
holonomies and `1-cos(theta)<=theta^2/2` then give an actual fine Wilson lift
with action at most `6/L` times that mass.

`generatedFreeEnergy n j beta c` is `-log(WJ(c)/WJ(1))` for the exact generated
Wilson density at depth `J=j+1`. Full support of the complete Haar fiber and
a compact Laplace upper bound prove, for each volume, depth, profile and
positive epsilon, an eventual-coupling bound

```
generatedFreeEnergy / beta <= (6/2^(j+1))*coarseLinkMass + epsilon.
```

The threshold depends on those data; no uniform entropy or cutoff-trajectory
estimate is assumed. On the coarse side-six torus, `oddProfile t` places
opposite signs on two transverse lines. For `0<t<=pi` its Wilson action is
positive, its next ordered block is identity, and it lies in the actual
rooted-tree section. It approaches identity continuously as `t` tends to
zero. `not_uniform_oddProfile_coercivity` rules out a coefficient `kappa>0`
valid at every depth and every positive `beta>=B(j)`, even for an arbitrary
depth-dependent threshold sequence `B`.

`exists_physical_depth_small_generatedFreeEnergy` keeps coarse spacing one
and physical torus side six by taking `a=2^(-(j+1))`. The loss therefore
persists in fixed coarse physical units. Weighting a tangent norm by `2^(-J)`
alone loses its uniform comparison to coarse curvature.
`currentYangMillsAnchoredDepthObstruction_packet` and
`yangMillsWilsonDepthObstructionNode` record the exact conclusion.

This is an action-comparison obstruction, not a general Hessian theorem or a
refutation of spatial rows for the transported original `beta Vp` marks.
A neighbourhood shrinking with beta requires a separate comparison with the
eventual-coupling threshold. Those marks are not generally coarse Wilson plaquette energies. A prescribed
`beta(a)` might also stay below the depth-dependent thresholds. Two plausible
repairs remain: a spatially averaged gauge-compatible block with exact
compact-group transport, or a physical-mark covariance estimate that avoids
the failed comparison. The averaged block's Gaussian comparison is proved
below; its nonlinear transport estimates remain open. The
existing strong-coupling contraction and fixed two-step reconstruction remain
valid; no new weak-coupling OSLF predicate is discharged by this negative result.


### Gaussian block decision and common-endpoint averaging

[MaxwellAveragedBlock.lean](MaxwellAveragedBlock.lean) uses all sixteen sites
of each four-dimensional dyadic cell to average complete two-link paths:

```
Q A(x,mu) = (1/16) sum_epsilon [A(2x+epsilon,mu)+A(2x+epsilon+e_mu,mu)].
```

`energy_block_le` proves `E(Q A)<=E(A)` for counting-sum curl energy.
`energy_iterate_le` retains coefficient one at every finite depth.
`block_gradient` and `iterate_gradient` transport the actual gauge potentials.
`block_lift` and `iterate_iterateLift` give explicit right inverses.
`generatedEnergy n j B` is the infimum of fine energy over fields whose
iterated block equals `B+gradient phi`; `energy_le_generatedEnergy` proves
`E(B)<=generatedEnergy n j B` with coefficient one before n, j and B.

[MaxwellAveragedAnchors.lean](MaxwellAveragedAnchors.lean) carries arbitrary
real common-connector data. Its outgoing and reversed endpoint connectors
change the cell average by a coarse gradient. `iterate_eq_mod_gradient`,
`exists_lift` and `energy_le_generatedEnergy` prove the same nonvacuous
comparison at every depth. The same connector must serve all outgoing
directions at each site; direction-dependent connector choices are not
silently treated as one common gradient.

[MaxwellPivotBlock.lean](MaxwellPivotBlock.lean) retains the exact four-rest
stencil, including the two transverse links of each detour. `block_gradient`
proves anchor gauge transport. Its explicit right inverse satisfies

```
Q_p (R B) = B,
mass(R B) = (2/3)*mass B - (1/24)*sum_x (sum_nu B(x-e_nu,nu))^2,
E(R^[J] B) <= 256*(2/3)^J*mass B  (J>=1).
```

`not_uniform_coercivity` applies to any fixed B of positive Maxwell energy.
`not_uniform_oddProfile_coercivity` supplies a curved side-six witness. It is
not a universal theorem about every exact pivot chart or a nonlinear Wilson
free-energy theorem for the four-rest candidate.

The three ProofState packets are `currentYangMillsAveragedMaxwellStability_packet`,
`currentYangMillsAveragedAnchors_packet` and
`currentYangMillsFourRestPivotObstruction_packet`. The generated-energy
objects here are variational infima; the Gaussian integral identification
and compact SU(2) replacement are not formalized by those packets.

The [generated-form diagnostic](../../../../../tools/yang-mills/block_stability_diagnostic.py)
and [results](../../../../../tools/yang-mills/block_stability_results.json)
compare complete fine-alias sums with an independent gauge-reduced Bloch
matrix, and extend the spectral screen through depth six. Floating-point
errors, approximate factor-three alias sums and sampled momentum minima
are explicitly distinguished from uniform theorems. The full-cell and
transverse-only controls are different operators.

The actual normalized positive kernel and its complete joint-density
transport are now proved in the modules below. The old product-Haar chart
and its conditional constants are not estimates for this new kernel.

### Normalized full-cell SU(2) transport

[SU2WilsonAveragedKernel.lean](SU2WilsonAveragedKernel.lean) defines
`Z s q` and `rho s q v` for arbitrary quaternion centers, including zero.
`Z_pos`, `continuous_Z`, `continuous_rho`, `integral_rho`, `Z_frame` and
`rho_frame` prove the complete normalization and both endpoint Haar
covariances. For nonnegative s and `norm q<=1`, `rho_bounds` gives
`exp(-2*s)<=rho<=exp(2*s)`.

[SU2WilsonAveragedPaths.lean](SU2WilsonAveragedPaths.lean) uses ordered
coordinate connectors shared by every outgoing direction at a site.
`path_gauge`, `mean_gauge` and `norm_mean_le` prove the actual group action
and the sixteen-path quaternion mean. Its infinitesimal gauge action is
anchored at the coarse sites; the derivative and gauge kernel are
identified explicitly in SU2WilsonAveragedLinearization below.

[WilsonKernelTransport.lean](WilsonKernelTransport.lean) supplies reusable
positive normalized-kernel transport under the joint density `W(x)K(y,x)`.
It proves partitions, expectations, the full covariance tower and a concrete
step of the existing weighted-state route semantics.

[SU2WilsonAveragedBlock.lean](SU2WilsonAveragedBlock.lean) instantiates these
results with actual product Haar and the path mean. `map_snd_jointLaw` and
`map_fst_jointLaw` identify both marginals as equalities of measures;
`covariance_laws` retains the complete conditional covariance. The actual
Wilson instance fixes `s=alpha*beta`. `referenceInteraction` keeps the
reverse Haar density explicitly and `abs_referenceInteraction_le` bounds
it by `2*s*card(links)`. It is extensive, with no spatial conclusion;
reverse normalization is proved to be one at s=0 only.

[SU2WilsonAveragedChain.lean](SU2WilsonAveragedChain.lean) defines the actual
generated density, marks and weighted-state route at every finite depth.
`expectation_mark` and `partition_density` preserve exact transport;
`covariance_ledger` retains every signed contribution. The sum of
`absoluteContribution` is at most `(Var F+Var G)/2`, with absolute value
inside each generated-law average. The physical-plaquette specialization
retains the original nonspatial Wilson moment constant at every positive
beta, volume and depth, including all additional block noise.

The transport consumer packets are `currentYangMillsAveragedKernel_packet`,
`currentYangMillsAveragedKernelTransport_packet` and
`currentYangMillsAveragedKernelChain_packet`.

### Actual averaged-path derivative and conditional quadratic gap

[MaxwellAveragedGap.lean](MaxwellAveragedGap.lean) defines the actual anchored
linear block `Qa A=Q(A-gradient(gaugePotential A))`. For every alpha>0,
`gapRate alpha=min(1,alpha)/40960` is positive and
`uniform_conditional_gap` proves

```
gapRate alpha * dist(A,gaugeSubspace)^2
  <= curlEnergy A + alpha*mass(Qa A).
```

The rate precedes volume and field. `mass_rooted_le` supplies the constructive
bound `mass(rooted A)<=40960*curlEnergy A+32*mass(Qa A)`.

[SU2WilsonAveragedLinearization.lean](SU2WilsonAveragedLinearization.lean)
computes the derivative of the actual ordered SU(2) mean in all three colors.
`hasDerivAt_mean_expChart` identifies it with the imaginary quaternion of
`colorBlock A`; `uniform_color_gap` retains the same rate. The actual gauge
kernel consists of gradients whose anchor restriction has zero coarse
gradient (`block_gradient_zero_iff`), rather than the connector-free block's
cell-average condition. The coupling convention remains `s=alpha*beta`.
At alpha=64/3, the rate is 1/40960.

All declarations originating in these seven modules, ProofState and regression
pass an exhaustive 930-declaration audit using only the three standard axioms.
The new consumer packets are `currentYangMillsAveragedGaussianGap_packet`
and `currentYangMillsAveragedLinearization_packet`. This is a gap for the
specified Maxwell-plus-block quadratic form. The complete normalized
trivial-background Hessian is now identified in
[SU2WilsonAveragedHessian.lean](SU2WilsonAveragedHessian.lean), with its
nonnegative, volume-uniform correction. Nonlinear remainder control and
nontrivial backgrounds remain separate.
Depth-uniform nonlinear classical stability, reflection compatibility and
spatial estimates under the new laws remain obligations. Weak-to-strong
entrance and continuum reconstruction remain open.

The [nonlinear diagnostic](../../../../../tools/yang-mills/averaged_nonlinear_diagnostic.py)
and [results](../../../../../tools/yang-mills/averaged_nonlinear_results.json)
record forty-five Cartan and full SU(2) trial searches, explicit transverse
multiplicities, original source hashes, optimizer residuals and smoothing
errors. They compute a
classical functional and give no finite-beta integration or uniform theorem.

### Averaged nonlinear costs and classical trial histories

[SU2WilsonAveragedClassical.lean](SU2WilsonAveragedClassical.lean) proves the
one-step volume-uniform bounds `sum meanDefect<=1024*Sfine` and
`sum(1-norm(mean)^2)<=2048*Sfine`. One zero center forces fine action at
least `1/1024`. The relative actual kernel logarithm lies between
`s*(norm(M)-pairing(V,M))` and that quantity plus `b(s)=s-log Z(s,1)`.
The field-uniform correction satisfies `b(s)<=2+16*sqrt(s)` for nonnegative
s, and `b(s)<=2+8*log(s)` for s>=1.

[SU2WilsonAveragedLaplace.lean](SU2WilsonAveragedLaplace.lean) unrolls each
actual finite chain over its full product-Haar history. Its joint cost is
between `beta*H` and `beta*H+N*b(alpha*beta)`, retaining every soft mismatch
and normalizer; N is the total link count of all kernel factors. The exact
history integral equals the existing generated density divided by its
aligned-kernel baseline. `exists_threshold_generatedFreeEnergy_le` gives
an eventual upper bound `G(V)/beta<=H(V,h)+epsilon` for each supplied trial
history. The threshold may depend on volume, depth, field and history.
`not_uniform_barrier_of_cheap_history` is a negative-test criterion if an
arbitrarily cheap history family is supplied; no such family is constructed.

The consumer packets are `currentYangMillsAveragedZeroCenter_packet`,
`currentYangMillsAveragedHistoryCost_packet` and
`currentYangMillsAveragedHistoryWitness_packet`. These results do not prove
depth-uniform nonlinear stability or a volume-uniform coupling threshold.

[SU2WilsonAveragedNormalizer.lean](SU2WilsonAveragedNormalizer.lean) replaces
the extensive normalizer error by a curvature budget when every path center
has norm at least `1/2`. For every nonnegative s and `1/2<=r<=1`, the exact
radial remainder obeys `0<=r_s(r)<=16*(1-r)`, independently of s. The actual
one-step joint cost therefore satisfies `0<=C-beta*H<=16384*Sfine` for
alpha*beta>=0; `Sfine<=1/2048` suffices for all center-length conditions.
Every finite well-centered history satisfies the same bound against the
explicit sum of the intermediate bare Wilson actions. Those actions are an
error budget, not added terms in H. Their sum has not been controlled
uniformly in depth, and the comparison does not control relative entropy
between terminal fields. Unit-center limits have vanishing corrections even
when s diverges. The packets are
`currentYangMillsAveragedNormalizerCurvature_packet` and
`currentYangMillsAveragedNormalizerHistory_packet`.

[SU2WilsonAveragedNormalizerHessian.lean](SU2WilsonAveragedNormalizerHessian.lean)
controls the actual nonlinear normalizer Hessian uniformly in its parameter.
Differentiating the exact Haar Ward identity gives
`s^2*Var_s(scalar)<=104` for every `s>=0`. For `r>0`, the second radial
remainder derivative lies in `[0,104/r^2]`. A quaternion-center curve at
`norm(q)>=1/2` retains the acceleration contact and has correction bounded
by `416*norm(qprime)^2+16*norm(qsecond)`.

Every common-endpoint connector and all sixteen paths are counted. The
sum of squared path budgets is at most `2056` times fine counting mass.
Along actual link geodesics through any fine field with mean norms at least
`1/2`, the second derivative of `jointCost-beta*classicalAction` has absolute
value at most `65536*sum(norm(A_e)^2)`. For general C2 curves through every
finite actual history, the bound is `131072*historyJetMass`, with each
level's physical squared speeds and acceleration norms retained. Thresholds
`65536/epsilon` and `131072/epsilon` precede volume, backgrounds and finite
depth for the corresponding beta-normalized errors. The packet is
`currentYangMillsAveragedNormalizerHessian_packet`.

The center-length premise is local to the differentiation point. The
constants do not include a bound near zero centers, a Haar-chart Jacobian,
a comparison with a depth-independent rescaled coordinate norm, integrated
relative entropy or nonlinear conditional covariance decay. Generated
measures and priors are unchanged.

[WilsonCumulantVariance.lean](WilsonCumulantVariance.lean) controls the next
two radial responses under the actual normalized Haar law. For any
continuous mark with `abs(F)<=B` under the same positive compact weighted
probability law, its self-cumulants obey `abs(Cum3)<=2*B*Var(F)` and
`abs(Cum4)<=7*B^2*Var(F)`. The fourth cumulant retains all three covariance
pairings. Applied to the scalar SU(2) Haar tilt at every `s>=0`, these give
`s^2*abs(Cum3)<=208` and `s^2*abs(Cum4)<=728`.
Differentiation under that same law identifies the genuine third and fourth
radial remainder derivatives. At every `r>0`, their bounds are
`208*s/r^2` and `728*s^2/r^2`; for `r>=1/2` they are `832*s` and
`2912*s^2`. Exact thermal mismatch moments give stronger parameter-uniform
bounds. Put `E=exp(8)`, `C3=48*E+48*E^2+16*E^3` and
`C4=384*E+576*E^2+384*E^3+96*E^4`. For every `s>=0`,
`s^3*abs(Cum3)<=C3` and `s^4*abs(Cum4)<=C4`; consequently the true radial
third and fourth derivatives are at most `C3/r^3` and `C4/r^4` at every
`r>0`. On `r>=1/2` these become `8*C3` and `16*C4`, independently of `s`.
Affine cumulant transport and the factorial moment bound use the same
normalized Haar law. These estimates do not yet include full ordered path
contacts, zero-center continuation of those contacts, or response bounds
under a generated conditional Wilson law.

[SU2WilsonAveragedNormalizerExtraction.lean](SU2WilsonAveragedNormalizerExtraction.lean)
retains the leading local normalizer interaction explicitly. If `r` is
the actual path-mean norm and `R_s(r)` its existing radial correction,
the remainder `E_s(r)=R_s(r)-(3/4)*(1-r^2)` obeys
`abs(E_s(r))<=256*(1-r)/s+4*(1-r)^2` for `s>0` and `1/2<=r<=1`.
The retained interaction `leading(q)=(3/4)*(1-norm(q)^2)` is smooth to
every finite order on all quaternion centers, including zero. On the
actual sixteen-path mean it equals `(3/1024)` times the sum of Wilson
potentials of the 256 loops `path_b * inverse(path_c)`, in that order.
It is nonnegative, gauge invariant, and vanishes for every flat fine
connection, including noncentral holonomies. The original kernel and
joint-cost decompositions remain exact. This interaction depends on the
fine field; it is not identified with a running coarse Wilson coupling.

For `A_l` the action of the existing at-most-256-plaquette neighborhood,
the local remainder is bounded by
`(65536/s)*A_l+262144*A_l^2`, plus
`(kernelCorrection(s)+3/4)*1_bad` at arbitrary centers, including zero.
Selected sets and arbitrary nonnegative spatial weights keep these
constants. The extracted interaction is gauge invariant. Its genuine
Hessian at the trivial fine/coarse background is `(3/2)*pathVariance`, for
arbitrary noncommuting Lie directions. After retaining this term, the
actual joint Hessian error is at most `(65536/s)*E_Maxwell`. At `s=4*beta`,
the beta-normalized error is at most `(16384/beta^2)*E_Maxwell`, before
volume and the fine and coarse directions.

`rho_gaussian_split` also factors the actual normalized kernel into its
unit-center vacuum constant, a quadratic ambient quaternion constraint,
the retained loop interaction and `gaussianRemainder`. The latter is
smooth to every finite order, including zero centers, and obeys
`abs(gaussianRemainder)<=256*(1-r)/s+(4+s/2)*(1-r)^2` when `1/2<=r<=1`.
The extra quartic constraint term remains; the quadratic factor alone is
not asserted to be a probability kernel or a Gaussian field law.
These smoothness statements give no uniform analytic derivative norm.

`history_remainder` integrates the scalar bound under the actual
fixed-retained full-history posterior at each coarsest eliminated link,
leaving its first two norm-defect moments and bad-center probability explicit. Their required quantitative
bounds remain unpaid. The joint-cost Hessian estimate precedes posterior
score variance and includes no logarithmic-chart Jacobian. It gives no
generated free-energy reserve, depth-uniform interaction closure or
spatial discarded-covariance estimate.

[SU2WilsonAveragedRegulator.lean](SU2WilsonAveragedRegulator.lean)
proves full-field, volume-uniform bounds for the exact smooth
`gaussianRemainder`, using the existing gauge-invariant Wilson regulator.
Fix `c>0`, `beta>=1` and `0<=s<=8*beta` before volume, fine fields and
rotation directions. Write `G_s(q)=gaussianRemainder s q`, `A_l` for
the same local curvature action,
`w_l=exp(-c*beta*A_l)`, and
`B_l(A)=(1/16)*sum_i pathBudget(norm(A),l,i)^2`, including both endpoint
connectors. Then

- `beta*w_l*abs(G_s(mean_l)) <= C0(c)`;
- `beta*(w_l*D_A G_s(mean_l))^2 <= C1(c)*B_l(A)`;
- `w_l*abs(D_A^2 G_s(mean_l)) <= C2(c)*B_l(A)`.

Here `C0(c)=4608/c+134742016/c^2`,
`C1(c)=331776/c+75497472/c^2+39057358848/c^3`, and
`C2(c)=512+32768/c+134217728/c^2`. Thus the response weights
`1`, `beta^(-1/2)` and `beta^(-1)` give local entries of order
`1/beta`. The regulator is evaluated at the base field, not
differentiated. The unscaled Hessian is only asserted to be bounded.

The ordered mixed response uses
`exp(t*A_e)*(exp(u*B_e)*U_e)` at each link and is bounded by
`(3/2)*C2(c)*(B_l(A)+B_l(B))`. This retains noncommutative contacts
for coincident as well as distinct links. The source budgets sum to
at most `129*sum_e norm(A_e)^2`; consequently the summed diagonal
bound has constant `129*C2(c)`, and the summed mixed bound has
constant `(387/2)*C2(c)` against the sum of the two source masses.
All fields are covered, including exactly zero path means. The
remainder and regulator are gauge invariant; the remainder vanishes
for every flat fine field, with arbitrary periodic holonomy.

For the unchanged width `s=4*beta_start>=0`, these estimates apply with
`beta=beta_eff` whenever `beta_eff>=1` and
`beta_start/2<=beta_eff`. They establish a finite-order local norm
entry for the explicit kernel interaction, not an evolution law for
`beta_eff` or for the complete generated density. Bounds on regulators
under the current conditional law, higher responses, spatial
interaction extraction and a curvature-relative score-variance
reserve remain unpaid. Source-mass bounds alone do not establish the
last estimate.


[RegulatedPotentialStability.lean](../../ProbabilityTheory/RegulatedPotentialStability.lean)
shows why these finite-order log-response bounds do not by themselves pay
that conditional-law obligation. For `A(t)=1-cos(t)` and
`R_beta(t)=-beta*A(t)^2`, the same three response weights have uniform
bounds of order `1/beta`, with constants `2/c^2`, `6/c^3` (squared first
response) and `6/c`. Yet, for any fixed probability reference giving
positive mass to `A>=3/2`, arbitrarily small responses coexist with an
arbitrarily large regulator expectation under the exact normalized Gibbs
law proportional to `exp(-beta*A-R_beta)`. This tests the norm-only
implication, not the actual Wilson-generated family. Its contract must
also retain an appropriate lower stability estimate, with local interfaces
and normalization paid, or use a bound on density activities. The proved
stability of the full original history remains available; a local version
under each generated conditional law is still required.

[SU2WilsonAveragedSmallFieldHessian.lean](SU2WilsonAveragedSmallFieldHessian.lean)
proves local nonlinear stability for the actual averaged history in its
independent rooted Haar coordinates. Ordered path jets, all contact terms
and the ordinary noncommuting curves `exp(B+t*A)` give the classical
Hessian variation constant `C(alpha)=2^24*(1+alpha)` times coordinate
radius and counting mass, uniformly in volume and finite depth. Each
intermediate field enters its two adjacent soft terms; only the finest
Wilson action is bare. The normalized-kernel Hessian error is at most
`2^22` times coordinate mass. The full logarithmic Haar Hamiltonian retains
the Jacobian with additional error at most `64*exp(2)` times that mass.

For `alpha>0` and `j+1` eliminated levels, set
`gamma_j=4*fixedNoiseRate(alpha,j)/pi^2`,
`r_j=min(1/128,gamma_j/(4*C(alpha)))`, and
`B_j=4*(2^22+64*exp(2))/gamma_j`.
These constants are positive before volume and every flat retained field,
including noncentral flat holonomies. At `beta>=B_j`, throughout the
coordinate product ball of radius `r_j`, the genuine logarithmic
Hamiltonian Hessian is at least `beta*gamma_j/2` times counting mass.
`relativeDensity_eq_logHamiltonian_integral` identifies its exponential
integral on the original Haar chart with the unchanged generated relative
density. The packet is `currentYangMillsAveragedSmallFieldHessian_packet`.

The gap, radius and threshold retain depth dependence. This local theorem
does not control the chart complement, the full conditional covariance or
relative free energy between retained fields. In particular it does not
establish a volume-uniform finite-beta curvature-relative entropy bound.

[SU2WilsonAveragedFiniteEnergy.lean](SU2WilsonAveragedFiniteEnergy.lean)
proves a volume- and depth-uniform local sensitivity bound for the actual
normalized history, including zero path means and arbitrary retained
backgrounds. For `alpha,beta>=0`, its independent rooted cost has L1
coefficient `6*beta+18*alpha*beta`; changing one free coordinate costs at
most `D=(12+36*alpha)*beta`. The exact conditional density relative to Haar
is at least `exp(-D)`. Exact weighted projection bounds the event
`scalar(u_i)>=1/2` at any N selected coordinates by `q^N`, where
`q=1-exp(-D)/2<1` is chosen before
volume and depth. The cap contains the exponential chart of radius one.

At every fixed finite beta, the mass of the global product small-field
chart tends to zero with volume, allowing arbitrary retained backgrounds
and finite depth choices. In particular this covers the local Hessian
chart above. Thus global chart concentration cannot transfer that local
theorem to the full law. This chart-mass obstruction does not refute the
averaged kernel or give a local bad-region upper bound. Nonquiet interfaces
and signed curvature-relative entropy remain open. The packet is
`currentYangMillsAveragedFiniteEnergy_packet`.

The same module now pays actual forward-kernel noise without a chart
condition. With `D=norm(q)-pairing(v,q)`, for all `s>=0`, every center
including zero, and `0<=t<=1/2`, its exact normalized Haar law satisfies
`E exp(t*s*D) <= exp(16*t)` and
`E (s*D)^k <= k!*exp(8)*2^k`. Under every positive current fine prior,
selected-link mismatch patterns have probability at most
`exp((8-s*delta/2)*selected.card)`. Every field-dependent normalizer and
generated interaction remains. These are forward estimates, with the
retained field integrated under its generated law.

For the original full Wilson starting family, at most 256 local physical
plaquettes pay the actual path-mean defect with coefficient 256. Write
`c=TreeGauge.jointSourceScale/256`, `P=Periodic.partitionCost` and
`C_k=k!*exp(256*P)/c^k`. The module proves
`E (beta*meanDefect)^k <= C_k`, at all positive beta, before volume and link.
For the actual joint kernel with `s=4*beta`, it then proves
`E (beta*norm(quaternion(V_l)-quaternion(blockField(U)_l))^2)^4`
`<= 3072*exp(8)+2048*C_4`. This genuine group-valued relative fluctuation
is gauge invariant. Its two-link reference is used only to measure the
fluctuation; the implementing map remains the full sixteen-path kernel.
A local incoherent center has probability at most
`exp(256*P-c*beta*delta)` when its mean norm is at most `1-delta`.
Propagation of the coherence source through generated priors, reverse
fixed-retained fluctuations, nonquiet interfaces and the signed reserve
are separate obligations. No all-depth nonlinear contract follows.

Simultaneous starting-law sources pay the overlap of these witnesses:
one fine plaquette occurs in at most 1024 mean neighborhoods, and the
union for selected links `S` has size at most `256*S.card`.
With `c_p=patternCoherenceScale=2^(-31)` and the same `P`,
`wilson_meanDefect_set_source_le` proves
`E_Wilson exp(c_p*beta*sum_S meanDefect) <= exp(256*P*S.card)`.
Thus selected incoherent centers of deficit at least `delta` have
probability at most `exp((256*P-c_p*beta*delta)*S.card)`.
The exact weighted forward-noise estimate combines this source with
the actual `s=4*beta` kernel. For `a=c_p/4=2^(-33)`,
`wilson_joint_relative_chord_set_source_le` proves
`E_joint exp(a*beta*sum_S chord(V,blockField(U))^2)`
`<= exp((4*c_p+256*P)*S.card)`, and
`wilson_joint_bad_relative_pattern_le` gives the corresponding cost
`exp((4*c_p+256*P-a*beta*delta)*S.card)` for squared chords at least `delta`.
These statements include arbitrary selected sets and all positive beta;
they use no independence or quiet-exterior hypothesis. Their probabilities
are unrestricted starting-law probabilities, with every field-dependent
kernel normalizer retained. They neither condition on a fixed retained
field or exterior nor propagate the coherence source to a generated prior.

[WilsonAveragedSmallLarge.lean](WilsonAveragedSmallLarge.lean) gives the
local backward implication for the actual sixteen-path block. In quaternion
chord units, a coarse plaquette above `4096*theta` forces a fine plaquette
above `theta` in `backwardPlaquettes`, or a kernel polar-direction mismatch
above `theta` on one of its four links. The backward set has at most 1028
fine plaquettes, including periodic seams. A mean length at most `1/2`
forces a fine chord above `1/512` in its own coherence neighborhood.
All these bounds hold for arbitrary fine and coarse fields, without
coupling or small-field assumptions. The polar direction measures kernel
noise; it does not replace the stochastic implementing block.

`joint_bad_kernel_thermal_pattern_le` also proves probability at most
`exp(-p^2*selected.card/4)` for specified links with mean length at least
`1/2` and kernel chord at least `theta`, provided `p^2>=32` and
`s*theta^2>=4*p^2`. This holds under every positive continuous current
prior and its exact normalized joint law. `calibrated_radius_source`
pays the scale premise at `s=4*beta_start`, `theta=p/sqrt(beta)` and
`0<beta<=beta_start`. It is an integrated forward estimate. It supplies
neither reverse moments at bad fixed fields nor connected activities.
At a common threshold on adjacent levels, several small fine fluxes can
produce a coarse bad field; a separate actual one-step coherent tail is
still required. Uniform reverse estimates are sought on regular retained
fields, with the full integral recovered using controlled bad-region
activities and their interfaces.

[WilsonCoherentConcentration.lean](WilsonCoherentConcentration.lean)
controls coherent curvature of the actual sixteen-path mean. Put
`c_p(U)=norm(holonomy(polarMean(U),p)-1)` in quaternion coordinates and
`F_S(U)=sum_(p in S) c_p(U)^2`. The polar mean is an observable of the
implementing kernel; it does not replace stochastic integration. At zero
means its prescribed fallback is only a diagnostic. The source is Borel
measurable and bounded, with C2 response along the stated regular curves.

If the four mean lengths for every selected plaquette at `U` are at least
`1/2`, then, for arbitrary comparison field `V`,

```
sum_(p in S) (c_p(U)-c_p(V))^2 <= 49536*sum_e chord(U_e,V_e)^2
(F_S(U)-F_S(V))^2
  <= 99072*(F_S(U)+F_S(V))*sum_e chord(U_e,V_e)^2.
```

Only the selected backward supports need be regular. Their fine chords
at most `theta<=1/512` suffice. The comparison field may have zero means.
In logarithmic curves `exp(B_e+t*A_e)*U_e` with `norm(B_e)<=1`, the genuine
responses satisfy

```
abs(F_S'(0))^2 <= 1783296*F_S(0)*sum_e norm(A_e)^2
abs(F_S''(0))  <= 1393200*sum_e norm(A_e)^2.
```

These constants include ordered connectors, plaquette incidence and all
acceleration contacts, and precede volume, pattern, fields and frames.
They use fine-link counting mass, not the physical Maxwell metric.
For the unrestricted initial Wilson law, put
`CE=energyWitnessCost=1075855392`, `sigma=TreeGauge.jointSourceScale=1/8192`,
`P=Periodic.partitionCost`, `rho=sigma/(2*CE)` and `h=1028*P`.
For every `beta>0` and selected pattern `S`,
`wilson_coherentSource_exp_moment_le` and
`wilson_coherentSource_mean_le` prove

```
E exp(rho*beta*F_S) <= exp(h*S.card)
E F_S <= (h/rho)*S.card/beta.
```

The latter constant is about `9.26e19`; it replaces the earlier exponential
in `P`. The exact constants precede volume and pattern. The local inequality
`c_p^2<=32832*sum_backward(p) psi_q`, witness incidence at most `65537`,
witness-union size at most `1028*S.card`, and the existing selected-energy
source theorem pay the bound. No exterior restriction or convexity premise
is used. For `p>=0` and `2*h<=rho*p^2`,
`wilson_coherent_pattern_thermal_le` gives

```
P(forall q in S, p/sqrt(beta)<=c_q) <= exp(-rho*p^2*S.card/2).
```

[WilsonAveragedSmallLarge.lean](WilsonAveragedSmallLarge.lean) also proves
`coarse_energy_source_le`: under any actual positive continuous fine
prior with selected-energy source rate `0<=sigma<=1` and entropy `H>=0`,
the actual normalized kernel with `s>=4*beta>0` yields selected coarse
energy sources with rate `sigma/CE` and entropy `1028*H+32`. The initial
Wilson law pays the premise in `wilson_coarse_energy_source_le`.
`generated_coherentSource_exp_moment_le` and
`generated_coherent_pattern_thermal_le` then give the next polar-mean
source and thermal tail under the actual once-generated prior, with rate
`rho/CE` and entropy `1028*(1028*P+32)`. Every prior and kernel normalizer
is retained, including zero means.

For `sigma>0` and `H>=0`, the entropy-to-rate ratio of this absolute-value
estimate grows by at least `1028*CE=1105979342976` per step. This loss does not
show physical instability of the block. It does not certify a linear-depth
horizon. Depth-uniform source or birth-activity preservation, normalized
local chart restrictions, interfaces and recombination remain unpaid.

The proposed iteration re-derives source bounds from the current effective
form with the same constants at each level. It does not repeatedly apply
this lossy transport. A localized kinetic-energy domination, local modified
partition ratios, quantitative remainder bounds and frozen activities must
be proved for that form and preserved by the actual step. Conditional
concentration uses the massive one-step law, retaining its coherent mean,
kernel normalizers, Haar terms and bad-region interfaces. Its Gaussian gap
alone is not an actual nonlinear conditional Hessian estimate.

For a probability reference on a compact Borel space, positive continuous
weight `W` and nonnegative continuous mark `F`,
`tiltWeight W F t=W*exp(t*F)` retains the exact tilted partition.
For `beta>0`, `tau,v>=0` and natural `N`, if
`Var_(W exp(sF))(F)<=(v/beta)*E_(W exp(sF)) F` for every
`0<=s<=tau*beta`, and `E_W F<=C0*N/beta`, then, provided
`p^2>=2*exp(v*tau)*C0`, `thermal_source_tail_le` gives

```
P_W(F>=p^2*N/beta) <= exp(-tau*p^2*N/2).
```

`coherent_pattern_tail_le` applies this bound to the event that every
selected coarse chord is at least `p/sqrt(beta)`, when `F=F_S` and `p>=0`.
The generated-law mean and tilted-variance estimates are explicit
hypotheses. A sufficient forward-prior concentration route compares
curvature and responses in a fixed matched kinetic metric. The massive
current-noise gap holds under a different conditional law. The finite-tilt
theorem also accepts a direct variance proof for each indicated tilted
measure; a fixed-metric or log-Sobolev proof is not required by that theorem.
Convex local domains, their normalization, interfaces and frozen-activity
recombination remain open.

[CurvatureDuality.lean](../../Analysis/CurvatureDuality.lean) proves the
curvature-dual estimate without a counting-metric gap. For real Hilbert
spaces, `a,q>0`, `H>=a*q*M.adjoint*M` in quadratic-form order, and
`H x=M.adjoint g`, it gives
`inner(M.adjoint g,x)<=norm(g)^2/(a*q)`. In finite dimension,
self-adjointness of `H` discharges the range/solution obligation, even
when gauge null modes remain. The separate curvature-space comparison
`Q>=q` is also supported.

For a genuine tilted Hessian `H-t*R`, the same module proves the bound
`2*norm(g)^2/(beta*(1-epsilon)*q)` for `(H-t*R)x=M.adjoint g`,
provided `beta>0`, `epsilon<1`, `q>0`,
`H>=beta*(1-epsilon)*q*M.adjoint*M`,
`R<=C*M.adjoint*M`, `C,tau>=0`, `2*tau*C<=(1-epsilon)*q` and
`0<=t<=tau*beta`. This is a pointwise operator estimate. A valid
Brascamp--Lieb inequality under each actual tilted law, a curvature-gradient
factorization with its error controlled in the dual metric, and centering
are still needed to obtain `Var_t(F)<=v*E_t(F)/beta`. The exact coefficient
is `v=2*Cg/((1-epsilon)*q)` when `norm(g)^2<=Cg*F`.

[WilsonCurvatureFactorization.lean](WilsonCurvatureFactorization.lean)
tests the bare-curvature coordinate assumption against the actual block.
For every volume, `fields_same_curvature` and `fields_sources_differ`
give two fine fields with exactly the same group-valued holonomy at every
fine plaquette but different values of the selected coherent source.
`fields_regular` bounds both link and fine plaquette chords by `1/512`
and every path-mean norm below by `1/2`. `fields_not_gauge_related`
shows that this is not a change of gauge representative.
`not_regular_factors_through_fineCurvature` rules out representing the
source as a function of the complete bare plaquette array on this set.
The example retains all sixteen ordered paths and polar denominators.
It does not refute an energy domination, a specified gauge-fixed local
dictionary, or conditional concentration. Parallel transports and any
curvature-gradient errors must be accounted for explicitly.

[WilsonConditionalKinetic.lean](WilsonConditionalKinetic.lean) proves an
actual one-step conditional Hessian estimate at curved retained fields.
`rootedDistance_le_interior` uses only fine plaquettes whose two plane
coordinates are not both odd. They are flat at every reference lift.
For every fine field and retained field, the rooted distance is at most
`65536*interiorAction+32*softPenalty`. Its true positive Hessian has rate
`gamma(alpha)=4/(pi^2*(65536+32/alpha))` before volume and every retained
field. The remaining Wilson contact costs at most `216*theta` times
independent coordinate mass when retained plaquette chords are at most
`theta`.

`logHamiltonian_second_lower` includes the actual normalized soft kernel
and the logarithmic Haar Jacobian:

```
D2 H(B)[A,A] >=
  [beta*(gamma(alpha)-216*theta-2^24*(1+alpha)*r)
   -(2^22+64*exp(2))]*sum_i norm(A_i)^2.
```

It assumes `alpha>0`, `beta>=0`, `0<=r<=1/66`, `norm(B_i)<=r` and the
stated retained-curvature bound. For `gamma=gamma(4)`, choose once
`r*=min(1/66,gamma/(36*2^24))` and
`B*(p)=max((864*p/gamma)^2,4*(2^22+64*exp(2))/gamma)`.
`calibrated_logHamiltonian_gap` gives `D2 H>=beta*gamma/4` on that chart
for `4<=alpha<=8`, `p>=0`, `beta>0`, `beta>=B*(p)` and retained chords
at most `p/sqrt(beta)`. `runningWidth_logHamiltonian_gap` specializes to
`s=4*betaStart`, `betaStart/2<=beta<=betaStart`. The constants precede
volume, backgrounds and directions. The input action is the primitive
Wilson action at the current parameter. This does not prove preservation
for generated interactions, full-law variance, source re-derivation or
normalized reconstruction of bad regions.

[WilsonConditionalCoercivity.lean](WilsonConditionalCoercivity.lean) proves
a finite-cell estimate for the positive Wilson reserve and the full path
average. Remove the fifteen increasing-coordinate tree edges from the
sixty-four edges of a four-dimensional cell. For every real inner product
space, four arbitrary linear isometries `U` and forty-nine free edge values,

```
mass/10 <= sum(norm(cellCurl U v)^2) + 64*sum(norm(cellAverage U v)^2).
```

The transports may be noncommuting. With `lambda=1/557568` and any
`alpha>=4`, `conditional_rate_cell_bound` gives

```
uniformConditionalRate(4)*mass <= lambda*curl_squared + alpha*average_squared.
```

`conditional_rate_tilted_cell_bound` preserves the same rate after the
Wilson reserve is multiplied by `1-t`, for every `t<=1/64` and `alpha>=4`.
Nonnegative reserve reductions use `0<=t<=1/64`. This is an operator estimate;
source normalization and its minimum shift remain separate.
`rootedChart_derivative_mass` identifies the exact sum of squared physical
link derivatives at the actual rooted reference with the independent
coordinate mass, for every retained field. Its normalization loses no
constant factor.

For every retained field whose plaquette chords are at most `theta>=0`,
`actual_wilson_hessian_lower` retains the full covariant curl term in the
actual rooted-reference Wilson Hessian:

```
sum(norm(covariantCurl V A)^2) - 312*theta*coordinateMass(A)
  <= second_derivative(totalAction(rootedChart(V,t*A)), t=0).
```

The constant precedes volume and retained fields. The proof differentiates
the ordered plaquette product, bounds its difference from the covariant
curl, and sums every curvature contact using exact link incidence. It does
not discard the positive curl square or assume a nonflat Wilson Hessian
is positive.

The constants precede all vector spaces and transports. The
[compact data](WilsonConditionalCellData.lean) uses flat hexadecimal strings
with individually kernel-verified numerical caches. The
[cell certificate](WilsonConditionalCellCertificate.lean) checks the exact
96-curl/4-average coefficient Gram and an integer diagonally dominant
residual. Numerical solver status is not an assumption.
`tools/yang-mills/conditional_reserve_certificate.py` independently
reconstructs the coefficient and integer certificates.
The actual global identification is in
[WilsonConditionalReserve.lean](WilsonConditionalReserve.lean). It packs
the physical free links into the cell fields with exact counting norms,
identifies both the fine covariant curl and the ordered sixteen-path
mean derivative, and retains the complete finite-parameter normalized
kernel. The path-variance correction in its rooted-reference Hessian
is nonnegative for every retained field and every nonnegative kernel
parameter.

Write `gamma=uniformConditionalRate(4)=1/(589896*pi^2)`,
`lambda=1/557568`, and let `Hres` be precisely `reserveHamiltonian`:
`beta*lambda*totalAction + sum(relativeKernelCost(alpha*beta,mean,V))`.
For `beta>=0`, `alpha>=4` and every retained field with plaquette chords
at most `theta>=0`, the theorem proves

```
D2(Hres o rootedChart)(0)[A,A]
  >= beta*(gamma - 312*lambda*theta)*coordinateMass(A).
```

`reserveLogHamiltonian` adds the exact independent-root Haar chart cost.
Its lower bound subtracts `64*exp(2)*coordinateMass(A)`. In particular,
`reserveLogHamiltonian_hessian_gap` gives rate `beta*gamma/2` at zero
whenever

```
theta <= gamma/(1248*lambda),
beta >= 256*exp(2)/gamma.
```

All constants precede volume, retained fields and directions. These
statements concern the explicitly stated reserve action at its rooted
reference. The fixed-chart extension and positive-reference source bounds
are given below. Comparison with the complete generated kinetic and
winding tensor, the fixed spatial weight and the current-law source and
regional normalizers remain separate obligations. These results do not
prove preservation of the generated-law contract.

[WilsonConditionalReferenceCoercivity.lean](WilsonConditionalReferenceCoercivity.lean) retains the nonnegative Gram
of the actual nonlocal reference rows and bounds their curvature contacts
by `54 * pairResponseBudget 3 * (theta + 12*r) * coordinateMass A`.
For the constructed positive-reference energy, the actual normalized
kernel and exact Haar chart cost, it chooses positive `positiveRadius`,
`positiveAngle` and `positiveBetaFloor` before volume, reference index,
retained fields, chart points and directions. The chart Hessian is at
least `beta * uniformConditionalRate 4 / 4` times coordinate mass for
`beta >= positiveBetaFloor`, `4 <= alpha <= 9`, retained chords at most
`theta <= positiveAngle` and every chart coordinate at most `positiveRadius`.
Every selected reference insertion with `0 <= t <= 1/64` retains rate
`beta * uniformConditionalRate 4 / 8` when
`beta >= 2 * positiveBetaFloor` and `4 <= alpha <= 8`. The exact source
identity reduces the reference coefficient to `beta*(1-t)`, preserves
`alpha*beta` and keeps the complementary reference energy. It includes
the same frozen source rate. The full generated kinetic/winding
comparison, fixed spatial weight, local sourced normalizers, shifted
minima and normalized bad-region reconstruction remain separate.

[WilsonConditionalCenter.lean](WilsonConditionalCenter.lean) locates the
minimum of the primitive Wilson conditional Hamiltonian uniformly in
volume. The normalized-kernel correction and Haar correction are
stationary at the reference lift; the remaining force has bound
`18*beta*theta*sum_i norm(A_i)` for retained chords at most `theta`.
The complete chart Hessian has range four in the ancestor-cell metric
and upper counting-mass rate `beta*M`, `M=2^30+64*exp(2)`.

Put `g=gamma(4)/4`, `N=49*exp(4)*exponentialVolumeBound 4 1`,
`K=2*M*N`, `eta=min(1/16,g/(16*K))` and
`C=(36/g)*sqrt(49*exponentialVolumeBound 4 (2*eta))`.
These positive finite constants precede all volumes and retained fields.
For `4<=alpha<=8`, `p>=0`, `beta>=max(1,B*(p))` and retained chords
at most `p/sqrt(beta)`, `chart_minimum_bound` proves
`norm(B_i)<=C*p/sqrt(beta)` for every minimum on the fixed closed chart.
At the sufficient threshold
`beta>=max(1,B*(p),(2*C*p/r*)^2)`, `exists_interior_center` supplies an
interior stationary minimum with every coordinate norm at most `r*/2`.
The constants are conservative; the threshold is not a numerical prediction.
The reusable [localized convexity calculus](../../ProbabilityTheory/LocalConvexity.lean)
uses an admissible inward direction even at a constrained minimum and
retains both Hessian row and column budgets. No interior-minimum premise
or volume-dependent displacement is inserted. The result concerns the
actual primitive Wilson chart potential including its Haar Jacobian.
Its extension to generated actions and the full-law source and bad-region
normalizers remain separate obligations.

[WilsonConditionalFluctuations.lean](WilsonConditionalFluctuations.lean)
uses this actual center to bound positive quadratic fluctuation sources.
Write `W=49*exponentialVolumeBound 4 (2*eta)`. On the fixed regular chart,
at the same threshold and for every selected root set `T`,
`0<=epsilon<=g/8` gives

```
log integral exp(-H + epsilon*beta*sum_(i in T) norm(A_i-b_i)^2)
  - log integral exp(-H) <= (36*W/g)*epsilon*card(T).
```

Both integrals use the actual normalized-kernel/Haar Hamiltonian `H` and
the same chart. The rate and entropy constant precede `p`, coupling,
volume and retained fields. The reusable
[compact Gibbs localization](../../ProbabilityTheory/CompactGibbsLocalization.lean)
proves an exact inward-compression inequality; its Jacobian charges the
trace of localized coordinate weights and retains the boundary as an
inequality. Weighted coercivity then gives normalized local second
moments and the selected-set source bound. This concerns fluctuations
about the conditional minimum. The physical Wilson sources and their
moving minima are treated below. Generated actions and the sourced chart
complement remain separate obligations.

[WilsonConditionalThird.lean](WilsonConditionalThird.lean) proves true
local third derivatives of this primitive conditional Hamiltonian,
including its normalized kernel and Haar Jacobian. Fine links have jet
envelopes `3^k`, the actual ordered path mean has `6^k`, and a plaquette
product has `12^k`. A fixed finite quaternion-annulus jet budget gives a
factor constant `M3=factorThirdBudget`, before coupling, volume and retained
fields. The dimension-independent Hilbert norm estimate in
[HilbertNormJets.lean](../../Analysis/HilbertNormJets.lean) gives the
numerical annulus budget `N=3072`. Each factor meets at most 33 roots and each root meets at most
67 factors. The resulting third response uses local squared fluctuations,
including coincident indices, instead of a maximum over the entire field.

At the same `centerThreshold p`, one actual stationary minimum `b` works
for every test direction `v`. The normalized conditional law satisfies

```
E sum_(i in T) norm(X_i-b_i)^2 <= (36*W/g)*card(T)/beta
abs E D H(X)[v] <= (6*W/r*)*sum_i norm(v_i)
E abs(D H(X)[v]-D^2 H(b)[X-b,v])
  <= (36*W/g)*(33*67*M3+2048*exp(3))*sum_i norm(v_i).
```

The last two bounds therefore control `abs E D^2 H(b)[X-b,v]` by their
sum. Inward compression pays the actual boundary score; it is not assumed
to vanish. The nonlinear remainder uses the proved local second moments,
so its factor `beta` cancels their `1/beta`. These are genuine root
Frechet derivatives, with all local contact terms.

[WilsonConditionalResponse.lean](WilsonConditionalResponse.lean) uses
growing exponential weights to solve the actual conditional Hessian.
A beta-scaled unit-root force has an inverse column with counting-sum
norm at most `Cinv=2*sqrt(W)/g`. Writing
`Cmean=(Cboundary+Crem)*Cinv` and `Cfluc=36*W/g`, one actual center satisfies

```
norm(E (X-b))_sup <= Cmean/beta
beta*abs(E F_P-F_P(b)) <= (12*Cmean+4752*Cfluc)*card(P).
```

Here `F_P` is the sum of the actual fine Wilson plaquette energies.
The same center works for every selected root set and every plaquette
set `P`. The measure and all integrability hypotheses remain explicit.

[WilsonConditionalSources.lean](WilsonConditionalSources.lean) studies
`H_t=H-t*beta*F_T` for arbitrary selected physical plaquettes `T`. Put
`A=9648+8*eta*rowBudget` and `tau=min(1/2,g/(4*A))>0`.
For `0<=t<=tau`, its weighted Hessian retains `beta*g/4` coercivity.
At `Bsource(p)=max(centerThreshold p,centerThreshold (4*p))`, every such
source has an interior minimizing field in the same fixed chart, with
root displacement at most `4*centerConstant*p/sqrt(beta)`. These centers
are Lipschitz in `t`; differentiability of the minimizing field is not
assumed. Selected second moments cost `2*Cfluc`, the absolute score
remainder costs `4*Crem`, the boundary score is unchanged, and inverse
columns cost `2*Cinv`.

[WilsonConditionalSourceEntropy.lean](WilsonConditionalSourceEntropy.lean)
therefore defines
`CmeanSource=(Cboundary+4*Crem)*(2*Cinv)` and
`Cphysical=12*CmeanSource+9504*Cfluc`. Under the actual sourced chart law,
for every test plaquette set `P`,

```
beta*abs(E_t F_P-F_P(b_t)) <= Cphysical*card(P)
abs(log(Z_sigma)-log(Z_0)-(m_0-m_sigma))
  <= Cphysical*sigma*card(T),  0<=sigma<=tau.
```

Each `Z_t` integrates `exp(-H_t)` on the same fixed product chart and
`m_t` is its actual Hamiltonian minimum on that chart. The exact minimum
shift is retained. [ParametricMinimum.lean](../../Analysis/ParametricMinimum.lean)
proves the minimum derivative from continuity of the observable along
minimizers. The existing fixed `WilsonKineticResponse.sourceRate` lies
inside this proved interval; `calibrated_chart_source_entropy` gives a
positive finite entropy constant before `p`, coupling, volume, retained
field and selected plaquettes.

[WilsonConditionalSourceVariance.lean](WilsonConditionalSourceVariance.lean)
proves the global nonlinear estimate

```
(D F_P(B)[A])^2 <= 48*F_P(B)*mass(A).
```

It holds for every retained field and chart point, with no support-size
or volume factor. The four-link holonomy and six-plaquette link incidence
supply the constant. For `beta >= 4*thermalThreshold 4 p`, the actual
normalized law with Hamiltonian `H_t` on the unchanged chart satisfies

```
Var_t(F_P) <= (96/(beta*g))*E_t(F_P),  0<=t<=tau.
```

Here `g=centerGap`; `alpha` remains in `[4,8]`, and the retained plaquette
chords are at most `p/sqrt(beta)`. The tested set `P` may differ from the
source set `T`. The stronger temperature threshold certifies the enclosing
coordinate box needed by the existing product-ball variance theorem.
The field-dependent kernel normalizer, Haar Jacobian and probability
normalization are retained. This proves a source self-variance estimate
for the primitive regular conditional law; it does not assume counting
coercivity for the forward Wilson law or establish a generated-law or
unconditioned variance estimate.

[CurvatureBrascampLieb.lean](../../ProbabilityTheory/CurvatureBrascampLieb.lean)
proves compact directional variance bounds with a semidefinite Hessian.
A positive counting-mass regularization is removed before the final
estimate. A matched curvature lower bound gives `Var(F)<=(C_g/k)*E(F)`;
no counting-gap denominator remains. Local Euclidean block versions keep
the radius-`r` probability chart and require the directional bounds out to
radius `2*r`.

[WilsonCurvatureSource.lean](WilsonCurvatureSource.lean) applies this to
the exact nonlinear Wilson and positive-reference curvature vectors.
Both sources equal one half of their squared norm, and their Hessians
retain the curvature-acceleration contact. For the actual nonlinear
positive reference there are twelve real components per selected
plaquette. If every tilt `H-t*F`, `0<=t<=sigma*beta`, has matched curvature
coefficient `beta*q`, the fresh normalized chart moment is

```
E exp(sigma*beta*F_T)
  <= exp(sigma*exp(2*sigma/q)
       *(6*card(T)/q + beta*norm(E curvature_T)^2/2)).
```

The Wilson plaquette version has `2*card(T)/q`. A current mean bound
`beta*norm(E curvature_T)^2<=C0*card(T)` gives the fixed entropy
`sigma*exp(2*sigma/q)*(6/q+C0/2)`. All source and compact probability
normalizers are exact. This re-derives the estimate from the supplied
current potential; it does not iterate a transported source bound.
[WilsonCurvatureTransport.lean](WilsonCurvatureTransport.lean) proves the
ordered-connector derivative comparison for these actual reference rows:

```
norm(D curvature_T[A])^2
  <= (lambda+4*K^2)*sum_p norm(D holonomy_p[A])^2
     +432*pairResponseBudget(3)*theta^2*mass(A).
```

Here `K=kernelBudget`; fine plaquette chords are at most `theta` and root
coordinates at most one. The connector contacts carry the actual
curvature, vanish at flat fields and retain the noncommutative product
order. Constants precede volume, reference depth, retained field and
selected anchors. Retained curvature `theta` and root radius `r` imply
fine curvature `theta+12*r`. The physical derivative sum is at most
`24*mass(A)`, giving the global source budget
`Csrc=24*(lambda+4*K^2)+1728*pairResponseBudget(3)`.
For positive kinetic coefficients `a,b` and curvature threshold `Theta`,
`min(a/(lambda+4*K^2), b/(1+432*pairResponseBudget(3)*Theta^2))`
is an explicit kinetic-relative constant.

[WilsonConditionalCurvatureSource.lean](WilsonConditionalCurvatureSource.lean)
reduces the reference source-tilt premise to an unsourced conditional gap.
The same calibrated `sigma_E` satisfies
`sigma_E*referenceHessianBudget<=gamma/64`, with
`gamma=uniformConditionalRate(4)`. Choose `q=gamma/(8*Csrc)>0`
before `beta,r,R,n,j,V,T,H`. If `beta>0`, `0<r`, `2*r<=1`, `2*r<R`,
`H` is locally C2 on radius `R`, and its Hessian is at least
`beta*gamma*mass(A)/4` on radius `2*r`, every required source tilt has
matched coefficient `beta*q`. The displayed fresh moment follows at
`sigma=sigma_E` under the same normalized compact law, with its actual
nonzero mean cost and exact sourced/unsourced partition ratio.
The current generated unsourced gap, retained mean/minimum comparison
and full Haar sector reconstruction remain application obligations.
Neither theorem identifies `H` with a preserved generated action.

[WilsonKernelOutputResponse.lean](WilsonKernelOutputResponse.lean) controls
actual output rotations of the normalized SU(2) kernel, including zero
centres. Its Fisher information is at most `s*norm(q)` for `s>=0`;
the even score moment of order `2*k` is at most
`(2*k-1)!!*(s*norm(q))^k`. For `s>=1` and `norm(q)<=1`, ordered output
density derivatives of orders one through four have Haar L1 bounds
`sqrt(s)`, `2*s`, `7*s*sqrt(s)` and `17*s^2`. Every ordered unitary contact
is retained. For continuous unit-ball centres and continuous signed
amplitudes on a compact second-countable Borel input space, fourth
differentiation commutes with integration against any finite input
measure. An input bad-region restriction keeps its actual mass.

The existing normalized kernels and every finite actual averaged-block
chain carry signed-density L1 with constant one. The actual ordered-path
mean gives exactly the one-link marginal of the full product kernel.
At the last step, `s=4*beta_start`, `beta_start>=1` and
`beta>=beta_start/2` give fourth-response L1 at most
`1088*beta^2` times the original signed L1 mass, before volume and prefix
depth. This is an output-marginal estimate; it does not supply the
regular-boundary C4 supremum, spatial activity norm, current source
partition bound or signed curvature reserve.

[WilsonGeneratedFisher.lean](WilsonGeneratedFisher.lean) gives fresh Fisher
control for the full generated density. For any finite output-link set,
fixed unit imaginary frames and real coefficients `c`, simultaneous output
rotations have score `S`. The exact generated log-score is `E[S | V]` and
`E S^2 = E (E[S | V])^2 + E Var(S | V) <= s*sum c^2` for `s>=0`.
The joint and generated expectations retain their common actual partition;
the posterior variance is nonnegative. The input may be any positive
continuous density on a compact second-countable Borel probability space,
with continuous unit-ball centres, including zero centres.

For the actual ordered-path kernel and Wilson starting family,
`wilson_chain_fisher_thermal` gives Fisher information at most
`8*beta*sum c^2` at every nonempty finite depth when `beta_start>=0`,
`s=4*beta_start` and `beta>=beta_start/2`. No factor compounds with depth.
This averaged output-score estimate does not prove a retained-background
supremum, local curvature-source partition ratio, spatial decay or positive
signed reserve.

[WilsonGeneratedCurvature.lean](WilsonGeneratedCurvature.lean) proves the
pointwise signed identity `D²(-log F) = E(contact | V) - Var(score | V)`
for the actual last-kernel mixture. For `s>=0`, `chain_curvature_le` bounds
this curvature above by `s*sum c²`, before volume, nonempty preceding depth,
input density and output background. Exterior-root restriction has the same
bound. Actual Wilson starts with `s=4*beta_start`, `beta_start>=0` and
`beta>=beta_start/2` give `8*beta*sum c²`. These are group-rotation
derivatives of the prior Haar density. The next kernel, coordinate Haar
contacts and complementary-current integration remain part of the conditional
reserve problem. This upper counting-mass bound supplies neither a lower
reserve nor a kinetic-relative or spatial row estimate.

[WilsonKernelInputResponse.lean](WilsonKernelInputResponse.lean) differentiates
actual ordered walks, both common-endpoint connectors and the full path mean
at arbitrary fields. `inputScore_is_log_derivative` identifies the next
kernel's input score, including its differentiated Haar normalizer. Zero
path means are allowed; the normalizer subtracts the exact one-link mean.

[WilsonGeneratedInputFisher.lean](WilsonGeneratedInputFisher.lean) pays the
next kernel's input Fisher excess under the full first generated Wilson law.
For `I(s,q,d) = integral rho_s(q,v)*centerScore(s,q,d,v)^2`, it proves
`I <= (s/norm(q)+416)*norm(d)^2` when `norm(q)>=1/2`. The complete product
score has second moment `sum I`; distinct centered rows cancel exactly.
The positive excess `max(0,I-s*norm(d)^2)` is bounded on the whole group by
`(416+512*s*A+2^19*s^2*A^2)*norm(d)^2`, where `A` is the implementing local
physical curvature sum. Zero means remain included.

Put `H = WilsonGeneratedSourceEntry.entropy`, `r = sourceRate*wilsonReserve`,
`P = (4*(256*H)^2+8)/r^2` and `C = 2464+(2^25+2048)*P`. For `beta>=1`,
incoming width `s>=4*beta`, outgoing width `0<=u<=8*beta`, every reference
index `j` and source set `T`, `actual_input_fisher_sharp` bounds the complete
next-kernel input-score second moment, marked by `exp(sourceRate*beta*energy(j,T))`,
by `u` times the actual marked expectation of the squared mean-derivative
rows, plus `129*C*sum(c^2)*exp(H*card(T))`. The frames and amplitudes describe
actual original-link rotations. Both kernels, the first generated prior
and all normalizers remain explicit. Constants precede coupling, volume,
reference index, source anchors and frames; the excess coefficient is
independent of coupling. Taking both widths `4*beta` gives the fixed calibration.
For any `epsilon>0`, `fixed_width_input_excess_small` chooses the explicit
threshold `max(1,129*C/epsilon)` before volume and frames. For
`threshold<=beta<=betaStart`, with both actual widths still `4*betaStart`
and the first Wilson prior at `betaStart`, the unmarked excess is at most
`epsilon*beta*sum(c^2)`. The leading term still uses the actual nonlinear
mean derivatives and width `4*betaStart`.
This averages retained outputs and concerns the first marginal only. It
does not pay a fixed-retained conditional reserve, the prior-score cross
terms, coordinate contacts, local collar normalization or arbitrary-depth
source preservation.

[WilsonFlatCollarForcing.lean](WilsonFlatCollarForcing.lean) gives an
actual nonlinear test of the frozen-exterior shortcut. The next retained
field is a constant unit imaginary quaternion and is flat. Every current
link except one free second link is fixed at identity, so every wholly
exterior physical plaquette is flat. For the full first generated prior
and next normalized kernel at the same width `s>0`, an explicit turn
`(255-32I)/257` raises their joint weight by at least `exp(2*s/257)`.
Every maximizer of the literal single-link Haar weight has chord at least
`8/1285` from identity and an incident plaquette potential at least
`32/1651225`. These constants precede volume and the first Wilson coupling;
`s=4*betaStart` keeps both physical widths unchanged. The proof uses exact
mixture reflection, gauge symmetry and a lattice sum over all ordered
paths, with every Haar normalizer retained.
This rules out obtaining a quiet conditional center from curvature
regularity of a frozen exterior alone. It does not refute the full-complement
reserve: the actual fluctuating collar and its relative kernel mismatch
must still be integrated and paid. No reference-normalized bad-activity
bound or negative marginal Hessian follows from this conditional maximum.

A separate literal two-kernel profile fixes an older flat field with unit
incoming means, retains identity and fixes the current exterior at identity.
At `s>0`, every maximum has witness potential at least `49/200`. A fixed first-edge
incoming row has relative factor `exp(-s)` against its unit-direction peak.
At `s=4*betaStart` it pays the complete winding source and the
`betaStart*S/288` curvature debit with remainder `exp(-betaStart/8)`, before
volume, reference index and source selection. Integration retains the same
supplied positive reference partition. The peak-profile numerator is
`exp(s)` times the original profile; its reference ratio has no bound proved here.
This is a fixed-older-field calibration, not an averaged-law activity bound.

The physical family is represented in the actual rooted Haar coordinates.
Erasing the selected coordinate sets its physical link to the retained
unit imaginary quaternion, rather than identity. The erased field has a
plaquette potential of one and full winding-reference energy at least
`wilsonReserve = 1/557568`, for every volume and reference index. The raw
source erasure factor, for `beta>=0`, is at least
`exp(sourceRate*beta*wilsonReserve)` and
has no coupling-independent cap even at a fixed volume. This concerns the
isolated baseline; the complete normalized source retains its exact
cancellation. Constant-gauge covariance also proves that the full incoming
Wilson integral is a class function of the varied physical link.

For this forced family, the mean annulus is unconditional: every mean has
norm at least `3/4` for every free physical link. The exact rooted Haar
family therefore has a true joint maximum and partition at least its peak
weight times `laplace(2^94*(s+1))`, before volume and the original Wilson
coupling, for `s>=0`. Both physical widths remain `s`, so `s=4*betaStart`
is unchanged. This actual conditional denominator is distinct from the
completed-reference activity denominator; their ratio remains unpaid.

[WilsonConditionalFisher.lean](WilsonConditionalFisher.lean) extends fresh
Fisher control to each fixed retained field `V`. If `F` is any nonempty
actual generated prior and `B = D log K_s(V | U)`, then under the literal
conditional law proportional to `F(U)*K_s(V | U)`,
`E (D log F)^2 <= 2*s*sum c^2 + E B^2`. Both expectations retain the same
conditional partition. The input prior before the chain may be any positive
continuous density. Fixed unit imaginary frames and real coefficients may
be chosen arbitrarily; no small-field or nonzero-mean condition is used.

`wilson_fixed_retained_fisher_thermal` gives the fresh term
`16*beta*sum c^2` for actual Wilson initial data when `beta_start>=0`,
`s=4*beta_start` and `beta>=beta_start/2`, before every volume, nonempty
prior depth and retained field. `weighted_fisher_deficit` also retains the
posterior variance after reweighting. The next-kernel forcing expectation
remains unpaid. The centered identity is now exact:
`Var(S)+Cov(S,B)=E C` for the complete score. Its consequence is
`Var(D log F)<=2*s*sum c^2+Var(B)`, retaining the exact nonnegative posterior
variance deficit. Both variances use the same actual conditional law;
coherent means are not charged to this fluctuation bound.

[WilsonWeightComparison.lean](WilsonWeightComparison.lean) compares exact
normalized positive weights, centered variances and changes of means.
[WilsonGeneratedComparison.lean](WilsonGeneratedComparison.lean) applies it
to the actual normalized SU(2) kernel. For an incoming perturbation
`W'=W*exp(R)` with `abs(R)<=epsilon` everywhere and `s,epsilon>=0`, write
`F=coarseDensity W`, `F'=coarseDensity W'`, and let `D` rotate output links
in unit imaginary frames with coefficients `c`. Under the **original**
normalized output law:

```
E_F abs(D²(-log F') - D²(-log F)) <= 2*s*(exp(2*epsilon)-1)*sum c²
E_F (D log F' - D log F)² <= s*(exp(2*epsilon)-1)²*sum c².
```

The pointwise error keeps the original posterior score variance; the fresh
Fisher estimate pays its full-Haar average. `generated_prior_comparison`
allows any exact preceding finite chain. For Wilson data, `s=4*beta_start`,
`beta_start>=0`, `beta>=beta_start/2` and `epsilon<=1/2`,
`wilson_current_comparison_small` gives `64*beta*epsilon*sum c²`, before
volume and depth. A single existing plaquette action scaled by `delta/2`
has amplitude at most `delta` and attains both zero and `delta`.

`actual_conditional_curvature_comparison` also uses the unchanged next
conditional law at any fixed retained field. Its bound is
`(exp(2*epsilon)-1)*(3*s*sum c²+Var(nextInputScore))`, with all kernel
normalizers retained. This forcing variance is not paid by the theorem.
The incoming perturbation must be independent of the output and bounded
in global sup norm. An extensive remainder need not meet a small uniform
bound; no spatial summability, kinetic-relative reserve or nonlinear
iteration gain follows from this comparison alone.

[WilsonRootedFisher.lean](WilsonRootedFisher.lean) carries this estimate to
the actual independent rooted Haar coordinates and arbitrary fixed exterior
root values. A free root appears as `u_i*R_i(V)` in exactly one fine link.
Right translation rotates its quaternion centre without changing its norm
or Haar normalizer. Every fixed tree and exterior factor remains in the
exact older-history weight. `conditional_expectation_rooted` identifies
normalized expectations for gauge-fixed densities and marks.

`chain_rooted_restricted_variance_le` proves
`Var(D_I log F)<=2*s*sum_{i in I} c_i^2+Var(D_I log w)` under the actual
restricted density `F*w`, for every nonempty prior chain, retained field,
exterior assignment and set `I` of integrated roots. The next score uses
the actual ordered paths and all normalizer derivatives.
`wilson_rooted_restricted_variance_thermal` gives the fresh coefficient
`16*beta` on the same calibration, before volume, depth and exterior data.
These rotations act on the **integrated** roots. Derivatives of selected
roots held fixed in the reserve calculation, the forcing variance, local
bad/interface payments and positive signed reserve remain open. The
factor-two bound alone cannot pay a positive leading reserve.

[WilsonKernelBirthResponse.lean](WilsonKernelBirthResponse.lean) pays the
fourth output response on a kernel mismatch region. With
`h(q,v)=norm(q)-pairing(v,q)`, its exact half-temperature tilt and Haar
moments give `integral exp(s*h/2)*abs(D4 rho_s)<=34*s^2*exp(8)` for
`s>=1`, `norm(q)<=1`, including zero centres. The actual complementary
C4 cutoff defines `badKernel=rho_s*(1-cutoff(h/delta-1))`. For `delta>0`,
it is zero for `h<=delta` and equals the kernel for `h>=2*delta`. Its true
ordered fourth response, with every cutoff contact, has L1 norm at most
`1088000000*s^2*exp(8-s*delta/2)` when `s>=1`, `norm(q)<=1` and `s*delta>=1`.

For `s=4*beta_start`, `beta_start>=1`,
`beta_start/2<=beta<=beta_start`, `delta=p^2/(8*beta)` and `p^2>=512`,
`actual_prior_badKernel_thermal_small` gives
`integral dmu(U) integral dH(v) abs(D4 badKernel)<=beta^2*exp(-p^2/8)`.
Constants precede volume, any actual current probability prior and all
unit frames. The cutoff is endpoint-gauge covariant, with joint
continuity and product integrability. For finite Borel input measures,
continuous signed amplitudes retain their actual L1 mass. A chord mismatch
at least `theta>0`, with mean norm at least `1/2`, lies in the full-kernel
part at `delta=theta^2/8`.
All four derivatives in this module act on one output link.

[WilsonKernelPatternResponse.lean](WilsonKernelPatternResponse.lean)
extends this payment to arbitrary mixed output words through total order
four. `patternDensity` keeps the actual normalized product kernel on every
link and inserts the complementary mismatch cutoff on a nonempty set `S`.
For the same coupling window and `p^2>=512`, its generated signed mixture
`M_S(V)=integral A(U)*patternDensity(U,V) dmu(U)` satisfies

    integral abs(D_w M_S) dH
      <= sqrt(beta)^length(w) * exp(-p^2*card(S)/16) * integral abs(A) dmu.

The ordered word may repeat links or act outside `S`. Constants precede
volume, any current finite Borel input law, selected set, locations and
unit frames. `realResponse_product` keeps each coordinate's derivative
order, and `mixture_pattern_response` proves differentiation through the
actual input integral. Continuous signed amplitudes and finite bad
restrictions retain their actual L1 mass. Joint integrability and actual
lattice gauge covariance are proved; zero means are included.
`actual_prior_pattern_thermal_small` specializes to the implementing
ordered-path means and any current probability law.

This is a per-word Haar L1 bound. Spatially summed derivative norms,
fixed regular-boundary suprema, connected-activity reconstruction,
low-mean payment, fresh sourced partitions and the full signed reserve
remain open.

The primitive `WilsonConditionalSourceVariance` theorem concerns the bare
fine Wilson sum `F_T`. The structural contract uses a selected positive
reference energy `E_(i,T)`.
Its primitive chart comparison is proved below; the full generated-law
comparison remains open. Compatibility of numerical rates alone does
not identify these observables. This is a primitive conditional Wilson-source comparison;
it does not identify a generated action with a Wilson action or
reconstruct the sourced large-field complement. Generated remainders, retained reference
interactions, activity interfaces and the full-complement
contact-minus-variance reserve remain to be estimated. The ordered-Lie
derivative dictionary and all-order RG preservation remain distinct.

[WilsonConditionalReference.lean](WilsonConditionalReference.lean) gives
the positive reference its own response dictionary in the actual rooted
coordinates. Its spatially weighted pair budget is
`3^k*pairResponseBudget k`, uniformly before volume, reference depth,
retained field and every chart point with root norms at most one.
For the actual inserted source, `referenceEnergy_eq_sourceRows` is an
exact sum of three quaternion norm squares per plaquette, including the
square-root-weighted Wilson chord. Its affine model retains the actual
background row values and differentials. Put
`B=288+abs(responseBudget 0)+3*abs(responseBudget 1)+9*abs(responseBudget 2)`.
Here `responseBudget` is from `WilsonKineticResponse`. For retained
plaquette chords at most `theta>=0` and fluctuation sup norm at most `r`,
where `0<=r<=1`, the error is at most
`(9*B^2/2)*(theta*r^2+r^3)*card(T)`, uniformly in volume, reference index
and retained background. With `theta=r=p/sqrt(beta)`, `p>=0`, `beta>0`
and `p^2<=beta`, `referenceEnergy_affine_error_thermal` bounds the exponent
error by `9*B^2*p^3/sqrt(beta)*card(T)`. Norm-one linear frame changes keep
the same bound when the actual affine rows are transformed together.
These are twelve real rows at a general background; no identification with
the nine-row identity tangent, or sourced regional normalizer, is assumed.
For a specified nonzero law supported on the thermal chart, the logarithmic
source moment changes by at most `t*9*B^2*p^3/sqrt(beta)*card(T)`, provided
both exponential sources are integrable. For any specified base Hamiltonian
whose physical and affine sourced minima are attained in that same chart,
the actual restricted minima differ by the same amount. Their combined
log-moment-plus-minimum comparison costs twice this amount. The theorem
does not compare global minima or the law outside the regular chart.

[SU2WilsonJets.lean](SU2WilsonJets.lean) supplies the shared ordered
quaternion jet calculus for this dictionary and the rotation calculus.
[WilsonKineticLocality.lean](WilsonKineticLocality.lean) proves exact
connector supports and translation incidence: a fixed link meets at most
`card S` translates of a finite path support `S`. This spends one extra
connector moment rather than the size of a surrounding ball.

Put `B_ref=9648*lambda+54*pairResponseBudget 3`. For every selected
reference set `T`, the true rooted Hessian satisfies
`abs(D^2 E_(j,T)(B)[A,A]) <= B_ref*mass A` whenever every root norm of
`B` is at most one. The constant precedes volume, reference depth,
selected set and retained field. The exact existing calibration satisfies
`sigma*B_ref <= g/4`; no smaller source rate is substituted.
For the primitive Hamiltonian `H`, set
`H_ref,t(B)=H(B)-t*beta*energy j T (rootedChart n V B)`.
At `4<=alpha<=8`, `p>=0`, `beta>0`,
`beta>=thermalThreshold 4 p`, retained plaquette chords at most
`p/sqrt(beta)`, every `0<=t<=sigma` and every root point in the fixed
radius `r*`, `referenceSourceHamiltonian_hessian_lower` proves
`D^2 H_ref,t(B)[A,A] >= (3*beta*g/4)*mass A`.
Here `j` indexes the constructed reference; the input Hamiltonian is
still the actual primitive Wilson conditional Hamiltonian. This is not
preservation for an arbitrary current generated action.

The same file proves signed exponential-weight coercivity for the true
reference-sourced Hessian, including both growing and decaying weights.
Put `eta_E=min(centerRate,factorDecayRate/256)>0` and
`W_E=49*exponentialVolumeBound 4 (2*eta_E)`. The fixed source rate retains
`beta*g/4` weighted coercivity. Exact path geometry and supported operator
bounds pay the long connectors without a surrounding-ball estimate.
The reference force at the canonical lift is bounded by
`(18*lambda+18*D_2)*theta*sum_i norm(C_i)`, where `D_k=pairResponseBudget k`
and retained plaquette chords are at most `theta`.

[WilsonConditionalReferenceSource.lean](WilsonConditionalReferenceSource.lean)
constructs every actual sourced minimum in the fixed chart. Define
`C_Ecenter=144*sqrt(W_E)/g` and
`B_E(p)=max(1,max(thermalThreshold 4 p,(2*C_Ecenter*p/r*)^2))`.
For `beta>=B_E(p)` the minimum has root displacement at most
`C_Ecenter*p/sqrt(beta)` and lies within `r*/2`. About that same minimum,
selected second moments cost `C_Emoment*card(S)/beta`, with
`C_Emoment=72*W_E/g`. The boundary score costs `6*W_E/r*`, inverse columns
cost `4*sqrt(W_E)/g`, and the absolute integrated score remainder costs

```
C_Erem = C_Emoment*(4422*M3+2048*exp(3)+162*sigma*D_5).
```

Here `M3=factorThirdBudget`; the actual kernel, Haar and repeated-link
contacts remain. The last term pays the selected fluctuation support
and translated path incidence. The signed mean displacement is bounded
by `C_Emean/beta`, where
`C_Emean=(6*W_E/r*+C_Erem)*4*sqrt(W_E)/g`.

[WilsonConditionalReferenceEntropy.lean](WilsonConditionalReferenceEntropy.lean)
then proves the actual positive-reference comparison. Set

```
C_Evalue = lambda*(12*C_Emean+4752*C_Emoment)
  +3*D_1*C_Emean+9*D_3*C_Emoment
H_E = sigma*C_Evalue > 0.
```

For the same actual source law, every test anchor set `P` satisfies
`beta*abs(E_t E_(j,P)-E_(j,P)(b_t))<=C_Evalue*card(P)`.
The source anchors and test anchors may differ.
`calibrated_chart_reference_source_entropy` proves

```
abs(log(Z_sigma)-log(Z_0)-(m_0-m_sigma)) <= H_E*card(T).
```

These explicit constants precede `p`, coupling, volume, reference index,
retained field and source anchors; the threshold `B_E(p)` precedes volume.
The fixed source rate is unchanged. Each partition integrates the actual
primitive Wilson conditional density with the selected positive-reference
tilt on the same declared chart. Each minimum is taken over that chart;
its exact source-dependent movement is retained. The normalization and
mean arguments share the compact Gibbs and minimum-envelope lemmas.

The full generated-law source comparison remains open. Its remaining
inputs include the actual generated remainder, sourced chart complement,
regional normalization, interfaces and winding terms, and matching the
conditional minimum shift to the explicit retained-source ledger.
The primitive input is not identified with a generated action. None of
these chart estimates supplies the full-complement signed reserve or a
repeatable nonlinear step.

The [Gaussian source-offset calibration](../../../../../tools/yang-mills/conditional_source_minimum_diagnostic.py)
and [results](../../../../../tools/yang-mills/conditional_source_minimum_results.json)
test this matching step in the actual four-dimensional full-cell tangent.
At momentum `(0,pi,0,0)`, an exact rational 49-coordinate solve gives
fine-plaquette response `a/3` to the retained direction-zero profile
`a*(-1)^x1`. Per coarse cell, the fine, kernel and generated mode energies are
respectively
`4*a^2/9`, `8*a^2/9` and `4*a^2/3`; the selected fine-plaquette energy is
`a^2/18`, a fraction `1/24` of the generated mode energy.

For the three-color Gaussian law and a source `0<rho<1`, put
`c=beta*Var(C_T A)`, `m=E(C_T A)` in the nonzero color. The exact Gaussian
identity is `log E exp(rho*beta*F_T)=-3*log(1-rho*c)/2
+rho*beta*m^2/(2*(1-rho*c))`. The determinant term has a rank bound, but
the second term is the actual retained minimum shift. With
`a=p/(4*sqrt(beta))`, the actual Cartan retained field lies in the closed
half-radius good plateau and this shift is at least `rho*p^2/288`.
For this mode it is at most `rho*beta*G_coarse/(24*(1-rho))`, so matching
the retained source has a positive margin. The rational mode calculation
is exact computation outside Lean; finite-torus covariance and spatial
rows are numerical diagnostics. They neither estimate the nonlinear
Haar source. The all-mode quadratic comparison is proved separately below.

[WilsonGaussianSources.lean](WilsonGaussianSources.lean) treats every volume
and every prior Gaussian elimination depth at the fixed relative kernel
strength `4`, with arbitrary retained real and complex tangent fields.
`selected_energy_hessian` identifies three real scalar rows per selected
plaquette and color with the actual identity Hessian of `energy j T`,
including the ordered connectors. The quadratic Taylor coefficient is one
half of this Hessian. Selected rows are dominated by the complete generated
fine precision; the coarse precision may retain gauge and harmonic zeros.

Let `F_T` be this selected quadratic energy on the actual conditional mean
plus its Gaussian innovation, `Delta_T(t,V)` its exact minimum shift, and
`G(V)` the generated coarse three-color Schur energy, with its factor one
half. For every `beta>0`, `0<=t<1`, torus, depth, selected set and retained
field, `color_source_entropy` and `colorMinimumShift_same_rate` give

```
0 <= log(E exp(t*beta*F_T)) - beta*Delta_T(t,V)
  <= -(9/2)*card(T)*log(1-t)
0 <= Delta_T(t,V) <= t*G(V).
```

`colorMinimumShift_eq_schur` identifies `Delta_T` exactly with the difference
between the unsourced and sourced coarse Schur energies. The source is
inserted in the fine kinetic form and the soft penalty remains unchanged.
For `t<=1/2`, `color_source_le_coarse` consequently bounds the logarithmic
moment by `t*beta*G(V)+9*t*card(T)`. Constants precede volume, prior depth
and retained fields. No per-depth source amplification is used. The generic
real/complex integral and finite-row determinant arguments live in
[GaussianQuadraticSources.lean](../../ProbabilityTheory/GaussianQuadraticSources.lean).

[WilsonGaussianSourceLocality.lean](WilsonGaussianSourceLocality.lean)
localizes the produced source in the same fixed spatial norm. Set
`eta=min(factorDecayRate,conditionalInverseRate)/1024` and
`D_T=G_0-G_t`, the difference of the actual unsourced and sourced coarse
precision matrices. Its quadratic form divided by two is the retained
minimum shift for one real or complex tangent field. The theorem
`retainedSourceMatrix_frozen_spatial_total` proves

```
sum(e,f) exp(eta*dist(e,f))*norm(D_T(e,f))
  <= frozenSourceBudget*t*card(T)
```

for every volume, prior Gaussian depth, selected set and
`0<=t<=WilsonKineticResponse.sourceRate`. Both rates and the finite budget
are fixed before these quantifiers. Every pair is counted, including
diagonal and overlapping links. The exact identity
`D_T=16*t*U^*(I-t*C*H^(-1)*C^*)^(-1)*U`,
with `U=C*H^(-1)*Q^*`, uses the actual conditional precision `H`, selected
rows `C` and averaging matrix `Q`. The inverse on the selected row space
has lower precision `1-t`; this avoids repeated per-depth source losses.
The budget is
`48*sourceRowBudget(eta)^2*inverseRowBudget^2*blockColumnBudget(eta)^2`
times `sourcePrecisionInverseBudget`, with each factor defined in the
module. The factor `48=16*3` counts the three scalar rows per plaquette.
[WilsonKineticCalibration.lean](WilsonKineticCalibration.lean) shares the
exact rational bounds on the existing radii and inverse budget with
[WilsonConditionalReference.lean](WilsonConditionalReference.lean).

These statements concern the full identity-background quadratic reference.
The actual nonlinear generated remainder, noncentral flat-background
matching, regional reference normalizers and sourced bad-region interfaces
still have to be paid under the actual generated Haar law.

The probability modules
[GibbsInfluence.lean](../../ProbabilityTheory/GibbsInfluence.lean) and
[GibbsSpatialComparison.lean](../../ProbabilityTheory/GibbsSpatialComparison.lean)
provide a nonlinear local-source comparison tool. For the actual normalized
density `exp(-H)` on a finite nonempty product of three-dimensional balls,
strong convexity
`c>0` and the weighted mixed-Hessian condition
`sum_i exp(eta*dist(i,j))*M(i,j)/c <= kappa < 1` imply

```
abs(Cov(F,G)) <= sum(i,j) exp(-eta*dist(i,j))*L_F(i)*L_G(j)/(c*(1-kappa)).
```

The marks have C² regularity and block derivative budgets `L_F,L_G`;
the Hamiltonian is C³ and the bounds hold on the doubled chart. Every
pair is included. Random single-site conditioning retains the score
covariance, and its number-of-sites factor cancels when the exact covariance
decrements are summed. No finite interaction range is assumed.
For `H+s*R-t*F`, the same hypotheses throughout `0<=s,t<=1` give
`sourceCost_perturbation_le`: if every block derivative of the extensive
remainder `R` is at most `epsilon`, the difference between the normalized
logarithmic source costs is at most
`epsilon*V_eta*sum_i L_F(i)/(c*(1-kappa))`.
Here `V_eta` is a volume-independent exponential counting bound.

This does not yet instantiate the frozen generated Wilson contract.
The full sourced Gaussian form and its moving minimum must stay in the
reference. Its coordinate transformation, the regular integration domain,
noncentral flat backgrounds, regional normalizers and sourced bad-region
activities still need comparison under the actual conditional Haar law.
Strong convexity of the full forward Wilson prior is not assumed.

[WilsonReferenceSourceComparison.lean](WilsonReferenceSourceComparison.lean)
provides a second comparison for bounded nonlinear weights on the complete
three-color identity Gaussian reference at relative kernel strength four.
Its response-column budget
`C = sourceRowBudget(frozenSpatialRate) * inverseRowBudget` is fixed before
volume, prior Gaussian depth and selected plaquettes. The source has exactly
`9*card T` real rows. For coordinatewise Lipschitz budget `epsilon*sqrt beta`,
the correction after the exact Gaussian minimum and determinant is at most

```
epsilon*sqrt(beta)*sum_i |sourceCenter(i)|
+ 9*card(T)*noisePrice(1-t, sqrt(t)*epsilon*C),
noisePrice(delta,a) = 3*|a|/(2*sqrt(delta)) + a^2/(2*delta).
```

At zero mean, `zero_mean_completion_source_le` adds only the Gaussian
entropy `-(9/2)*card(T)*log(1-t)`. The error vanishes with `epsilon`;
there is no ambient-volume or prior-depth factor. The bounded nonlinear
weight defines a probability measure with every normalization explicit.
`completion_source_entropy_at_minimum` compares the same source with the
actual infimum shift of its nonlinear completed potential, retaining twice
the Gaussian-center displacement and the same determinant and noise price.
`WilsonHaarCompletion.local_kernel_haar_entropy_at_minimum` instantiates this
with the constructed local kernel factors plus the exact regular Haar cost.
For `0 <= t <= sourceRate`, `sourceCenter_l1_regular` bounds the displacement
by `9*t*Bcenter*M*theta*card(T)` when each selected Gaussian source offset
is at most `M*theta`. Here `Bcenter = C*sourcePrecisionInverseBudget` is
fixed before volume, depth and selected plaquettes. With
`theta=p/sqrt(beta)`, `p>=128`, and remainder Lipschitz scale `R/theta`,
`regular_completion_entropy` gives the explicit price `H(R,M)*card(T)`:

```
H(R,M) = 9*(1 + 3*R*C/128 + (R*C/128)^2
             + 2*sourceRate*Bcenter*M*R).
```

This constant precedes `p`, inverse coupling, volume and Gaussian depth.
`exists_regular_family_entropy` chooses one supported bounded completion
of a local family on a convex noise domain before all source sets, source
parameters and means. Its actual nonlinear minimum shift is retained.
The local family, derivative budget and regular source-offset bound are
explicit inputs; their production from a generated Wilson state is not
assumed to follow from this estimate.
This is an auxiliary Gaussian completion estimate. Applying it to the
generated Haar law still requires the actual remainder response dictionary, the full
matched kinetic form on noncentral flat backgrounds, and the relative chart
and sourced bad-sector normalizers.

[WilsonActivityBoundary.lean](WilsonActivityBoundary.lean) tests regional
normalization in the actual original Wilson law on the side-eight torus.
All links except `(0,0)` are fixed in a period-four Cartan profile. Its
background plaquette chords are at most `7*theta/8`, including the seam.
Writing `psi(v)=1-Re(v)` and `k(r)=4+2*Re(r)`, the exact six-plaquette
incident action is `2*psi(r)+k(r)*psi(v)`; the complete exterior action
is retained in `conditionalWeight_eq_incident`. The normalized one-link
conditional is exactly the Haar kernel with precision `beta*k(r)`.

For `beta>0` and `64<=p<=sqrt(beta)`, at `theta=p/sqrt(beta)` one such
background gives `badActivity>=1/4` and, for every `t>=0`,
`log(sourceRatio)>=t*p^2/4-log(2)`. The source is the bare selected
physical plaquette. The existential counter-calibrations apply at
`p=p0*(1+log(beta))^2`, `p0>=128`, above every coupling floor. Regular
exterior alone therefore supplies neither exponential smallness of this
normalized elementary bad insertion nor a uniform unshifted conditional
source entropy.

The same example has a positive fixed-reference estimate. Let
`R(beta,r)=regionalPartition(beta,r)/regionalPartition(beta,1)` for
the actual incident Wilson actions. For `beta>=6` and `Re(r)>=0`,
`R<=exp(-beta*psi(r))`. For `0<=t<=1/4`,
`reference_source_bad_thermal` bounds `R` times the normalized
source-weighted bad insertion by `exp(2-49*beta*theta^2/256)`.
The reference ratio is an explicit interaction. This is a value bound
for one original-law region; its four differentiated contacts, general
connected regions, generated-law estimates and iteration remain open.
It does not contradict the shifted-minimum source target or refute the
frozen attack. The [diagnostic](../../../../../tools/yang-mills/wilson_regional_boundary_diagnostic.py)
and [results](../../../../../tools/yang-mills/wilson_regional_boundary_results.json)
give separate floating-point quadrature and non-Abelian action checks.

[WilsonConvexCompletion.lean](WilsonConvexCompletion.lean) constructs a
global C4 auxiliary Hamiltonian for the primitive one-step Wilson
conditional action, with the actual normalized averaged kernel and exact
logarithmic Haar Jacobian. Each factor retains its quadratic Taylor
polynomial; only its higher remainder is cut off. The reusable construction
is in [QuadraticCompletion.lean](../../Analysis/QuadraticCompletion.lean).

Writing `B3 = factorThirdBudget + 2048*exp(3)`, `A33 = 192000000*33` and
`D = 68*B3*(1+A33)^2`, `completed_hessian_error` gives

```
abs(D2 Hhat(B)[A,A] - D2 H(0)[A,A]) <= beta*D*r*sum norm(A_i)^2.
```

This holds for `beta >= 1`, `0 <= alpha <= 8` and `0 < r <= 1/132`, uniformly over
volume, retained fields and tangent fields. All cutoff contacts remain;
support size is at most 33 and incidence at most 68, including Haar.

Choose `g = centerGap = 1/(65544*pi^2)` and
`rstar = min(1/132, g/(2*D))` before volume and boundary data.
For `p >= 0`, `alpha` in `[4,8]`, `beta >= max(1,thermalThreshold(4,p))` and
retained plaquette chords at most `p/sqrt(beta)`, `completed_hessian_gap` gives
a global lower Hessian bound `beta*g/2` times counting mass.
`completed_hessian_upper` gives the explicit upper bound, and
`completed_hessian_range` retains range four in the ancestor-cell metric.
At `beta >= completionThreshold(p)`, `thermal_agreement` and
`exists_common_center` retain the original thermal chart and curved
stationary center. `stationary_center_unique` proves uniqueness for
the completion. The threshold also precedes volume and retained fields.

This constructs an auxiliary potential. Normalized integral comparison,
full-Haar bad-region payment and local remainder bounds for later
generated priors are not supplied; neither is all-order analyticity.

[WilsonLocalInsertions.lean](WilsonLocalInsertions.lean) uses the same
local Taylor calculus for bounded modifications under the actual generated
law. Put `r=p/sqrt(beta)` and `delta=B3*p^3/sqrt(beta)`. For
`beta>=max(1,(132*p)^2)`, `p>=1`, `alpha` in `[0,8]` and `delta<=1`,
`regularActivity_thermal_jets` bounds every root jet of `exp(R_f)-1`
through order two, divided by `sqrt(beta)^k`, by
`2*exp(delta)*delta*(1+A33)^2`. All cutoff contacts and original supports
remain. The extra threshold `beta >= (B3*p^3)^2` ensures `delta<=1`.

At later steps `nextPatch` selects only the next kernel and Haar factors
meeting a root patch `T`, at most `68*card(T)` factors.
`conditional_partition_comparison` bounds the logarithmic insertion
normalizer by `68*delta*card(T)`.
`generated_source_comparison` bounds the change in any finite logarithmic
exponential-source moment by `136*delta*card(T)`, including the second
normalization. These comparison bounds need only `p>0` and the chart
threshold, not `delta<=1`. They hold for any finite depth with the
literal generated prior unchanged. `wilson_source_comparison` retains
the actual Wilson starting density, `s=4*beta_start` and
`beta_start/2<=beta<=beta_start`.

`kernel_taylor_removal` and `haar_taylor_removal` identify the quadratic
replacement on the regular chart, including the kernel reference
normalizer and Haar constant. `fullTerm_sub_regularTerm` keeps the
remaining outside-chart term explicit. The full-Haar inserted law is
normalized exactly by `conditionalLaw_tilted` and
`conditional_inserted_probability`.
[BoundedTiltComparison.lean](../../ProbabilityTheory/BoundedTiltComparison.lean)
supplies the reusable normalized probability-law comparison. For a log
tilt bounded by `K`, the bounded mean changes by at most `4*K*M` at
amplitude `M`. Tilting two probability factors by a log interaction of
that size costs at most `12*K*M*N` in the covariance of marks from the
two factors. The spatial application supplies the bound on the local
log interaction. The full signed reserve remains open.

[WilsonRegularCovariance.lean](WilsonRegularCovariance.lean) proves spatial
covariance decay for the completed primitive conditional reference.
For the preceding regular retained-field conditions, any cutoff
`0 < rc <= rstar`, any free region and arbitrary frozen exterior values,
normalize `exp(-Hhat)` on any positive-radius product ball. Set

```
U = hessianUpper + D*rstar
K = (3 + 4*U/g)^12
gamma = 1/(4096*K)
eta = gamma/64 > 0.
```

These constants precede volume, retained fields, region and exterior.
The reusable [finite-support coloring theorem](../../Combinatorics/FiniteSupportColoring.lean)
uses `4096 > 68*33` colors. `Chart.variance_heatBath` and `Chart.locality`
combine full-Hessian variance tensorization with exact finite propagation;
no diagonal dominance is assumed. `Chart.covariance_decay` gives

```
abs(Cov(F,G)) <= sqrt(A*B)*exp(gamma/2)*exp(-2*eta*dist(l,k))
```

for continuous marks supported in radius-four balls, with variances at most
`A,B >= 0`. `Chart.covariance_weighted_sum` bounds the exponentially
weighted covariance row by `49*A*exp(gamma/2)*exponentialVolumeBound(4,eta)`.
Diagonal and nearby roots are included.

With `rc=p/sqrt(beta)`, `p>0`, `beta>=(132*p)^2` and
`delta=B3*p^3/sqrt(beta)<=1`, the actual primitive Taylor activities have
variance at most `4*delta^2`. `Chart.activity_covariance_weighted_sum`
bounds the weighted row of any family selecting a factor incident to each
root by `196*delta^2*exp(gamma/2)*exponentialVolumeBound(4,eta)`.
`Chart.sum_abs_covariance_activity_le` sums a local mark's covariances
with **all** primitive factors, with bound
`3332*sqrt(A*(2*delta)^2)*exp(gamma/2)*exponentialVolumeBound(4,2*eta)`.
The count is volume independent; empty-support activities vanish.
`thermalChart` provides the cutoff above `completionThreshold(p)`.

`Chart.law_eq_primitive` proves equality with the normalized primitive
Wilson/kernel/Haar chart law when the integration radius and exterior
norms are at most `rc/2`. This is not a later generated-prior estimate:
comparison to its complete kinetic/winding interaction, sourced local
normalization, retained-field responses, connected bad regions and the
full-Haar signed reserve remain open. Pair covariance does not establish
higher connected cumulants. The constants are extremely conservative.

[WilsonRegularComparison.lean](WilsonRegularComparison.lean) integrates
that covariance control through a simultaneous variation of **all** local
Taylor remainders. Write `H0=sum T2(f)`, `Hhat=H0+sum R_f`,
`F_I=sum_(f in I) R_f`, and normalize each law on the same product ball
with the same frozen exterior. Coefficients `abs(w_f)<=1` retain the lower
Hessian bound `beta*g/2`, upper bound `beta*U`, exact supports and spatial
covariance rate. These bounds hold throughout
`H(s,t)=H0+s*sum R_f-t*F_I`, for `s,t` in `[0,1]`.

With `Cstar=3332*exp(gamma/2)*exponentialVolumeBound(4,2*eta)` and
`delta=beta*B3*rc^3`, `normalized_source_comparison` proves

```
abs(log E_Hhat(exp F_I) - log E_H0(exp F_I)) <= Cstar*delta^2*card(I).
```

The exact mixed log-partition Hessian pays the covariance of the selected
patch with the whole remainder sum. Both source normalizers remain.
`touching_card` bounds all factors meeting a root patch `T` by `68*card(T)`.
At `rc=p/sqrt(beta)`, `thermal_patch_comparison` gives
`68*Cstar*B3^2*p^6/beta*card(T)`.
`thermal_patch_comparison_small` makes this at most `epsilon*card(T)`
above the explicit threshold
`max(completionThreshold(p),68*Cstar*B3^2*p^6/epsilon)`, for `epsilon>0`.
The constants precede volume and background data; `delta<=1` is not required.
The shared variance proof is `WilsonRegularCovariance.Chart.variance_contract_for`.

The source is a selected Taylor modification, not an arbitrary curvature
source. Its quadratic-reference cost and nonzero mean are retained.
Later generated priors, full-Haar complements and connected interfaces are
not estimated here. The spatial rate has not been compared with the frozen
RG rate; no preservation of that weighted norm is inferred.

[WilsonGibbsCumulants.lean](WilsonGibbsCumulants.lean) derives spatial
third- and fourth-cumulant bounds from finite propagation and conditional
heat-bath variance contraction. All singleton and pair cuts are included;
coincident and overlapping supports are allowed. The mark budgets remain
separate.

[WilsonRegularResponse.lean](WilsonRegularResponse.lean) applies this to
**all** regular primitive profiles at once. Put
`C2=9996*exp(gamma/2)*exponentialVolumeBound(4,eta/2)` and
`C3=73304*exp(gamma/2)*exponentialVolumeBound(4,eta/3)`. Then

```
abs(Cov_Hhat(F,G) - Cov_H0(F,G))
  <= C2*delta*A*B*exp(-eta*dist(l,m)/2)
abs(Cum3_Hhat(F,G,H) - Cum3_H0(F,G,H))
  <= C3*delta*A*B*C*exp(-eta*(dist(l,m)+dist(l,k))/3).
```

These hold for fixed continuous marks in radius-four balls, with budgets
`A,B>=0` for covariance and `A,B,C>0` for the third comparison.
The two exact normalizers, linear terms and source-dependent means remain.
The covariance difference has a weighted row bound at rate `eta/4`.
At thermal cutoff, `delta=B3*p^3/sqrt(beta)`.
`Profile.jet` consists of genuine root-coordinate derivatives of order
`k<=2`, including cutoff contacts, with budget
`beta*B3*rc^(3-k)*(1+cutoffBudget(33))^k` on unit directions.
`covariance_jet_comparison` and `thirdCumulant_jet_comparison` instantiate
the bounds with these actual derivative marks.

The constants precede volume and admissible background data. These are
completed primitive regular laws, not later generated priors or full-Haar
laws. Root-coordinate jets are not identified with retained-field scores.
Generated-prior control, connected bad interfaces, the signed reserve and
preservation of the frozen RG rate remain separate obligations.

[WilsonRegularOutput.lean](WilsonRegularOutput.lean) identifies the actual
kernel output scores and diagonal contacts on a **fixed** primitive input
chart. With `s=alpha*beta`, the score's genuine linearization has error
`18*s*r^2`; the contact differs from `s` by at most `6*s*r`. The signed
contact-minus-covariance response `H` and the complete quadratic reference
response `H0` satisfy

```
abs(H(l,m)-H0(l,m)) <= E*exp(-eta*dist(l,m)/2)
weightedResponseSeminorm(eta/4,H-H0) <= E*V4(eta/4)
E = 6*s*r + 216*s^2*r^3*exp(gamma/2) + 36*C2*delta*s^2*r^2.
```

At `r=cutoff=p/sqrt(beta)` and `4<=alpha<=8`, `E/beta<=K(p)/sqrt(beta)`,
where `K(p)=48*p+13824*exp(gamma/2)*p^3+2304*C2*B3*p^5`.
The explicit threshold `(K(p)*V4(eta/4)/epsilon)^2` gives an
`epsilon*beta` row error, in addition to the chart hypotheses.
`output_curvature_identity` identifies `H` with the genuine negative-log
second derivative of the positive kernel ratio, normalized to one at the
base output. It is not asserted to have unit Haar integral over outputs.
The error in every rotation quadratic form is bounded by the same row
constant times `sum c(l)^2`.

On the agreement chart (region radius and frozen exterior at most
`cutoff/2`), `outputRatio_primitive_integral` retains the exact primitive
Wilson action, kernel normalizers and Haar Jacobian. The reference is the
complete quadratic law on those same product balls, with nonzero means
retained. This is a counting-mass error, not a kinetic-relative reserve.
Later generated priors, full-Haar bad/interface payment and preservation
of the frozen RG spatial rate remain open.

[WilsonRegularSchur.lean](WilsonRegularSchur.lean) retains the cancellation
in the complete quadratic output response. The positive regional input
Hessian `A` has a unique response lift `m` satisfying `A(m,.)=L`, where
`L` is the linear part of the actual combined output score. The reusable
[QuadraticChartSchur.lean](../../ProbabilityTheory/QuadraticChartSchur.lean)
proves `Var(Lx+b)<=A(m,m)` for the normalized product-ball quadratic law,
with its affine potential terms, frozen exterior and normalizer retained.
It also proves the attained minimum identity

```
Schur(c) = s*sum c(l)^2-A(m,m)
         = min_x { s*sum c(l)^2-2*L(x)+A(x,x) }.
```

`output_curvature_ge_schur_thermal` bounds the genuine negative-log
output curvature below by `Schur(c)-epsilon*beta*sum c(l)^2`, at the
same explicit thermal threshold and under the same chart hypotheses.
`hessian_primitive` and `jointRay_second` identify the complete actual
primitive Hessian and joint variation; `jointRay_primitive` retains the
normalized kernel cost and Haar Jacobian. At every flat retained field,
including nontrivial flat holonomy, `schur_nonneg_of_flat` proves
`Schur(c)>=0`.

[WilsonRegularKinetic.lean](WilsonRegularKinetic.lean) strengthens this to

```
Schur(B) >= beta*integerQuadratic(0,V,B)
         = 2*beta*generatedQuadratic(n,0,4,V,B)
         >= (beta/9)*fieldEnergy(V,imaginary B).
```

Index zero is one integration. The joint primitive second derivative
splits into beta times the complete classical row form, the radial
kernel-normalizer correction and `(2/3)*sum norm(X_i)^2` from the Haar
Jacobian. The latter two are nonnegative at every aligned flat reference.
Minimization over a free region is bounded below by unrestricted
classical elimination, without replacing the conditioned law by a full
Gaussian. All colors, windings and flat holonomies remain explicit.
Every tangent is represented by unit frames, including zero entries.
`output_curvature_ge_kinetic_winding_tangent` gives the actual regular
output second derivative at least `beta*integerQuadratic-epsilon*beta*sum
norm(B_l)^2`; `output_curvature_ge_curvature_tangent` gives the physical
curvature consequence with coefficient `1/9`. The same explicit thermal
threshold applies. Exact primitive integral agreement still requires
radius and exterior at most `cutoff/2`.

The error remains counting mass and cannot be absorbed against massless
forward curvature uniformly in volume.

[WilsonCurvedKinetic.lean](WilsonCurvedKinetic.lean) identifies the exact
holonomy commutator between the genuine plaquette derivative and the
covariant curl. Plaquette chords at most `theta` give
`abs(curvatureJet-fieldEnergy) <= 96*theta*countingMass`.
No global closeness to a flat field is assumed.

[WilsonRegularCurved.lean](WilsonRegularCurved.lean) uses the actual rooted
block contraction and complete quadratic conditional gap to prove
`centerGap^2*sum norm(lift_i)^2 <= 64*sum c_l^2`. Retaining every contact,
normalizer and Haar term in `jointRay_second_curved` then gives

```
Schur(B) >= 2*beta*generatedQuadratic(n,0,4,V,B)
  - beta*(19968*theta/centerGap^2) * sum norm(B_l)^2.
```

For `theta=p/sqrt(beta)`, put
`Kc(p)=19968*p/centerGap^2`. Choose positive `epsilon,delta`
before volume, region, exterior, admissible retained fields and frames.
Above `(Kc(p)/epsilon)^2` and `(K(p)*V4(eta/4)/delta)^2`, with all
inherited Chart hypotheses, `output_curvature_ge_covariant_rows_tangent`
bounds the actual regular negative-log output Hessian below by
`2*beta*generatedQuadratic-(epsilon+delta)*beta*sum norm(B_l)^2`.

The quadratic is the covariant row minimum with the actual rooted block
derivative. Its curved comparison with the frozen nonlinear
kinetic/winding reference remains open. The full leading coefficient is
retained. The error is counting mass of order `p*sqrt(beta)`; it does not
yield an additive constant running-coupling shift or an iteration theorem.
Exact primitive integral agreement retains radius/exterior at most `cutoff/2`.

[WilsonFixedChartSchur.lean](WilsonFixedChartSchur.lean) varies the output
inside a neighborhood while keeping the input chart, domain, exterior and
prior fixed. Its posterior Hamiltonian is exactly
`H_W=H_base+s*sum <V0_l-W_l,M_l>`. The normalized kernel partition
functions stay in the base potential. `posteriorLaw_eq_tilted` and
`output_curvature_identity` identify the actual posterior and the genuine
negative-log output derivative, including the direct contact and centered
score variance.

Each root enters at most two means. Put `g=centerGap` and
`e=beta*(completionBudget*cutoff+576*r+672*delta)`.
For twice the input radius and exterior norm at most `r<=1`, output chord
at most `delta<=g/2304`, and `2*e<=beta*g/2`,
`output_curvature_lower` gives

```
G_W'' >= Schur(V0,a,c) - e*(1+128/g^2)*sum c_l^2.
```

The reusable [NonlinearChartSchur.lean](../../ProbabilityTheory/NonlinearChartSchur.lean)
uses variable-Hessian Brascamp–Lieb and the exact stationary cost split;
it preserves the complete Schur coefficient. With `K=completionBudget+1248`,
define `tau(epsilon)=min(1,g/2304,g/(4*K),epsilon/(K*(1+128/g^2)))` and
`fixedChartThreshold(p,epsilon)=max(1,(p/tau(epsilon))^2)`.
These constants precede volume, region, background and frames.
If cutoff, twice the input radius, exterior norm and output chord are at
most `p/sqrt(beta)`, `output_curvature_lower_thermal` reduces the debit
to `epsilon*beta*sum c_l^2`. All existing Chart hypotheses remain in force;
primitive agreement retains the half-cutoff conditions.
The error is still counting mass and the reference Schur form is at V0.
Current kinetic/winding comparison, next-chart gauge assembly, fresh
local source/minimum payments and full-Haar bad interfaces remain open.

[WilsonLogChartContact.lean](WilsonLogChartContact.lean) identifies the full
logarithmic-coordinate Hessian of that same regular output. For
`W=exp(B)*V0`, let `v` be the left velocity of `exp(B+t*A)*V0` at zero.
Then `sum norm(v_l)^2 <= sum norm(A_l)^2` and the coordinate Hessian is
exactly the group Hessian in `v` plus its actual posterior acceleration score.
For input radius/exterior at most `r<=1` and output logs at most `delta<=1`,
`accelerationContact_bound` gives `32*beta*delta*(6*r+delta)*sum norm(A_l)^2`.
The thermal specialization is `224*p^2*sum norm(A_l)^2`.

With the preceding threshold and all inherited Chart hypotheses,
`logOutput_hessian_lower_thermal` gives
`Schur(V0,v)-(epsilon*beta+224*p^2)*sum norm(A_l)^2` as a lower bound.
The reference uses `v`, not `A`. Only the acceleration contact gains the
`p^2` bound; the Schur discrepancy is unchanged. This is the prior Hessian;
the next-kernel/Haar terms are included below.
Current nonlinear kinetic comparison, fresh normalized local sources and
connected full-Haar interfaces remain open.

[WilsonRegularCurrent.lean](WilsonRegularCurrent.lean) identifies the next
root law using that actual regular output as its prior. Its positive
continuous weight is `prior(rootedSection)*density(next kernel)`, with
tree links fixed and the full root-Haar normalizer explicit.
`normalizer_chart` and `integral_normalized_chartDensity` prove exact
Haar-chart equality and normalized integral one. The actual kernel
normalization and logarithmic Haar Jacobian are retained.

At every aligned background, `kernelRay_second` equals
`s*countingMass(rootBlockL X)+normalizerContact`, the latter nonnegative
for `s>=0`. The Haar contribution is `(2/3)*coordinateMass X`.
For flat retained fields, the preceding complete kinetic/winding lower
bound and the next kernel with `s=delta*beta`, `delta>=4`, absorb the
counting error. Put `gamma=1/(589896*pi^2)` and choose
`beta>=(K(p)*V4(eta/4)/(2*gamma))^2`, with all inherited Chart assumptions.
`normalized_flat_reserve` proves

```
second derivative of -log(normalized chart density)(t*X) at t=0
  >= (2*gamma*beta+2/3)*coordinateMass X.
```

[WilsonCurrentChart.lean](WilsonCurrentChart.lean) extends the reserve
throughout the next regular logarithmic chart with the same prior. For
`p>=0`, `epsilon>0`, let `C0=4194304+64*exp(2)` and

```
chartThreshold(p,epsilon) = max(fixedChartThreshold(p,epsilon/2),
  (66*p)^2, (4*14155776*p/epsilon)^2, 4*(224*p^2+C0)/epsilon).
```

At beta above this floor and `4<=delta<=8`, if cutoff, twice the first
radius, exterior and next logs are at most `p/sqrt(beta)`, the genuine
normalized Hessian is at least
`Schur(V0,velocity)+delta*beta*norm(Q_V A)^2-epsilon*beta*mass(A)`.
All inherited Chart premises and primitive half-cutoff conditions remain.
The kernel normalizer and Haar Jacobian are exact.

`generatedQuadratic_chart_change` bounds the velocity correction by
`32*r*mass(A)`. The curved theorem keeps the covariant row minimum and
the debit `beta*(epsilon+32*p/sqrt(beta)+curvatureDebit(R.p/sqrt(beta)))`;
the inherited curvature parameter `R.p` is independent of `p`.
For flat retained fields and
`beta>=max(chartThreshold(p,gamma),(32*p/gamma)^2)`,
`normalized_flat_chart_reserve` gives `2*gamma*beta*mass(A)` at every
stated next logarithm and in every tangent direction, uniformly in volume
and flat holonomy.

[WilsonCurvedReserve.lean](WilsonCurvedReserve.lean) extends this
fixed-prior reserve to small curved retained backgrounds. Let
`C=max(1,curvatureUpper)`, `q=1/(4460594*C)`, `k=kineticRate(4)`,
`w=min(WilsonAveragedCurl.curvatureWindow,k/1056)` and `lambda=q*k/2`.
Comparing each reference trial with the actual row cost and taking its
minimum gives `q*fieldEnergy<=2*generatedQuadratic(n,0,4,V,A)`.
For curvature at most `w`, that generated form plus the next block
penalty has gap `lambda`. The root comparison includes all signed
contacts, with total debit `528*theta*mass(A)`.

With `D=19968/centerGap^2+32`, set

```
thermalThreshold(p) = max(chartThreshold(p,lambda/4),
  (p/w)^2, (4*D*p/lambda)^2).
```

At beta above this floor, `normalized_curved_chart_reserve` gives
`lambda*beta*mass(A)/2` throughout the stated next logarithmic chart.
It requires all inherited Chart hypotheses, `R.p<=p`, retained curvature
at most `p/sqrt(beta)`, `4<=delta<=8`, and the preceding thermal bounds
on cutoff, twice the first radius, exterior and next logarithms.
Constants precede volume and retained fields.

[WilsonRegularHistory.lean](WilsonRegularHistory.lean) identifies the
first prior with a ratio of primitive Wilson chart partitions under the
half-cutoff conditions. Its next root law is the normalized marginal of
the coupled regular fiber, retaining both kernels and the Haar Jacobian.
The full two-step marginal density separately has an exact nested
root-Haar representation at arbitrary kernel widths. Gauge reduction
uses the full invariant prior before splitting regular and bad regions;
no invariance of each restricted component is assumed.

[WilsonCurrentSources.lean](WilsonCurrentSources.lean) re-derives a fresh
physical-source estimate from that regular generated conditional
Hamiltonian. For a selected sum `F_T` of Wilson plaquette energies of the
next input, the tilt `H_t=H-t*beta*F_T` has Hessian at least
`lambda*beta/4` for `0<=t<=lambda/38592`. With all preceding curved-chart
hypotheses and `0<2*r<=p/sqrt(beta)`, its normalized radius-r product law
satisfies `Var_t(F_P)<=192/(beta*lambda)*E_t(F_P)`. The source set and
tested set may differ. The same constant holds in any selected root
region with exterior norm at most `2*r`, retaining boundary plaquettes.
Probability, positive normalization and the sourced prior-times-kernel
identity are proved. The first primitive identity still requires the
first radius and exterior at most half the cutoff.

[WilsonPosteriorSpatial.lean](WilsonPosteriorSpatial.lean) proves spatial
covariance for the exact displaced-output posterior, keeping the first
region, exterior and normalized kernel fixed. All `Chart` hypotheses
remain, with output chord `delta<=g/2304`, `2*r<=1` and exterior logarithms
of norm at most one. Here `g=centerGap>0`. With
`U=upperBudget+g/4`, `u=1/(4096*(3+8*U/g)^12)` and `eta=u/64`, unit mean
marks have variance at most `144/(beta*g)`; their `alpha*beta`-scaled
covariance is at most `(9216*beta/g)*exp(u/2)*exp(-2*eta*distance)`.
Local doubled-chart tensorization applies directly to the posterior.

[WilsonOutputSpatial.lean](WilsonOutputSpatial.lean) identifies the mixed
Hessian of the actual negative log output ratio with the expected direct
contact minus posterior score covariance. For output logarithms of norm
at most one, the contact vanishes off the diagonal and costs at most
`24*beta` on it. Every spatial row, with independent unit row and column
directions, is bounded by
`beta*(24+(9216/g)*exp(u/2)*exponentialVolumeBound 4 eta)`.
Constants precede volume, region, exterior and frames. This is a regular
prior locality estimate, including coincident and nearby links; it is
not a contraction or a full-Haar source bound.

[WilsonCurrentForces.lean](WilsonCurrentForces.lean) bounds the actual
posterior force, retaining the first region and exterior. At the next
reference lift, the normalized kernel and logarithmic Haar terms have
zero force. Root insertion preserves the counting l1 norm. With the
first radius and exterior bounded by `r1<=1`, retained curvature at most
`theta>=0`, and `s,t>=0`, the actual source potential obeys
`|DH_t(0)[A]|<=beta*(48*r1+18*t*theta)*sum_i norm(A_i)`.

[WilsonCurrentMinima.lean](WilsonCurrentMinima.lean) controls constrained
minima on one unchanged compact product chart. All preceding
curved-reserve hypotheses remain, with `0<=r<=p/sqrt(beta)` and
`s=delta*beta`, `4<=delta<=8`. Write `m(t)=min(H-t*beta*F_T)` and let `b_t`
be any minimizing field. For any real `t` and `0<=u<=lambda/38592`,

```
0 <= m(t)-m(u)-(u-t)*beta*F_T(b_t)
  <= (96*beta/lambda)*(u-t)^2*F_T(b_t).
```

At `t=0`, the complete minimum drop lies between `u*beta*F_T(b_0)` and
`403/402` times that value. This is one source insertion, not a factor
iterated over scales. If instead `t` is in the same interval and `u` is
arbitrary, `mass(b_u-b_t)<=1536/lambda^2*(u-t)^2*card(T)`.
Minima exist and need not be interior. Constants precede volume, retained
fields and source sets; the initial physical source value is not discarded.

[WilsonIntegerComplement.lean](WilsonIntegerComplement.lean) retains the
positive complementary Fourier factor on full integer paths. Its four
principal filters sum to `(1024-wilsonReserve)I`, including all torus windings. If
`rho=factorDecayRate/16` and `B=coefficientBudget`, the actual integer
quadratic reference is bounded by
`(1024+24*theta*B^2/rho^2)*fieldEnergy`. For
`theta<=rho^2/(24*B^2)` the coefficient is 1025, uniformly in reference
index and volume, with no minimum-side or trivial-holonomy assumption.

[WilsonComplementaryReserve.lean](WilsonComplementaryReserve.lean) uses this
comparison in the actual next conditional law: `q_plus=1/(4460594*1025)` and
`lambda_plus=q_plus*kineticRate(4)/2`. Its window is the minimum of the preceding
curved window and the complementary window. All inherited Chart,
reference-lift, exterior, thermal and kernel-strength hypotheses remain;
the Hessian reserve is `beta*lambda_plus/2` for the specified first regular prior.

[WilsonCurrentReferenceSources.lean](WilsonCurrentReferenceSources.lean)
proves `lambda_plus>=4e-16` and the unchanged frozen source debit
`sigma_E*referenceHessianBudget<=2e-17<=lambda_plus/16`. With
`qs=lambda_plus/(4*sourceCountingBudget)`, the actual normalized product-ball
law satisfies
`E exp(sigma_E*beta*E_T) <= exp(sigma_E*exp(2*sigma_E/qs)*(6*card(T)/qs+beta*norm(E C_T)^2/2))`.
The radius obeys `0<r` and `2*r<=p/sqrt(beta)`, and the source reference
index is arbitrary. This index does not count nonlinear iterations.
The following local-moment estimate makes the mean cost explicit;
full-Haar payment and connected bad interfaces remain open.

[CompactGibbsForcing.lean](../../ProbabilityTheory/CompactGibbsForcing.lean)
proves local second moments with a nonzero reference force on product balls.
Inward compression retains the boundary sign; the reference need not be
stationary and no interior minimum is assumed.
[WilsonCurrentMoments.lean](WilsonCurrentMoments.lean) applies this to the
actual next conditional law. Put `lambda=lambda_plus`,
`rho=min(eta/2,eta*lambda/(4*K))`, `W=49*exponentialVolumeBound 4 (2*rho)`,
`f_i=norm(D H(0) composed with single_i)` and
`L_o=sum_i exp(-2*rho*dist(o,i))*f_i^2`. Then
`E norm(B_o)^2 <= 24*W/(beta*lambda)+16*L_o/(beta^2*lambda^2)`.
The exact prior, both normalized kernels and Haar contacts remain in `H`.

[WilsonReferenceMomentCost.lean](WilsonReferenceMomentCost.lean) retains
the ordered connector supports in a positive linear `coordinateCost`.
It proves `E_T(B)<=2*E_T(0)+2*coordinateCost(norm(B_i)^2)` and
`coordinateCost(const a)<=A*a*card(T)` for `a>=0`, with
`A=144*wilsonReserve*33+9*pairResponseBudget 3`. The argument uses Taylor
estimates at opposite coordinates and source positivity, without assuming
inversion symmetry. Thus `reference_source_with_retained_cost` gives
`E exp(sigma_E*beta*E_T) <= exp(sigma_E*exp(2*sigma_E/qs)*(Hth*card(T)+Rret_T))`,
where `Hth=48*W*A/lambda` and
`Rret_T=2*beta*E_T(0)+32/(beta*lambda^2)*coordinateCost(L)`.
All earlier first-prior, reference-lift, regularity, exterior and thermal
hypotheses remain, with `0<r`, `2*r<=p/sqrt(beta)` and
`r<=centerGap/2304`. Constants precede volume, coupling and retained data.
The source index is still not nonlinear history depth. The retained cost
is unpaid: the radius-only force bound leaves `beta*r1^2`, hence `p^2`
on a thermal chart. This cannot give the frozen constant preceding the
starting coupling. No source bound is transported through kernels.

[CompactGibbsMinima.lean](../../ProbabilityTheory/CompactGibbsMinima.lean)
centers the product-ball moment at any actual constrained minimum, including
a boundary minimum. Weighted inward first-order optimality removes the
reference-force term without assuming a zero gradient.
[WilsonCurrentMinimumSources.lean](WilsonCurrentMinimumSources.lean) proves
`E norm(B_o-b_o)^2 <= 12*W/(beta*lambda)` under the same current-law hypotheses.
Its `exists_current_center_sources` chooses one unsourced minimum before
all reference indices and source sets, and proves
`E exp(sigma_E*beta*E_T) <= exp(sigma_E*exp(2*sigma_E/qs)*(24*W*A/lambda*card(T)+2*beta*E_T(b)))`.
The actual minimum source cost remains unpaid. This removes the force-square
cost; it does not prove the sharper entropy bound after subtracting the
exact source-dependent minimum shift once, or full-Haar reconstruction.

`CompactGibbsMinima.BoundarySource` gives an exact hard-boundary calibration:
`H=(x+p)^2+(x-(1-tau)*p)^2`, `F=(x+p)^2` on `[0,2p]`, `0<tau<=1`.
Every `H-t*F`, `0<=t<=tau`, has curvature at least two and is minimized at zero;
`0<=F<=H` and `(F')^2=4F`. Nevertheless, after the exact minimum shift
`tau*p^2`, the normalized source ratio is at least `2*tau*p*exp(-2)`.
`no_uniform_source_entropy` rules out a bound independent of `p`.
The source removes the outward normal force at the boundary. This is a
compact scalar calibration, not a Wilson counterexample. The following
fixed-margin theorem addresses this boundary issue for the specified
regular conditional; normalized entropy and sector comparison remain open.

[WilsonCurrentChartMargin.lean](WilsonCurrentChartMargin.lean) proves a
fixed chart margin for the actual next regular conditional and its
reference-source tilts. Let `C=max(1,T_old(1)+T_new(1))` and
`r0=min(centerGap/4608,1/(4*sqrt(C)))>0`. Both old thermal thresholds
satisfy `T(p)<=T(1)*(1+p^2)`. The auxiliary `p'=2*r0*sqrt(beta)` certifies
this radius without changing the prior, kernel, first region or cutoff.
For `rho=min(currentMomentRate,primitiveCenterRate,factorDecayRate/256)`,
`W=49*exponentialVolumeBound 4 (2*rho)`, and the complementary `lambda`,
set `Cs=16*(48+sourceRate*referenceForceBudget)*sqrt(W)/lambda`,
`Cc=max(1,max(oldCenterConstant,Cs))`, `theta0=r0/(4*Cc)` and
`B(p)=max(2*C,(p/theta0)^2)`. At `beta>=B(p)`, the original thermal
hypotheses imply that every sourced minimum satisfies
`norm(b)<=Cs*p/sqrt(beta)<=r0/4` and is stationary, uniformly in volume,
reference index and selected source, for every `0<=t<=sourceRate`.
`source_coordinate_moment` proves `E|B_o-b_o|^2<=48*W/(beta*lambda)`
under the explicitly normalized tilted law. The unsourced center is
chosen before all sources; sourced centers may depend on them.
`WilsonCurrentMoments.weighted_hessian_at_rate` reuses the existing
coercivity argument for any smaller spatial rate, preserving its old API.
Primitive first-integral agreement retains its half-cutoff hypotheses.
The exact minimum-shift entropy, classical cost, full-Haar interfaces and
arbitrary-history preservation remain open.

[WilsonFlatCurrentSources.lean](WilsonFlatCurrentSources.lean) proves a
fresh normalized source bound on the fixed next chart at every flat
retained field, including nontrivial holonomy. The first input chart has
zero frozen fine exterior, radius at most half its cutoff, and retained
field referenceLift(V). Both kernel width ratios are in [4,8]. The actual
prior, normalized kernels and Haar density remain.

Set `K(p)=144*p^2+48*comparisonConstant*localThirdBudget*p^4`,
`M=sourceWeightMass*(24/lambda+16/lambda^2)`, and
`Bflat(p)=max(couplingThreshold(p),K(p)^2)`. For p>=0, R.p<=p,
beta>=Bflat(p), cutoff<=p/sqrt(beta) and the preceding half-cutoff/flat
hypotheses, on the fixed radius-r0 actual current law:

```
E norm(B_o)^2 <= M/beta
E E(j,T) <= 2*anchorBudget*M*card(T)/beta
E exp(sourceRate*beta*E(j,T)) <= exp(Hflat*card(T))
Hflat=2*sourceRate*exp(2*sourceRate/sourceKineticRate)*anchorBudget*M
```

M, Hflat and the positive source rate precede coupling, p, volume,
flat backgrounds, region and sources. The reference index j is not
nonlinear history depth. The proof compares the actual normalized score
mean to its full conditioned quadratic linear mean, with error <=K(p).
That comparison itself permits nonflat fields and admissible nonzero
exteriors. For the flat zero-exterior corollary the quadratic law is even,
so its linear mean is zero. The actual prior's force is bounded, not set
to zero; the weighted gap pays the moments. No mean--mode estimate or
iterated source transport is used. Curved sources, nonzero exteriors,
general histories, exact nonflat minimum shifts, bad activities and
full-Haar reconstruction remain unproved.

[WilsonCurrentScore.lean](WilsonCurrentScore.lean) uses the same fixed chart,
actual generated prior and frozen reference-source interval. For the
explicit constants `Cscore=6*W/r0` and `Cinv=16*sqrt(W)/lambda`,
`normalized_score_le` bounds `abs(E DH_t[C])` by `Cscore*sum_i norm(C_i)`,
including the finite chart boundary. `source_local_inverse` solves
`D2H_t(B)[v,z]=beta*inner(u,z_o)` for any chart point `B` and `norm(u)<=1`.
It proves `norm(v_i)<=16/lambda*exp(-rho*distance(o,i))` and
`sum_i norm(v_i)<=Cinv`, with constants before coupling, volume,
background and source data. This is a deterministic Hessian inverse,
not a Gibbs covariance operator.

At a stationary center `b`, `mean_bias_with_remainder` proves
`abs(E inner(u,X_o-b_o)) <= (Cscore*Cinv+E abs(Q))/beta`, where
`Q=DH_t(X)[v]-DH_t(b)[v]-D2H_t(b)[X-b,v]` is the exact score Taylor
remainder. Its expectation is not bounded here. The earlier restricted
integral and its boundary must remain in any such estimate. A uniform
`O(1/beta)` mean bias would suffice for one local entropy argument;
direct partition comparisons remain another possible route. Full-Haar
interface payment and arbitrary-history preservation remain open.

The [thermal-prior calculation](../../../../../tools/yang-mills/thermal_prior_entropy.py)
and [recorded runs](../../../../../tools/yang-mills/thermal_prior_entropy_results.json)
separate that stronger mean-bias route from normalized entropy. A normalized
Gaussian kernel and a quadratic primitive action on a thermally truncated
fine interval give a current Hessian between `3*beta` and `4*beta`, but
mean-mode gap greater than `1/(100*sqrt(beta))`; two-precision Arb enclosures
certify the needed scalar integral signs. The expected absolute score
Taylor remainder cannot have a beta-independent bound in this model.
A critical growing-width family retains a nonzero thermal bias unless
an earlier conditional-center margin is also paid. Nevertheless the
exact minimum-centered source entropy is at most `log(4/(3-t))/2` for
`0<=t<3`, by a one-dimensional Gaussian sandwich. These are analytic and
external-certified scalar calibrations, not Lean theorems or Wilson
counterexamples. They favor direct normalized comparison over an unpaid
generic mean-bias inference.

The paper's restricted-prior calibration gives a separate analytic warning:
quadratic hidden interval integrations can retain a uniform current Hessian
gap and exponential Hessian row bounds while a single-coordinate source
releases entropy growing with the number of hidden variables, even after
the exact minimum shift. This is not a Lean theorem or a Wilson
counterexample. The intended small-remainder and earlier-sector
normalization estimates remain additional obligations.

[WilsonCurrentSpatial.lean](WilsonCurrentSpatial.lean) assembles the actual
next conditional Hessian: exact root insertion of the generated prior,
normalized averaged kernel and logarithmic Haar correction. Let
`P=24+(9216/g)*exp(u/2)`,
`E=P+2*(sharpHessianUpper+9648)*exp(8*eta)` and
`K=49*E*exponentialVolumeBound 4 eta`. Every Hessian block is at most
`beta*E*exp(-2*eta*distance)*norm(a)*norm(b)`, and the weighted row is
at most `beta*K`, with the existing root-origin distance. The row theorem
retains all first-chart hypotheses and the reference lift, requires
`0<=r<=min(1/66,g/2304)`, twice the first radius at most one, and exterior
norms at most one.

The reusable [ExponentialHessianLocalization.lean](../../ProbabilityTheory/ExponentialHessianLocalization.lean)
controls exponential localization without a finite-range assumption.
With `rho=min(eta/2,eta*lambda/(4*K))`, the curved reserve gives weighted
coercivity `beta*lambda/4`. Under all its thermal assumptions and
`r<=p/sqrt(beta)`, any constrained minimum satisfies `norm(b_i)<=C*r1`,
where `C=(192/lambda)*sqrt(49*exponentialVolumeBound 4 (2*rho))` and the
first radius and exterior are at most `r1<=1`. Inward feasible variations
retain the boundary constraint. The physical source at that minimum is
at most `(p/sqrt(beta)+4*C*r1)^2*card(T)/2`; the complete minimum drop
is bounded by `403/804*t*beta*(p/sqrt(beta)+4*C*r1)^2*card(T)` on the
fresh source interval. Constants precede volume and retained data.
The stronger fixed-chart threshold above supplies `C*r1<r` for this
specified prior. No radius enlargement by `C` is justified at subsequent
scales. When that inequality fails, the
ambient radius bound may be stronger. On the thermal chart itself,
`beta*F_T<=25*p^2*card(T)/2` already follows from the plaquette bound.
This is the physical plaquette source, not the frozen source with its
matched nonlocal reference and winding terms. Its comparison dictionary
and normalized full-Haar interfaces remain to be paid.

These bounds do not cover a bad exterior or arbitrary generated priors.
The quadratic `q` is not a local nonlinear source bound. Full-Haar source
means, normalized local chart changes and connected
bad/interface payments remain open. The regular-chart minimum bound
does not establish inductive chart containment. No repeated-scale
reserve or additive coupling shift is concluded.

[WilsonStarActivity.lean](WilsonStarActivity.lean) proves a fresh source and
boundary-response estimate for any nonempty finite collection of original
Wilson staples. For `E(v)=sum potential(q_i*v^{-1})` and the fixed flat-star
partition `Zflat=exp(-beta*m)*Z(beta*m,1)`,
`energy_exp_moment` bounds `integral exp(t*beta*E)*exp(-beta*E)/Zflat`
by `exp(16*t)` for `beta>=0` and `0<=t<=1/2`. Jensen and Haar invariance
cover every staple configuration, including zero mean. The ordered
plaquette `v*A*B^{-1}*C^{-1}` uses `q=C*B*A^{-1}`; no factors commute.

The bad insertion is `1-cutoff(E/delta-1)`, a cutoff in total incident
energy, distinct from the earlier product of six plaquette cutoffs.
Its value is at most `exp(8-beta*delta/2)`. With `delta>0` and
`beta*delta>=1`, `boundary_second_tail` bounds the true second derivative
along independent fixed unit-frame staple rotations by
`60000000*beta*sum c_i^2*exp(8-beta*delta/4)`.
`integral_second_tail` bounds the absolute derivative before integration;
all direct action and cutoff contacts remain. At `delta=p^2/beta`,
`beta>0` and `p^2>=1`, division by beta removes the temperature factor.
`source_boundary_second_tail` keeps `exp(rho*beta*E)` inside the integral
and its exact flat-partition ratio, giving
`60000000*(1-rho)*beta*sum c_i^2*exp(16*rho+8-(1-rho)*beta*delta/4)`
for `0<=rho<=1/2` and `(1-rho)*beta*delta>=1`.

`conditional_activity` retains the boundary partition factor when the
insertion is written as a conditional expectation. No lower bound on that
boundary-dependent partition is assumed or used. These are single-star Haar estimates,
not generated-region estimates or arbitrary ordered fourth responses.
The actual generated interaction, jet Lipschitz hypotheses for the
Gaussian pair estimate, connected reconstruction and signed reserve
remain open.

[WilsonStarSource.lean](WilsonStarSource.lean) treats selected sources under
the actual normalized full-Haar Wilson star law. For `0<=a_i<=1`, set
`F=sum a_i*potential(q_i*v^{-1})`, `Q_t=sum (1-t*a_i)*quaternion(q_i)`,
`m_t=m-t*sum a_i-norm(Q_t)` and `Z_t=integral exp(-beta*(E-t*F))`.
`exists_minimum` proves that `m_t` is the attained minimum, including
`Q_t=0`. `log_partition_ratio` gives
`log(Z_t/Z_0)-beta*(m_0-m_t)<=16*epsilon` if `beta>=0`,
`0<=epsilon<=1/2` and `norm(Q_t)>=(1-epsilon)*norm(Q_0)`.

A common filling with every incident plaquette potential at most `1/2`
gives `log_partition_ratio_regular` with bound `32*t` for `0<=t<=1/4`.
This compatible-filling premise is separate from regularity of wholly
retained boundary plaquettes. `minimum_drop_le` retains the actual cost
`m_0-m_t<=t*m_0`; `log_source_le_frustration` bounds the unshifted
log source by `beta*t*(m-norm(Q_0))+32*t`. Constants precede temperature,
staple count, weights and boundary fields. `freeEnergy_split` keeps the
exact generated interaction `beta*m_t-log(radialPartition(beta*norm(Q_t)))`.
The ordered-plaquette dictionary and actual normalized expectation are
proved explicitly. This original single-star result does not supply the
coupled generated-prior description or connected-region normalizers.

[WilsonStarBoundary.lean](WilsonStarBoundary.lean) separates conditional
and flat-reference normalization for the fixed plaquette cutoff. For each
`0<theta<=1`, one six-staple family has all staple chords at most `theta`
and works for every `beta>=0`: the conditional union cutoff expectation is
at least `1/20`, whereas its flat-reference integral is at most
`exp(8-2*beta*theta^2/9)`. `badPair_partition_factor` retains the exact
boundary partition ratio relating them. The proof uses pointwise staple
separation and the true minimum of the Wilson action. The independent
side-eight lattice diagnostic and full-Haar quadrature are computational
evidence, not a Lean lattice-realization theorem. This excludes dropping
boundary frustration when paying bad insertions; connected regional
estimates retaining that cost remain open.

[WilsonBoundaryForcing.lean](WilsonBoundaryForcing.lean) proves a literal
four-dimensional lattice version for actual generated conditionals. For
each `0<theta<=1`, a side-six exterior is chosen before all couplings,
finite Wilson-prefix depths, retained fields and complete-source parameters.
Every plaquette not touching the varying link is theta-regular. The two
opposite physical (0,1) plaquettes force their union cutoff to be at least
1/20 for every integrated link, under every positive actual generated fiber
weight. The actual group-cost minimum is also bad. This rules out a uniform
positive physical bad barrier above that minimum on this boundary class.
It does not assert theta/2 regularity of the boundary. The union is not
a product of two cell bad masks; a whole connected bad region can integrate
more variables than this one-link fiber.

The actual prefix, all constant-width kernels and the entire source stay
in `generatedSlice`. A reference-normalized price exp(-P) necessarily costs
`log Z_ref-log Z_actual >= P-log(20)`. The frozen completed-reference
activity convention retains this ratio; its quantitative payment and the
connected C4 interface estimate remain open. The theorem excludes dropping
that price, rather than the frozen convention or the Yang--Mills route.

[MaxwellCellBoundary.lean](MaxwellCellBoundary.lean) completes the corresponding
Gaussian regional test. For every theta>0, a side-six tree-gauge field is the
unique rooted conditional minimum when all six independent links in the
central plaquette patch are integrated. Its (0,1) curvature is 9*theta/8;
all plaquettes based elsewhere and every sixteen-path block mismatch are
at most 15*theta/32. The exact cost is curl energy plus four times block
mass, the s=4*beta Wilson/kernel quadratic calibration. Regional completion
and the positive remainder are proved for arbitrary regions. The sparse
integer field and stationarity are checked in
[MaxwellCellBoundaryData.lean](MaxwellCellBoundaryData.lean).

This excludes a zero-collar minimum-relative barrier on this boundary class.
It does not test the whole connected construction with a good collar.
The independent [rational checker](../../../../../tools/yang-mills/maxwell_cell_boundary.py)
lets 784 roots in a one-step collar relax on that same finite torus. For
outside-cell curvatures and all kernel mismatches bounded by 15/32, a
verified integer dual residual gives central curvature at most
16565673224930235/36028797018963968 < 0.45980 < 1/2. The checker uses the
existing rooted mass bound 40960 to pay its residual and runs without an
optimizer. This finite collar calculation is external to Lean; neither a
volume-uniform nor a nonlinear generated-law estimate is claimed.

[WilsonStarInteraction.lean](WilsonStarInteraction.lean) extracts the pair
interaction of that same full-Haar integral. For `m>0`,
`r=norm(sum q_i)/m`, `delta=1-r`, and
`P=sum_ij potential(q_j*q_i^{-1})/(2m)=m*(1-r^2)/2`, its actual generated
log weight is `G=-log(Z_q/Z_flat)`. The coefficient
`beta_eff=beta*radialMean(beta*m,1)` satisfies `0<=beta_eff<=beta`,
`beta_eff>=beta-8/m` for `beta>=0`, and, for `beta>0`,
`abs(beta_eff-beta+3/(2m))<=64/(beta*m^2)`.

`extracted_remainder` gives
`abs(G-beta_eff*P)<=(beta*m/2+208)*delta^2` for `beta>=0`, `r>=1/2`.
If a common filling has every incident potential at most `p^2/(2*beta)`,
with `beta>0` and `p^2<=beta`, `extracted_remainder_thermal` bounds this by
`m*p^4/(8*beta)+52*p^4/beta^2`. The exact flat normalization and
common-endpoint gauge invariance are proved. One tilted staple
`axis_0(pi/3)` among six has `P=5/12` and positive interaction for
`beta>8/3`. This is a finite-star example, without a lattice-realization
claim. The six-staple coefficient differs from `beta-1/4` by at most
`16/(9*beta)`; it is not identified with the averaged-block running coupling.
These are value bounds, not spatial derivative bounds. Coupled generated
normalizers and comparison with the kinetic/winding reference remain open.

[WilsonAveragedPairActivity.lean](WilsonAveragedPairActivity.lean) retains the
normalized averaged SU2 kernel in a coupled full-Haar two-variable insertion.
For its explicit eleven-factor energy and sixteen-path mean, `sourced_bad_integral`
bounds the source-weighted bad mass divided by the full flat regional partition
by `exp(72-beta*delta/2-3*beta*potential(r)/4)`, for `beta>=0`, `t<=1/2`.
The boundary parameter is unrestricted; no lower bound on the numerator's
path-mean norm is imposed. `badCutoff_integral` uses the existing C4 cutoff;
at `theta=p/sqrt(beta)` its first witness gives `72-p^2/16` plus the retained
negative boundary cost. The product-Haar thermal factors cancel through
finite-parameter partition inequalities. This is an integrated value bound.
The [six-dimensional diagnostic](../../../../../tools/yang-mills/averaged_regional_source.py)
checks the proposed side-eight lattice dictionary numerically, not in Lean.
The flat regional reference differs from the frozen nonlinear kinetic reference;
generated-prior comparison and connected activities remain unproved.

[WilsonKineticWindingEnergy.lean](WilsonKineticWindingEnergy.lean) proves
`lambda*S_W <= integerEnergy(j,univ,U) <= (lambda+2*coefficientBudget^2)*S_W`
for every reference depth, volume and arbitrary SU2 field. The exact identity
with the short-connector energy plus the winding correction is retained.
This global value estimate uses counting L2 and absolute Fourier summability.

[WilsonRegionalNormalization.lean](WilsonRegionalNormalization.lean) retains
the normalized averaged kernel with `4*beta<=s<=8*beta`, `beta>0`.
Write `C=energyUpper+integerEnergyUpper+1`, `a=lambda/65544`, `b=512*C+2`
and `h=8*log(4*b/a)`. For flat retained fields, reference exterior coordinates,
and any finite integrated coordinate set `S`, `regional_bad_source` bounds
`integral exp(t*beta*F)*B*W / integral W` by
`exp(h*card(S)-beta*a*delta/4)`, when `t<=1/2`, `0<=F<=E`, `0<=B<=1`
and `B` vanishes below coordinate potential `delta`. The energy comparison
is `lambda*S_W<=E<=C*S_W`. The denominator is the unchanged coupled reference
integral. Complete winding references satisfy this at every depth.
Exact full-Haar conditional versions cover the original Wilson action and
both reference energies, including all flat retained holonomies. Entropy
counts all integrated coordinates; general regular exteriors, generated-prior
comparison and differentiated connected activities remain open.

[MaxwellRootChartCalibration.lean](MaxwellRootChartCalibration.lean) separates
physical regularity from a rooted coordinate half-chart. For the complete
four-dimensional alpha4 Maxwell conditional, an explicit coarse side3 /
fine side6 field is the unique rooted quadratic minimizer. Its coarse curl
is at most1, fine curl at most2/11, and one root displacement from the
odd-link lift is -12/11. `regular_minimum_outside_half_chart` scales the
construction to every positive theta. Periodic curl/block adjoint identities
and the rooted conditional gap prove minimality and uniqueness; integer
stencils are checked by the Lean kernel. This example does not impose a
kernel-deviation cutoff.

The separate exact `averaged_root_chart.py` certificate uses sides12/24
and retains all16parities and64cell links. Its fine curvature47/194 and
mean-kernel mismatch36/97 are both below1/2, while its root displacement
is159/194. It is external exact arithmetic, independent of the Lean proof.
A nonlinear physical-sector comparison must retain its actual center,
minimum shift, boundary terms and regional normalizers. These quadratic
calibrations do not prove a Haar estimate or a generated-law reserve.

[CompactGibbsPolynomialMoments.lean](../../ProbabilityTheory/CompactGibbsPolynomialMoments.lean)
proves local polynomial moments under the original normalized product-ball
Gibbs law. A constrained minimum may lie on the boundary. For weighted
square T and D=blockDimension*sum(s_i^2), weighted coercivity kappa gives
E(1+kappa*T)^k <= product(a<k)(D+2*a+1). Coordinate even moments have the
same numerator divided by kappa^k when s_o=1. The marked inward score
keeps the boundary sign and original partition function.

[WilsonThermalRemainders.lean](WilsonThermalRemainders.lean) applies this
to the primitive Wilson normalized-kernel/log-Haar conditional on its
fixed calibratedRadius chart. With W=centerWeightMass, g=centerGap and
M_k=product(a<k)(3*W+2*a+1)*(2/g)^k, centered coordinate moments are at
most M_k/beta^k. For beta>=centerThreshold(p), p>=0, 4<=alpha<=8 and
retained curvature chords <=p/sqrt(beta), each actual local factor has
Taylor remainder R_f with

```
E R_f^2 <= C_R*(1+p)^6/beta
sqrt(E R_f^2) <= sqrt(C_R)*(1+p)^3/sqrt(beta)
C_R = 33*localThirdBudget^2*64*(M_3+centerConstant^6).
```

All constants precede volume, retained background and factor position.
The factor decomposition keeps its constant, linear and quadratic jets;
square-integrability is proved. The separate sourced current theorem
uses the specified first regular Wilson prior, both normalized kernels,
fixed enclosing chart, original first region/cutoff/exterior and actual
reference-source tilt. Its moments have numerator
product(a<k)(3*sourceWeightMass+2*a+1)*(16/conditionalRate)^k.
The reference index is not nonlinear integration depth. Local moments do
not pay regional normalizers, source minimum shifts, full-Haar bad
interfaces or arbitrary-history preservation.

[WilsonRegularThermalComparison.lean](WilsonRegularThermalComparison.lean)
proves a normalized local Taylor-source comparison on a fixed chart.
All existing profiles with remainder coefficients in [-1,1] retain a
weighted gap beta*centerGap/4 and the primitive first jet at zero.
Thermally bounded frozen exteriors contribute an explicit finite-range
force cost. Every constrained regional minimum is localized without
assuming it is interior. Even moments give remainder variance at most
`remainderCoefficient*(1+p)^6/beta`, uniformly along the full source
rectangle. Spatial covariance sums it without a volume factor; exact
covariance integration retains both normalizers and every induced mean.

`fixed_primitive_source_comparison` fixes completionRadius as cutoff and
completionRadius/2 as integration radius before volume and coupling.
For beta>=fixedThreshold(p), p>=0, 4<=alpha<=8, retained plaquette chords
and frozen exterior coordinates <=p/sqrt(beta), any region and selected
factor set I satisfy

```
|log E_primitive exp(actualPatch I) - log E_quadratic exp(actualPatch I)|
  <= comparisonCoefficient*(1+p)^6*card(I)/beta.
fixedThreshold(p) = max(1,thermalThreshold(4,p),(2*p/completionRadius)^2).
```

The endpoint is the actual primitive Wilson conditional with its
normalized kernel and Haar density. The full quadratic reference keeps
all lower jets and its nonzero mean. Root patches cost at most 68 factors
per root. Shared norm-moment helpers are consolidated in the probability
leaf; earlier theorem statements remain unchanged. This estimate uses Taylor-remainder sources; the physical-source
extension follows below. Exact classical minimum-shift entropy, later
generated priors, differentiated bad interfaces and full-Haar
reconstruction remain separate. The signed reserve remains open.

[WilsonRegularPhysicalSources.lean](WilsonRegularPhysicalSources.lean)
completes the actual selected primitive Wilson plaquette source while
retaining its full first jet and all normalized kernel/Haar terms.
For every regular remainder profile in [-1,1] and every physical tilt
in the explicit positive interval [0,sourceRate], counting coercivity
is beta*centerGap/4 and spatially weighted coercivity is
beta*centerGap/8. Thermally bounded frozen exteriors are included.
Every constrained sourced minimum is localized; local moments of all
even orders have explicit order dependence. Actual physical-score
variance is bounded by `energyVarianceCoefficient*(1+p)^2*card(T)`;
the tested set and inserted source set may differ.

[WilsonRegularPhysicalComparison.lean](WilsonRegularPhysicalComparison.lean)
uses those proved bounds to sum spatial covariance and integrate the
exact normalized source rectangle. A second interpolation retains the
physical source's changed quadratic form. For the fixed cutoff
completionRadius, integration radius completionRadius/2 and
beta>=WilsonRegularThermalComparison.fixedThreshold(p),
`fixed_primitive_physical_source_comparison` proves

```
|log E_primitive exp(sigma*beta*physicalEnergy T)
 - log E_quadratic exp(sigma*quadraticSource T)|
 <= sigma*normalizationCoefficient*(1+p)^4*card(T)/sqrt(beta).
```

The source interval and coefficients precede volume, retained fields,
regions, exteriors and selected plaquettes. Retained plaquette chords
and every frozen exterior coordinate are <=p/sqrt(beta); 4<=alpha<=8.
The reference is on the same bounded chart. Its source is the full
quadratic Taylor polynomial in rooted coordinates before freezing the
exterior, with every constant and linear term retained. The exact first
free-energy derivative is reusable in
[GibbsFreeEnergyDerivative.lean](../../ProbabilityTheory/GibbsFreeEnergyDerivative.lean).
No untruncated Gaussian determinant, classical minimum-shift entropy,
complete kinetic-reference source, arbitrary generated prior, bad
interface payment or full-Haar signed reserve is supplied.

[WilsonRegularMinimumShifts.lean](WilsonRegularMinimumShifts.lean)
compares the exact moving classical source shifts and the remaining
normalized source costs for the actual primitive Wilson/kernel/Haar law.
A selected physical source has at most 33 roots per plaquette. Weighted
coercivity bounds the summed minimizer displacement by
`Cresp*abs(u-t)*p*card(T)/sqrt(beta)`, independently of volume. The cubic
remainder and exact envelope derivative then compare the actual and
quadratic classical shifts with error `sigma*Cclass*p^3*card(T)/sqrt(beta)`.
The full quadratic Taylor source, its changed Hessian and its nonzero
mean remain explicit.

`fixed_primitive_centered_source_comparison` subtracts each exact minimum
shift from its normalized log moment and proves comparison error
`sigma*Ccenter*(1+p)^4*card(T)/sqrt(beta)`. Cutoff completionRadius,
integration radius completionRadius/2 and the explicit minimumThreshold(p)
precede volume and backgrounds. The threshold places every interpolated
minimum inside radius completionRadius/8. The physical source interval is
unchanged. Retained plaquette chords and every frozen exterior coordinate
are <=p/sqrt(beta), with 4<=alpha<=8 and p>=0.

The reusable weighted-force response and minimum-value calculus are in
[LocalizedMinimumResponse.lean](../../Analysis/LocalizedMinimumResponse.lean).
Continuity of minimizing fields is proved without differentiating them;
its finite-volume continuity constant does not enter the final estimates.
The comparison keeps the same bounded quadratic chart. The following
result bounds its absolute centered entropy. The complete kinetic/winding source at
its prescribed rate, later generated priors, bad interfaces and full-Haar
reconstruction remain open.

[WilsonRegularEntropy.lean](WilsonRegularEntropy.lean) proves an absolute
centered source bound for the actual primitive Wilson/kernel/Haar law on
the same fixed regular chart. The quadratic boundary score is the Hessian
applied to its mean displacement; weighted coercivity gives each mean
bias <=Cmean/(beta*r), with no site-count factor. Local physical-source
forces, the Hessian bound144, <=33 roots per plaquette and the local second
moment M1/beta give

```
hQuad = 33*sourceForceCoefficient*Cmean + 2376*M1
hEnt = hQuad + 1
Bent(p) = max(minimumThreshold(p), (Ccenter*(1+p)^4)^2)
```

For p>=0, beta>=Bent(p), 4<=alpha<=8, all volumes, retained fields with
plaquette chords<=p/sqrt(beta), all regions S, all exteriors with
coordinate norm<=p/sqrt(beta) outside S, all selected T and
0<=sigma<=WilsonRegularPhysicalSources.sourceRate,
`fixed_primitive_log_entropy` proves

```
abs(log E_primitive exp(sigma*beta*F_T) - exactMinimumShift)
  <= sigma*hEnt*card(T)
```

Here F_T is the actual fine Wilson plaquette energy, r=completionRadius/2,
and exactMinimumShift=min_closedChart(H)-min_closedChart(H-sigma*beta*F_T).
The fixed coefficient hEnt is independent of p, coupling and volume. Every
Taylor lower jet, source-induced mean and both normalizers remain explicit.
The reusable bounded quadratic mean and entropy calculus is in
[CompactQuadraticEntropy.lean](../../ProbabilityTheory/CompactQuadraticEntropy.lean).
The boundary score is bounded, not assumed zero. This regional theorem
still requires its interior-center and thermally bounded exterior
hypotheses. The complete kinetic/winding source at its frozen rate,
classical reference matching, generated histories and full-Haar bad-region
interfaces are separate obligations; no signed reserve is inferred.

[WilsonConditionalWinding.lean](WilsonConditionalWinding.lean) extends
rooted responses to the complete positive integer-path source. Positive
finite cutoffs and every finite derivative converge on the unit rooted
chart. Coefficient decay pays all path costs; translation incidence
prevents a volume factor. The complete Hessian keeps the existing budget.

[WilsonConditionalWindingSource.lean](WilsonConditionalWindingSource.lean)
proves counting and spatial coercivity for the actual primitive
Wilson/kernel/Haar Hamiltonian tilted by the full source. For p>=0,
beta>=max(1,thermalThreshold(4,p)), 4<=alpha<=8, retained plaquette
chords<=p/sqrt(beta), all reference indices j, source sets T and
0<=t<=WilsonKineticResponse.sourceRate, the fixed calibrated chart has
counting reserve 3*beta*centerGap/4 and weighted reserve beta*centerGap/4.
Both sourceRate and frozenSpatialRate are unchanged. Its exact chart
partition is positive and its tilted law is a probability measure. Here
j labels the reference inserted into a primitive prior; it does not make
that prior the generated density W_j. The actual sourced center lies in
the half-chart above sourceCenterThreshold(p), and selected second moments
and the compact-boundary score have constants at the frozen spatial rate.

[WilsonConditionalWindingEntropy.lean](WilsonConditionalWindingEntropy.lean)
proves the complete source's signed mean bias and centered normalized
entropy. Finite positive cutoffs are estimated under one fixed, fully
sourced chart law; Fatou proves integrability and preserves common L1
Taylor bounds. The integrated cubic remainder pays the fifth connector
moment. Constants precede p, beta, volume, reference index, background
and independent source/test sets. Above the explicit p-dependent
threshold, `abs(log Z_t-log Z_0-[m_0-m_t]) <= t*Cvalue*card(T)` throughout
the unchanged source interval. The exact minimum shift is retained.
WeightedMeanResponse supplies a shared bilinear argument for this mean,
the older short-reference mean and the quadratic mean. Matching the
minimum interaction, arbitrary generated-prior preservation, connected
bad-region interfaces and the full-Haar signed reserve remain open.

[WilsonWindingHaarIncrement.lean](WilsonWindingHaarIncrement.lean)
proves complete-source first/second responses at arbitrary group backgrounds
and full-group increments, including antipodes. Supported response sums
are uniform in volume and the independent source/root sets. The exact
source baseline is retained.

[WilsonWindingRegionalPayment.lean](WilsonWindingRegionalPayment.lean)
uses the sharper unchanged-rate calibration `sigma*B2 <= 10^-9`. The
complete source costs at most one quarter of the actual local Wilson
witness cost. For retained chords<=q/sqrt(beta), beta>0, alpha in[4,8],
q>=0 and p>0, the actual full-Haar conditional with root exterior one obeys

```
E[exp(sigma*beta*(E_T(U)-E_T(referenceLift V))) * badMask_p(B)]
 <= exp(2*beta*retainedAction + H*card(S)
        + q^2*card(S)/(2*10^9) - p^2*card(B)/16),
H = 8*log(4*514*25231360) <= 208.
```

The constructed roots of the six plaquettes of B have cardinality at most
24*card(B). At every flat retained holonomy, p>=400 gives an unshifted
complete-source marked bad insertion <=exp(-p^2*card(B)/32). Constants
precede coupling, volume, reference index and selected sets. The reference
index is not integration depth. The same Haar-integration lemma is used
by the older physical-source theorem in WilsonRegionalLocalCost, whose
statement is unchanged.

A general physically regular completed background retains its selected
root-potential debit and exact local/reference partition ratio. It needs
regularity of the entire fine background, not merely boundary data.
Another comparison tempers only the positive interior/kernel cost and
preserves the full boundary action; its reference value is zero for every
retained field. Its partition ratio remains to be bounded. The nonflat
retained debit, matched completed-reference normalization, generated-prior
preservation, connected activities and their four
cutoff/interface responses remain obligations. These primitive estimates
do not prove the full signed reserve.

[WilsonWindingEnergyAllocation.lean](WilsonWindingEnergyAllocation.lean)
allocates the complete source increment on arbitrary SU(2) fields. If U=W
outside physical links S, the absolute selected-source difference is at
most the sum of a nonnegative regional load at U and at W. Each pair uses
its entire integer connector support. No regularity or root-coordinate
bound is assumed.

For disjoint S_i and arbitrary selected anchors T_i, the loads at one
common U sum to at most `C_alloc*totalAction(U)`, where
`C_alloc=4*wilsonReserve+2*pairResponseBudget(3)<=referenceHessianBudget`.
The unchanged source rate satisfies `sigma*C_alloc<=wilsonReserve/64`.
For beta>=0, source absorption retains 63/64 of the complete common-field reference
energy. Every comparison field keeps its own load. These constants precede
volume, reference index, fields and regions; the infinite pair sums are
absolutely convergent. Gauge invariance and vanishing at all flat fields
are proved. The actual regional Haar-coordinate specialization permits
arbitrary retained fields and exteriors.

This pointwise allocation does not supply the actual generated-law kinetic
comparison, a regional partition-ratio bound, connected activity responses
or the signed reserve. Its reference index is not a certified integration
depth, and different comparison fields cannot share one energy debit without
an additional compatibility estimate.

[WilsonRegionalSourceErasure.lean](WilsonRegionalSourceErasure.lean) compares
the load at an arbitrary erased patch with the original field's load and
physical link displacement. For actual rooted erasure, the latter is
exactly the selected noise potential. At the unchanged source rate,
`sourceRate*beta*sum abs(source increments)` is at most
`3*sourceRate*beta*sum original loads + 1e-9*sum local witness costs`.
Constants precede volume, reference/source indices, retained fields and
exteriors. Disjointness is needed for allocating loads, not this local inequality.

The full-Haar bad-source comparison retains half the local positive cost
and the price `exp(-beta*theta^2*card(B)/32)`. Its numerator and uncut
completed-reference denominator use the same declared variables. Remote
vacuum, complete connector load, raw source baseline and actual generated
interaction factor are explicit. The Wilson consumer permits every finite
fixed-width prefix, `s=4*betaStart`, and an arbitrary comparison coupling in
`[betaStart/2,betaStart]`; no running-coupling law is claimed. The remaining
generated-factor/load/reference ratio is unpaid. Global supporting
whole-cost bounds are not substituted for this local obligation. No fresh
current source entropy, generated-form preservation or signed reserve is
inferred.

[WilsonLocalTempering.lean](WilsonLocalTempering.lean) checks the spending
choice against the actual first Gaussian Schur form. A charged flat-Cartan
physical mode has generated/bare stiffness ratio `4/17`, nonzero curvature,
and zero next averaged block. Spending half the primitive cost makes its
comparison form negative: `-144/17` in precision-matrix conventions. This
rejects that Gaussian estimation method, without refuting the valid older
half-cost inequality or the frozen nonlinear target.

The replacement uses `delta=wilsonReserve/64`. Its full-Haar comparison
keeps `1-2*delta` of the declared local cost and the price
`exp(-delta*beta*theta^2*card(B)/8)`, with the same uncut reference denominator,
remote vacuum and exact generated factor. On the whole group the path
load plus tempering debit is at most `completedReferenceCost/16`, leaving
`15/16` of that reference value. Constants precede volume, indices and
fields. This is a reference stability budget, not a selected-cardinality
normalized entropy estimate or a nonflat Hessian comparison. Actual
normalizer/minimum matching, generated interaction control and the signed
reserve remain open.

[WilsonKernelGlobalBudget.lean](WilsonKernelGlobalBudget.lean) bounds the
actual normalized kernel correction on the whole group, including zero
path means. Convexity gives `R_s(r) <= kernelCorrection(s)*(1-r)`.
The local debit is at most `256*kernelCorrection(s)*neighborhoodAction`;
selected sums retain the neighborhoods with their overlap multiplicities.
The global debit is at most `1024*kernelCorrection(s)*WilsonAction`.
A sharper split gives `16384*WilsonAction + (2+8*log(s))*card(shortMeans)`
for `s>=1`, and each short mean forces local curvature above `1/512`.
The peak-normalized actual kernel is bounded on both sides with its
field-dependent normalizer retained. At the fixed width `s=4*betaStart`,
`betaStart>=1` and `beta>=betaStart/2`, the relative joint-cost error is at
most `(69632/sqrt(betaStart))*beta*WilsonAction`; the threshold
`max(1,(69632/epsilon)^2)` pays any positive relative value debit epsilon.
Constants precede volume and all fields. This removes a kernel chart
restriction; it does not bound the generated prior or normalized collar,
price connected activities, or establish a Hessian/iteration theorem.

[WilsonRelativeCoercivity.lean](WilsonRelativeCoercivity.lean) proves a
whole-group relative fluctuation barrier around nearby rooted centers.
For `beta>=0`, `alpha>=4` and every retained field, a center within `2^-17`
of its canonical lift gives relative primitive cost at least
`beta*2^-21*sum chord^2`, uniformly before volume and all rooted group
fluctuations. The normalized kernel includes zero relative path means.
For retained plaquette chords at most `p/sqrt(beta)`, center displacement
at most `C*p/sqrt(beta)`, `p,C>=0`, `4<=alpha<=8` and
`beta>=max(1,[2^115*(1+C)*p]^2)`, the actual cost minus its genuine first
response is at least `beta*2^-22*sum chord^2`. Group-cost stationarity
therefore certifies a global minimum over rooted fields. That statement
retains the stationarity premise; the primitive-minimum result below
supplies it at a stronger threshold. A Haar-coordinate Hamiltonian minimum
cannot be substituted. The generated prior, normalized collar ratio and
signed reserve remain open.

[WilsonPrimitiveMinimum.lean](WilsonPrimitiveMinimum.lean) constructs a
genuine localized global minimum of the primitive conditional group cost.
Its chart is exactly the existing Hamiltonian minus the separable Haar
Jacobian. The latter's weighted Hessian costs at most `64*exp(2)` times
weighted mass. Under the stated thermal/regularity premises,
`beta>=256*exp(2)/centerGap` leaves group-cost weighted gap
`beta*centerGap/4`. The center constant is twice the existing constant;
`globalMinimumThreshold(p)` is explicit, before volume and retained fields.
For `p>=0`, `beta>=globalMinimumThreshold(p)`, `4<=alpha<=8` and retained
plaquette chords at most `p/sqrt(beta)`, a center is chosen before all fine
fields `U`. The full-group cost gap is at least
`beta*2^-22*sum chord(gaugeFix(U),W)^2`. It is the unique minimizing
field after the fixed internal gauge reduction.
`exists_centered_cost_bounds` gives the two-sided bound in centered
root variables, with lower coefficient `beta*2^-21` and upper coefficient
`28*beta` against the same sum of potentials. Every actual normalized
kernel is retained, and flat retained holonomies are allowed. The minimum
value remains explicit. This does not locate arbitrary generated-law or
frozen-exterior minima, prove a half-cutoff physical curvature margin, or
pay the integrated collar/source ratio and signed reserve.

[WilsonGeneratedPeak.lean](WilsonGeneratedPeak.lean) proves a full-Haar
normalizer bound for actual generated priors by reflection and
Cauchy--Schwarz: at a regional maximum, `P(u)>=P(w)*exp(-2*s*D(u,w))`
and `Z>=P(w)*laplace(2*s)^card(S)`, where
`D(u,w)=sum_i potential(u_i*w_i^-1)`, with arbitrary positive incoming
history and exterior. The actual joint weight with the next normalized
kernel obeys the analogous lower bound at `B(s)=2^94*(s+1)` when every
mean on a factor touching `S` has norm at least `3/4` at the supplied true
joint maximum. No alignment with its retained link is required. The global
Taylor comparison allows unrestricted fluctuating means, including zero;
only a short segment around the background uses the annular derivative
bound. Earlier path-aligned APIs are wrappers around this weaker condition.
Remote fields remain unrestricted. In the fixed coupling window,
`B(s)<=2^98*beta`. A supplied global sourced cap at `kappa*beta`,
`0<kappa<=1`, then gives centered log entropy
`8*log(2^98/kappa)*card(S)`, retaining both group-cost minima and both
Haar normalizers. Every finite original Wilson prefix is instantiated.
The existing centered-source APIs retain their stated alignment and global
cap premises. No annulus at arbitrary generated-law maxima is asserted.
The sourced upper integral, actual collar averaging, retained minimum-shift
comparison, current/completed-reference partition quotient and signed reserve
remain unproved. The denominator entropy still counts every integrated root,
including any added good collar.

[WilsonWindingLocality.lean](WilsonWindingLocality.lean) needs physical
plaquette regularity only in a halo of the changed roots. The complete
source force is bounded by
`referenceForceBudget*(theta+2*exp(-4*eta*R))*sum norm(a_i)`;
all integer windings and the literal frozen eta are retained. The universal
second response gives the corresponding full-group source increment.
The radius-R halo has at most `card(S)*24*exp(1)*(16*(R+1))^4` plaquettes. The single
radius `R0=max(1,log(beta0)/(8*eta))` works for every `0<beta<=beta0`:
at theta=p/sqrt(beta), the beta-scaled source debit is at most
`(p^2+4)*card(S)/10^9`. Constants precede volume, reference index and
background. No regularity is assumed outside the halo.

`thermal_actual_source_bad_halo` instantiates this in the actual full-Haar
primitive conditional, retaining `2*beta*retainedAction`, the selected
root-displacement debit and the exact local/reference partition ratio.
These costs, source-minimum matching, preservation of generated priors and
connected activities with four interface responses remain unpaid. The
shared chord-force, support-local Wilson force and finite-cutoff Taylor
lemmas are in WilsonWindingHaarIncrement; all four older consumer statements
are unchanged. First-force localization does not give the signed reserve.

[WilsonRegionalMinimum.lean](WilsonRegionalMinimum.lean) proves a full-Haar
regional normalizer bound for the actual generated prior and next kernel.
The incoming positive prefix is arbitrary and every original kernel
normalizer remains. In rooted axial coordinates, the sum of mean changes
is at most one eighth of the fine-link chord sum. For 0<=t<=sigma,
0<=beta and 4beta<=s, the complete sourced regional weight has log modulus
at most `2*s*sum rootChordDistance`, independently of prefix depth,
retained field and arbitrary root exterior. Zero path means are allowed.

Compactness constructs its actual maxima. With the group-Haar minimum
`m_t=-log(max f_t)`, for s>=1 the exact local partitions satisfy
`abs(log Z_t-log Z_0-(m_0-m_t)) <= card(S)*(5/2+16*log(2*s))`.
`wilson_regional_source_entropy` instantiates the original Wilson family
and the literal width 4*betaStart at every prefix step. Reference index
and actual prefix depth are distinct. The minimum is not identified with
an exponential-chart minimum containing the Haar Jacobian.

This entropy grows logarithmically in betaStart and counts all integrated
coordinates; it is not the frozen uniform `H_cond*card(T)` estimate.
For seed patches with N<=24*card(B), choosing a>=0 and
`a*p0^2>=1224` before betaStart pays the loss from
`a*(p0*(1+log(betaStart))^2)^2*card(B)`. The margin 1/64 works for p0>=400.
Extra good connectors keep their own spatial/reference cost. Matching of
completed-reference interactions and partition prices, generated structural
preservation and connected C4 activities remain open. WilsonBoundaryForcing
shows that uniform rarity above every physical one-link fiber minimum
cannot replace those reference costs. The signed reserve does not follow here.

[WilsonRegionalFlux.lean](WilsonRegionalFlux.lean) checks a rectangular
Wilson energy gap from the pinned ordered loop and the periodic axial
field that supplies it. With every marked base face in the cavity action,
the actual unsourced sector mass times the exact boundary partition ratio
is at most `exp(|D|*(5/2+16*log(6*beta)) - beta*theta^2*|X|/8)`.
The paper computes the coherent boundary price and gives the sourced
four-response bound at entry. Later generated interfaces remain open.

[WilsonRegionalTempering.lean](WilsonRegionalTempering.lean) treats the
first generated Wilson law with arbitrary held output links. The actual
selected kernel costs and their normalizers give an exact tempered
partition ratio. The sector bound carries this ratio, whose second moment
is paid by the union of fine witnesses under the actual sourced exterior.
In the exact rooted two-kernel weight, the primitive collar is preserved
and strengths in `[0,t]` retain `1-t` of whole-group confinement for
`t ≤ 1`. The paper bounds the residual after the moving minimum and
aligned determinant, with four spatial held responses on the regular
class of next outputs and holds. The baseline reference match and
supported connected activities remain open.

[GaussianBlockWeakening.lean](../../ProbabilityTheory/GaussianBlockWeakening.lean)
proves that a convex mixture of partition restrictions preserves the
covariance bounds on rows inside the blocks. Subtracting these rows'
quadratic form leaves a precision floor `(1-q)/M` when their
covariance Gram is bounded by `0 < q < 1` and the covariance by `M`.
The paper uses this at the true group minimum of the uncut sourced
two-kernel law with regular retention and holds. The analytic angular
cap comparison costs `C * |I| * exp(-c * p²)` on the same fiber.
The mixed comparison for two cap sets includes overlap and spatial
decay. Both comparisons extend to the literal good-cell cutoffs
when the center chords are already below one quarter of the
physical threshold. Above the cutoff the same law can suppress
the kept physical restriction at thermal rate. The frozen
regional reference for rough and unsafe-center sectors remains open.

[ReplicaSwitchingMeasure.lean](../../ProbabilityTheory/ReplicaSwitchingMeasure.lean)
controls relative density and log charges from the two connected
masses, including when the disconnected part vanishes. The analytic
application bounds four ordered current-pin responses under the actual
sourced pair with both kernels and all rough variables integrated.
[WilsonMatchedCollar.lean](WilsonMatchedCollar.lean) checks both
squared likelihood exponents at a reference lift, the comparison
of actual first marginals through a common older law, and the
normalization algebra for any likelihood power at least one.
The paper proves a local two-sided curvature comparison for the
actual older-integrated density with an explicit exterior charge.
At flat aligned holds it gives matched fractional likelihood
moments for the completed reference and a thermal price for
physical bulk cutoffs through four ordered responses. The
[complete winding row split](WilsonMatchedRegionalNormalization.lean)
and the [reading-factor cost bounds](WilsonHistoryRegionalAllocation.lean)
give the two charges in the analytic comparison at curved holds.
The fixed six-link region can be forced after one actual Wilson
integration, even with quiet holds and the correct reference Hessian.
The interval certificate verifies the generated quadratic minimum,
and the manuscript transfers it to the full group law at fixed
geometry. [WilsonRegionalScoreTail.lean](WilsonRegionalScoreTail.lean)
bounds the gauge-fixed link chord from physical curl and path-mean
chords. Its finite Haar translation tail uses the exact sourced
regional density, with an annulus only on the turned support.
The paper uses the complete kinetic inverse to give a first-generated
birth price before volume and flat retained holonomy in the sector
with quiet surrounding cells and outgoing means. Interval replay
covers all six central faces for the wider finite collars. The
[phased test](MaxwellAveragedCurvatureForce.lean) localizes the
Gaussian precision equation with an outgoing adjoint curl, so the
affine retained term reads retained curvature. The first-marginal
conditional tail now permits arbitrary outgoing mismatches beyond a
fixed collar and a small weighted retained curvature charge in a
relative flat chart. It uses a global physical curvature cap.
[The exact nonlinear kernel](WilsonRegionalScoreCurvature.lean) has
a cubic outgoing score along a lifted plaquette turn even when both
fields are flat. The connected matched normalization, local kernel
discrepancy payment and signed reserve remain open.

[WilsonSourceCoreEntropy.lean](WilsonSourceCoreEntropy.lean) integrates a
declared inner core `D` first, keeping all other collar variables in the
actual unsourced marginal. If `R_D` is the ratio of the sourced and
unsourced core peak densities, it proves
`abs(log(Z_t/Z_0)-log(E_0 R_D)) <= card(D)*(5/2+16*log(2*s))`.
Both exact group-cost minima and every generated interaction remain.
`wilson_regional_source_core_entropy` uses the literal width
`s=4*betaStart` at every actual Wilson prefix depth, with no depth factor
in the coefficient. Common nonnegative continuous exterior marks are
retained. For `card(D)<=24*k` and `1224<=a*p0^2`, its thermal-margin
consumer charges this entropy to `a*(p0*(1+log(betaStart))^2)^2*k`.
The averaged peak ratio and unsourced/reference partition ratio remain
unbounded and coupled. An empty core leaves the
entire source moment in that mark; no winding-source support bound by
`card(T)` or differentiability of peaks is asserted. The complete
reference comparison, normalized C4 interfaces and signed reserve remain open.

[WilsonKernelConditionalCoercivity.lean](WilsonKernelConditionalCoercivity.lean)
proves full-group quadratic growth for the actual incoming and outgoing
normalized kernels on any finite root core, with an arbitrary fixed exterior.
For every `s>0` before volume and backgrounds, incoming core means of norm
at least `3/4` imply a maximum `w` with
`log P(w)-log P(u) >= (s/12)*sum_D potential(u_i*w_i^-1)`.
All fixed frames and Haar normalizers remain; outgoing means may vanish.
At `s=4*betaStart` the coefficient is `betaStart/3`, without a history factor.
Exact pair incidence and convexity of the quaternion-center kernel cost give
the estimate through genuine group stationarity. The actual generated current
weight is exactly the mixture of these profiles against the previous density,
including every finite Wilson prefix. The center depends on the previous
field. Payment of nonannular incoming fields, the older-field score variance,
the coupled reference comparison and the signed marginal reserve remain open.

[WilsonKernelCenterLocality.lean](WilsonKernelCenterLocality.lean)
compares the centers of the actual adjacent normalized kernels at two
fixed previous fields and a common retained field and exterior. For
incoming means of norm at least `3/4`, the total squared core displacement
is bounded by `144` times the squared incoming-mean change. For `s>=1`,
incoming means within `1/128` of the reference, and exterior chords
at most `33/64` on incident rows, `twoKernel_center_locality` gives
`A_R <= 144*rho^j*B_D + 288/(1+K)*sum_{k<j} rho^k*B_{R_k}`.
Here `A_R` is squared center motion, `B_R` is squared input change,
`R_k` expands along the actual outgoing mean supports inside the fixed
core, `K=18*452^2`, and `rho=K/(1+K)<1`. The center choices precede
patch and layer count. The exact Haar normalizations and ordered pair
contacts enter the comparison; constants precede width and volume.
`twoKernel_center_minimum_loss` bounds the cost of keeping the old center
under the new input by `6*s*B_D` for `s>0` under the initial incoming norm
condition. A failed incoming chord condition has a local witness at
threshold `1/131072` in the previous alignment deficit, including radial
loss, or the current root potential. The normalized joint exceptional
price and full score variance remain to be estimated. The paper also gives an analytic
fixed-volume counterexample to integrating the crude exponential envelope
of the loss estimate at coefficient `6*s` under the original old-field law.

[WilsonKernelGaugeOrbit.lean](WilsonKernelGaugeOrbit.lean)
keeps both normalized kernels on the coherent rotation of one side-two
cell at any retained field. The 64 crossing current means have a common
framed sum `Q` of norm at most 64. Eight outgoing unit means leave at most
`(8/9)*s*(‖Q‖-Re Q)` of optimized log gain. The actual arbitrary-prefix
old law, with the same integer winding insertion on both sides, pays its
exponential moment by `9^8` at `s=4*betaStart>0`. The canonical selected
set is the union of the eight outgoing mean supports and has at most
256 roots. With this set selected, both the complete old history and
all unselected current roots are integrated. The exact selected cost
increase is `32*betaStart*potential(g)` for any gauge-invariant current
mark in the Wilson instance, including the full integer winding source.
The sourced versus unsourced log ratio is constant along this orbit.
The exact coherent coordinate curvature is `32*betaStart*‖a‖^2` plus
the selected Haar contact `(2/3)*sum ‖b_i‖^2`. It is at least
`(betaStart/2+2/3)*sum ‖b_i‖^2` for `betaStart>=0`. The constants
precede volume, prefix depth and retained fields. The physical
transverse and mixed estimates and the local normalized exceptional
payment remain open. The paper gives a pure-gauge counterexample to
paying the raw centered cut dispersion by an absolute exponential
moment at coefficient exceeding `3*s/4`.

At arbitrary selected roots, the cut kernel factors from the full
marked selected integral. `selectedPartition_slice` uses an outward
root to split off the common rotation under product Haar. The exact
conditional orbit density is `rho(s,Q)`, with `Q` the sum of the framed
crossing centers, including `Q=0`. The orbit integral is its maximum
times `laplace(s*‖Q‖)`. Writing `d=sum_l ‖q_l‖-‖Q‖`, the integrated cut
factor is at most `exp(8-s*d/2)` times its aligned reference with the
same radial normalizers. For `s*‖Q‖>=16` the exponent is `-s*d/2`.
`wilson_selected_windingSlice` integrates the corresponding moment on
the actual selected slice, keeping the same marked residual on both
sides. It applies at every finite Wilson prefix with `s=4*betaStart`,
the complete winding insertion at an independent current coupling
and a nonnegative continuous gauge-invariant cutoff. The aligned
reference is specific to the outgoing cut. A comparison of its
partition with the completed kinetic reference and the normalized
physical-source estimate remain open.

[WilsonKernelPatchRotation.lean](WilsonKernelPatchRotation.lean)
integrates the rotations of a finite patch with every incident row,
including edges between rotating sites. A transverse exterior pin
of radius at least `1/2` per site and angular minimum at most
`1/4` give global chord-mass constants `1/8` and `8` above the
attained minimum. A low-cost trial field bounds that minimum with
error `2 * sum ‖tangentResidual‖^2`. The actual outgoing kernel
keeps all radial normalizers, unaffected rows and its physical
minimum energy. On a nonnegative invariant cutoff with those pin
and minimum conditions, `wilson_windingAngularMoment_le` pays the
angular excess at rate `s/2` by `128^(8*card D)` against the
same marked partition. `wilson_windingPartition_ratio_le` bounds
the marked-to-unmarked partition ratio by `64^(8*card D)` times
the ratio of true-peak integrals. Both use arbitrary finite Wilson
prefix, `s=4*betaStart>0` and the complete winding source with its
independent current coupling. The four-cell plaquette patch has
transverse pins and an explicit cutoff equal to one at the reference
lift of every retained field. Its normalized ratio has a positive
denominator and costs at most `64^32` times the peak ratio.
The true-peak source ratio, the complement of the
cutoff and the full signed reserve remain open.

[WilsonKernelSourceComparison.lean](WilsonKernelSourceComparison.lean)
compares the complete positive winding source with the actual two-kernel
profile. Its uniform quadratic budget gives
`F(U(u)) <= 2*F(U(w)) + 8*H_ref*sum potential(u_i*w_i^-1)`.
The frozen source rate leaves conditional coefficient `s/24`, or
`betaStart/6`, with the same unsourced center chosen before source data.
For a signed continuous insertion, a jointly continuous core peak ratio
allows zeros and keeps the previous field and current exterior under their
actual joint weight. `wilson_bad_source_upper` uses the literal erased
source, physical bad cutoff, every actual Wilson prefix and the SAME
completed-reference partition on both sides. Its entropy is
`card(D)*(5/2+16*log(8*betaStart))`. On incoming core means of norm at
least `3/4`, `wilson_bad_coreRatio_bound` bounds this ratio by
`exp(sourceRate*beta*(2*F(U(w))-F(U_erased)))`.
The center is used only pointwise; no measurable selector is assumed.
The joint marked integral, exceptional incoming fields, bad-pattern price,
normalized C4 interfaces and signed reserve remain open. The factor two
is not an iterated source-rate bound.

[WilsonKernelBadPatterns.lean](WilsonKernelBadPatterns.lean) retains the
actual half-radius bad-cell witnesses, including nonzero physical cutoff
contacts through order four. Exact incidence six gives relative root mass
at least `theta^2*card(B)/384-selectedAction(B,U(w))/24`, with action only on
selected cells. The actual two-kernel source bound keeps half its displacement
penalty and an explicit local center-curvature debit. At width `4*betaStart`,
`wilson_coreRatio_bad_bound` proves
`Gamma <= exp(sourceRate*beta*(2*F(U(w))-F(U_erased))`
`+ betaStart*selectedAction(B,U(w))/288-betaStart*theta^2*card(B)/4608)`.
Incoming means must have norm at least `3/4` on the varied core. No regular
center is assumed for this bound. If its selected action is at most
`theta^2*card(B)/32`, the net bad exponent is
`-betaStart*theta^2*card(B)/9216`; center plaquette chords at most `theta/16`
suffice. At the actual radius `theta=p/sqrt(beta)`, with `0<beta<=betaStart`
and `p>0`, `wilson_coreRatio_thermal_regular_center` proves the price
`exp(-p^2*card(B)/9216)`, retaining the source-center and erasure terms.
The center is chosen before source, threshold and bad set; no selector is
integrated. The contact theorem differentiates only the physical cutoff.
Payment of large centers, exceptional incoming fields, the joint source/reference
price and full normalized C4 interfaces remains open. The signed reserve and
iteration do not follow from this conditional component.

[WilsonKernelSourcedCore.lean](WilsonKernelSourcedCore.lean) puts the
complete winding derivative into stationarity at the actual sourced
maximum of the two adjacent normalized kernels. For any fixed older
field and current exterior with incoming radii at least `3/4` on the
varied roots, the frozen source range leaves full-group relative
potential coefficient `s/24`. The exact peak log shift lies between
`t*beta*E(w)` and `(1+4/10^9)*t*beta*E(w)` at the unsourced
maximum `w`. Outgoing radii at least `3/4` on the touched rows
at `w` and `s>=1` give a Haar entropy charge `800*log(2)*card D`
after the two actual minima are subtracted. Double reference lifts
give the annuli for every retained field.

The actual bad mask near the sourced maximum keeps its local action
debit. On a common exterior cutoff supported by the annuli and
`selectedAction <= theta^2*card B/32` at the sourced maximum,
`wilson_joint_bad_source_le_double_source` bounds the marked bad
integral by `2^(1616*card D)*exp(-s*theta^2*card B/36864)` times
the unmasked doubled source integral of the same joint law. Both
integrate the full older Wilson prefix with width `s=4*betaStart`
and the current product Haar law. The complete winding source
has its current coupling and the common cutoff depends only on the
older field and the current exterior. Complementary fields,
the normalized doubled source and reference/interface prices
remain the next obligations.

The same core comparison covers arbitrary outgoing radii, including
zero. Let `C(D) = outgoingPlaquettes n D` be the actual fine plaquettes
touching the outgoing path neighborhoods of the core. It has at most
`512 * card D` plaquettes. The roots affected by an outgoing radius
below `3/4` at `w` number at most `2^26 * action_C(D)(U) + 1024*d(u,w)`
at every current field `U` in rooted coordinates. At `0 < eps <= 1`
and `s >= max 1 (2^30/eps)^2`, the resulting Haar cost is paid by a
local tilt `exp(eps*s*action_C(D))`. The minimum-adjusted entropy is
bounded by `(808*log(2)+1)*card D` plus the log moment of this tilt
under the exact unsourced core law. The joint bad-mask comparison uses
`2^(808*card D)*exp(card D)` in the prefactor and includes the local
tilt alongside the doubled source. It keeps the incoming annuli and
the sourced center action bound. The outgoing contribution fits the
frozen source on `T ∪ C(D)` if `s <= 8*beta`, `4*t <= sourceRate`
and `16*eps <= sourceRate*wilsonReserve`. The fixed-retained normalized
local moment and the differentiated regional reference comparison
remain open.

`conditional_source_entropy_with_adjacent_curvature` removes the
incoming annulus too. The older plaquette set `incomingPlaquettes n D`
has at most `256 * card D` elements. Its action pays the missing
thermal widths after Fubini separates the roots with incoming radius
below `3/4`. The exact minimum-adjusted entropy bound adds this older
action with coefficient `eps*s` to the previous outgoing moment.

`completed_reference_partition_lower` pays the actual thermal width of
the uncut integer-path reference on the same rooted Haar variables.
It includes the vacuum-relative kernel and a width surcharge on roots
with outgoing reference radius below `3/4` at a reference maximizer.
`wilson_regional_bad_source_le_peak_ratio` uses that lower bound at
fixed retained field and exterior. It integrates the full older Wilson
prefix and cancels the common thermal volume while carrying both aligned
vacuum factors and the exact erased source baseline. Spending `q` of the
source rate on the selected witness gives the factor
`exp(-q*beta*wilsonReserve*theta^2*card B/8)` with `t+q <= sourceRate`.
The older-curvature-weighted integral of the actual sourced peaks over the
reference peak remains explicit. Its uniform price on regular interfaces,
the differentiated activity estimates and the signed reserve are open.

`current_sourced_trial_le_unmarked_partition` bounds the actual
sourced Haar denominator from any trial with width `laplace(s/48)` per
varied root and a local curvature charge at the trial.
`current_sourced_trial_le_curvature_marked_partition` places that
charge inside the same sourced law. The constants precede prefix depth,
volume and fields. `wilson_current_trial_partition_lower` makes the
thermal trial cost `2048*eps*p^2` per root in the comparable-coupling
window. `interpolated_current_trial_partition_lower` keeps the exact
outgoing kernel while interpolating between the full generated prior
and the positive winding reference. Its common width needs annular
means at the trial, and `outgoingAnnulus_of_local_trial_action`
checks them from the touched plaquette action.

[WilsonFlatConditionalPeaks.lean](WilsonFlatConditionalPeaks.lean) keeps
all older Wilson Gaussian rows and varies a finite collar of current roots
at a flat retained field with zero exterior variations. The expectation of
the exponential peak gain under the older Gaussian law pinned at the
aligned current trial is `sqrt(det H / det S)`, where `H` is the direct
current precision and `S` its full Schur precision. With both penalty
strengths four and `0 <= t <= sourceRate`, the log of this expectation
is at most `(3*card D/2)*log(5/((7/4)*gamma4))`, with
`gamma4 = 1/(589896*pi^2)`. The constant precedes volume, older depth,
source sets, collar and flat holonomy. All selected completed source
rows are kept.

For the actual unsourced Haar law at identity retention,
`wilson_peak_ratio_thermal_trial` gives a lower bound
`exp(8*p^2/pi^2)` on the averaged conditional peak divided by the
current marginal value at a single-site gauge trial of angle
`p/sqrt(beta) <= pi`. Its collar has at most 128 roots.
The trial is flat and every outgoing path mean has norm one. The
quotient with an arbitrary trial therefore needs the actual trial
excess.

[WilsonMarkedConditionalPeaks.lean](WilsonMarkedConditionalPeaks.lean)
adds the physical Wilson curvature insertion on the immediately older
plaquettes selected by the collar. At
`0 <= eps <= min(1/576, min(1, kappa)/64)`, where `kappa` is
`localHistoryCoercivity 4`, it spends at most one sixteenth of the exact
history action. The current completed winding source at `sourceRate`
spends at most another sixteenth for any current inverse coupling
between zero and the starting coupling. This comparison uses the exact
kernel-normalized weight relative to the aligned baseline.
The marked Gaussian peak uses one determinant ratio for the older
source rows and one for the Schur precision of the collar. Its log is
at most `(3*card D/2)*log(5/((3/2)*gamma4)) + 384*card D*log(16/15)`.
The manuscript derives this as the limit of the centered full-Haar log
quotient at fixed volume, depth, flat retained field and reference exterior.
The finite-temperature bound on regular interfaces remains open with
the threshold chosen before volume and depth.

The shifted version `log_average_shifted_marked_peak_le` retains the
older mean in the mark, with the same determinant cost after subtracting
the attained Gaussian minimum shift. The relevant precision is the older
Schur complement after optimizing the current collar. For the exact Haar
law, `hasDerivAt_incoming_peak_logPartition` differentiates the marked
partition under the probability weighted by the attained conditional peak.
`older_curvature_mean_le_log_peak_ratio` bounds the raw log ratio below by
the old curvature mean at zero tilt times `4*eps*beta`, even when the
current denominator uses its own maximum. The manuscript's thermal
one-root example uses the actual incoming mask checked by
`transverse_plaquette_mem_incoming`. The analytic Haar limit and
[exact rational stationarity check](../../../../../tools/yang-mills/thermal_mark_stationarity.py)
give a log ratio at least `eps*b^2/26^2` for each fixed amplitude `b>0` at
sufficiently large inverse coupling. Thus the older mean must be included
in the interface cost on a curved thermal boundary.

The old width term itself needs only `B_s = 2^29*log(1+s)`, with
`s=4*beta`. `wilson_regional_bad_source_le_log_peak_ratio` uses it in
the original reference-normalized comparison for `s >= 1`. For
`s >= 2^28`, `marked_peak_ratio_le_collar_partitions` bounds
`a(b)/a(0)` by `2^(808*card D)*exp(card D)*Z(b,B_s)/Z(-B_s,0)`.
The joint partition `Z` retains the prefix, both normalized kernels and
the same current winding source. The two curvature coefficients refer to
the actual incoming and outgoing neighborhoods. Both radii may vanish.
The action minimum before integrating the collar is the
same in the joint density and the older peak, as checked by
`markedCollarWeight_norm_eq`. At fixed prefix length the manuscript
bounds the logarithmic older width insertion under thermal retention and
root pins with zero current source, uniformly in volume. At Wilson
entry the centered current moment also bounds the width-marked peak
against the actual current marginal maximum.

[WilsonCollarWindingSource.lean](WilsonCollarWindingSource.lean)
bounds the complete source increment by `3*kappa*(A+B)/16` at the frozen
source rate when the two fields have curvature growth budgets `A,B`
at rate `factorDecayRate/32` around the changed links. The shell debit
fits one sixteenth of the curved counting reserve for history index
`J <= 18`. A mixed change on two full-group regions separated by
`R > 2` costs at most
`24*pairResponseBudget(1)*card S*exp(-factorDecayRate*R/1024)`
for a varied set `S` and an arbitrary distant exterior. The two-kernel
regular chart Hamiltonian with the same source and Haar Jacobian has
weighted curvature at least `3*beta*curvedHessianRate(4,1)/16`
under the displayed chart and retained-field hypotheses.
The manuscript uses these Lean bounds analytically to pay the
curvature width moment at positive source through `J <= 18`, and the
centered current moment and peak comparison at `J = 1`. The matched
regional reference, differentiated interfaces and depth-uniform signed
reserve remain open.

`first_wilson_regional_bad_ratio_of_strict_trial` gives the converse
test for a fixed exterior. A strictly cheaper actual history with a
positive physical witness in each selected cell makes the exact
vacuum-normalized bad ratio grow at least as `exp(beta*delta/2)` at
large coupling and sufficiently small cutoff. The older Haar integral
is full. A period-two current core with one varied second link per
block satisfies the trial inequality analytically. Its period-four
older trial and the full integer-path reference have equal quadratic
coefficients, while the reference quartic exceeds the trial by more
than `3/100` per block. The arithmetic is reproducible with the
[exact rational calculation](../../../../../tools/yang-mills/periodic_regional_reference_trial.py).
This refutes
uniform smallness of the standalone fixed-exterior quotient. The
relative kernel mismatch, reference/interface factors and integrated
good collar must be priced in the full activity.

[WilsonFlatHolonomyEntropy.lean](WilsonFlatHolonomyEntropy.lean) checks
the exact two-seam gauge, the local retained-factor support and the zero
mixed contact for separated seams. Under the actual first full Haar law
at any flat retained field, local cost marks bounded by inverse coupling
times their root potentials have a volume-uniform exponential covariance
bound above the stated entry threshold. The manuscript derives an analytic
`O(L^6 exp(-eta L/2))` bound on the finite-temperature flat free energy.
At a common trial, the two outgoing kernels cancel and the exact
reference excess is `beta' * E - G`, with the source added if present.
The translated Jensen bound uses the whole older Haar law. The unsourced
bad-mask integral ratio is bounded below by the exponential of the
same-trial excess minus `(12*beta + 2*beta'/sourceRate)*card D`, times the
Haar integral of the bad mask. The manuscript's analytic periodic thermal
fixture makes this ratio grow with volume for `card D = card B = 1`,
including any bounded additive decrease in `beta'`. The connected
regional estimate with common bulk and differentiated interfaces remains
open.

[WilsonMatchedRegionalNormalization.lean](WilsonMatchedRegionalNormalization.lean)
truncates the positive reference and the selected source before squaring
their rows. The cutoff keeps the same Wilson upper bound and at least
half the bare Wilson reserve at the frozen source rate. For precision
`beta' >= 0`, tilt `t >= 0` and any free link set `S`, the normalized
full reference likelihood relative to the cutoff at `cutoff beta'` is
bounded by `exp((1+t)*card S)`. The outgoing kernel and both conditional
denominators are exact. The pinned Schur score identity allows signed
extra rows and a common stationary shift. The manuscript uses these
theorems analytically at Wilson entry to match the boundary increments
with the same positive source in both full Haar laws. The estimate is
uniform about flat references and extends to plaquette-regular retained
fields on tori large enough for the specified local gauge cube. The
differentiated connected activities and depth-uniform reserve remain open.

[WilsonMatchedCollar.lean](WilsonMatchedCollar.lean) preserves the exact
completed reference partition and common-trial quotient in a regional
density split. The quotient keeps the incoming Wilson-generated prior.
The outgoing normalized kernel and the common selected source cancel in
the quotient at the trial. A thermal set of actual probability at least
c with pointwise relative bound C gives the full matched normalization
bound C/c. The trial can depend on the collar, in which case the full
comparison partition integrates the actual trial weight times the
uncut reference partition divided by the reference value at the same
trial. The normalized product-ball estimate controls a weighted
quadratic exponential moment by the Hessian lower bound and the weighted
squared external force. At Wilson entry the manuscript combines these
theorems analytically with a thermal guard to bound one seed under the
full integrated collar, with four ordered current-link responses.
This application assumes flat retention and thermal exterior root logs.

[WilsonReferenceCollarExpansion.lean](WilsonReferenceCollarExpansion.lean)
subtracts the same trial in the full and frequency-truncated reference
energies. Pairs disjoint from the free region cancel. In each plane the
remaining ordered word mass at order `r` has a summable majorant with
weight `exp(2*epsilon*(card + treeLength))`, proportional to
`card S * exp(-factorDecayRate*N/16)` for
`0 <= epsilon <= factorDecayRate/1024`. The exact reference ratio and
matched density retain both partitions. The manuscript obtains the
weighted expansion of the reciprocal correction analytically, with a
single charge for the common core. The incoming density quotient is the
expectation of a local kernel insertion under the actual older law at
the trial. A support estimate for that conditional expectation remains
open.

[WilsonIncomingMixedResponse.lean](WilsonIncomingMixedResponse.lean)
differentiates the first averaged Wilson partition along two distinct
retained-link rotations. The mixed output derivative is exactly the
covariance of the two local kernel scores. The normalized rooted
full-Haar posterior gives every even moment of the score divided by
`alpha * sqrt beta` from its at-most-32-root support. At the explicit
thermal and connection thresholds, the finite-patch log cross-ratio is
bounded by the sum of `alpha^2 * beta * C * angle l * angle k * exp(-omega * dist l k)`
over the two disjoint patches. The condition `theta0 + 12*c <= theta`
keeps every intermediate retained field admissible when angles are at
most `c`. The result controls thermal changes of any finite size. The
supported expansion at unrestricted collar interiors remains open.

[WilsonHistoryHessianUpper.lean](WilsonHistoryHessianUpper.lean)
bounds the actual normalized log-history Hessian above by
`256 * beta` times counting mass on the regular chart, with its
depth-dependent coupling threshold. The bound uses the aligned Wilson
and penalty responses and retains the Haar and normalizer terms. At
curved retention the mixed-entry row budget is `512 * 2212` per unit
coupling. At width `4 * beta`, on one- and two-kernel histories, the
mixed weighted lower Hessian is at least
`beta * curvedHessianRate 4 j / 4` times weighted mass for projected
log weights with Lipschitz constant `32 * eta`. On directions supported
in a free-root mask the compressed Hessian is unchanged by variations
outside the actual factor collar on the principal log chart. The same
lower bound uses regular root logs on the collar and inherited curvature
bounds on plaquettes that touch the mask. The
[sourced history](WilsonCollarWindingSource.lean) retains
`3 * beta * curvedHessianRate 4 1 / 16` in the two-kernel case
at the same weight and the original source strength. It uses the
[support-diameter comparison](WilsonConditionalWindingSource.lean)
for each full winding pair.

The [replica partition](WilsonReplicaPartition.lean) turns mixed
exterior log-partition increments into exact spatial shell bounds.
The [activation law](../../ProbabilityTheory/ReplicaSwitchingMeasure.lean)
normalizes finite active sets for summable nonnegative log ratios and
gives their exact finite-label probabilities. The paper uses these
identities with the full two-kernel sourced Haar law and its union
of bad roots. The activation module checks the signed cumulant
coefficient for any disconnected cut, including a split into two
pairs. The [geometry](WilsonReplicaPaths.lean) checks the weighted
row of a single shell with several arms. The analytic proof gives
Steiner decay at `9 * eta / 4` for cumulants through five marks.
For one seed at flat retention, its first four normalized
responses to held roots outside its support are summable at
`2 * eta` in the free collar's total variation, including the
ordered contacts and both trial-relative normalizers.
The joint estimate for arbitrary unions of flat-retention seed
collars keeps the actual regional normalizers and exponentially
suppresses each seed with an allowance for a positive quadratic
energy weight. It bounds the four ordered responses on current
links in that union and its fixed halo. The proof uses
[capped partition ratios](../../ProbabilityTheory/BoundedTiltComparison.lean),
[fractional sources with a rare mark](../../ProbabilityTheory/FiniteExponentialSources.lean)
and the [exterior force estimate](WilsonMatchedCollar.lean).
It also controls the spatial pair response of warm-cap
normalizers and pays the actual path supports of the direct
winding interactions across separated regions. The normalized
reference partition for separated regions has an explicit scalar
comparison with a product of the exact single-region partitions.
The [centered radial bound](WilsonReferenceCenteredCoercivity.lean)
pays the exact kernel correction even when a final mean is zero.
At flat retention, centering gives an analytic selected-set mass
moment for the full reference and actual two-kernel laws, uniform
in region and thermal window size. For the reference on bounded
separated regions it gives a connected inverse for the direct
winding interface at each fixed exterior.
The exact flat Schur form also gives a first exterior comparison
of the centered reference partitions and probabilities at eight
times the frozen rate.
[WilsonCenterSupport.lean](WilsonCenterSupport.lean) verifies the
parent-to-current distance comparison, the weighted inverse bond
cost and a bound for counting ordered rotation words through a
support. The analytic stationary-center expansion and the exact
vacuum ratio use these bounds on physical link supports. On
bounded regions a separate analytic expansion controls the scalar
reference normalization with four ordered boundary derivatives,
including the full real Haar tail at zero kernel means.
[Separate factorials for shared exponential costs](../../ProbabilityTheory/FiniteExponentialSources.lean)
pay arbitrary insertion multiplicity on the contour faces and
Haar complement. The paper uses this bound analytically to
expand the exact direct winding inverse in the physical support
norm through four exterior derivatives. It applies to any
number of separated bounded regions at flat retention.
[Exact Haar rebasing](WilsonIncomingMixedResponse.lean) identifies
the physical older field in two rooted reference charts. The
analytic full older response estimate uses the exact moving
stationary center and the complete flat kinetic match to give
four thermally small, spatially summable ordered rows near any
flat retained background. On the full small-plaquette domain the
analytic second-response row of the matched older cost is bounded
by `C*(beta*theta^(1/4)+1+b)` at weight `2*eta`, with all torus
sizes and winding terms retained. Here `theta` is the maximum
plaquette chord and `beta-b<=beta'<=beta` is the reference
coefficient. At central seam holonomies a one-direction seam
variation is a flat curve. `centralSeam_hessian_fderiv_eq_zero`
uses this for the third derivative of any smooth difference
whose Hessian vanishes on the flat locus. The resulting analytic
first-response bound is `C*(beta*theta^(11/10)+1+b)`.
With thermal pins the analytic full-Haar scalar comparison
at a common trial costs `o(1)*card(D)` in either direction.
It uses the curved reference's centered whole-group barrier
and a selected-set mass moment on the complete winding law.
`hasDerivAt_signedInterpolationHessian` checks the affine
exponential interpolation with all three covariance terms and
the third cumulant. The analytic spatial estimate gives an
`o(beta)` weighted signed response at rate `eta/32` with
both actual and reference collars integrated over full Haar,
uniformly in the free and held sets at thermal pins. It uses
localized derivatives of the cap probabilities under both
exact measures.

[WilsonCenteredHistoryMoment.lean](WilsonCenteredHistoryMoment.lean)
keeps a stationary root's squared displacement bounded by the
exponentially weighted squared trial-force row of the actual
unsourced pinned Hamiltonian. A reproducible side-five interval
calculation and an analytic finite-volume limit show that the
actual two-kernel law can force a one-cell half-radius mask
when the retained curvature is allowed up to `sqrt(2)*theta`.
The paper uses the complete sourced gap, local centered
fluctuations and a spatially weighted retained-curvature charge
to bound four ordered responses of the unresummed masks.
The charge is integrable under the actual sourced two-step
law using the selected-set sources at those two fixed levels.

[WilsonCurvedCurrentKinetic.lean](WilsonCurvedCurrentKinetic.lean)
checks the current-mass and full-history lower bounds of the exact
Gram at every flat retained background. The complete source Hessian
costs at most \(\beta/10^9\) times current mass on the regular chart.
At flat alignment, the sourced log Hamiltonian retains
\((99/100)\beta\) times the Gram plus the exact \(2/3\) Haar contact.
The source comparison is uniform in volume, history depth, flat
holonomies and the source index and support. Given the localized
curved Gram bound, the two-kernel group cost also has separate
current and complementary mass reserves. The paper obtains that
bound in local gauges with a squared box cover.

[WilsonWindingSupportBudget.lean](WilsonWindingSupportBudget.lean)
proves the exponentially weighted square row of the actual integer
Wilson coefficients and its fourth length moment. The Hessian bound
sums the entire winding source at the frozen strength with weight
`exp(6*eta*(card + Steiner length))` on physical supports, including
the retained links read by the rooted coordinates. The absolute row
is at most `10^(-101)` before torus size, retained field and unit
directions. The paper combines this with a finite-propagation
polynomial expansion to represent the two-kernel stationary cost,
inverse and determinant on retained-link supports at globally regular
curved fields. The analytic warm fluctuation normalizer also varies the
regular exterior, with a spatial incidence row bounded by
`C*(p^3/sqrt(beta) + exp(-c*p^2))` through four thermally scaled
ordered responses. Its centered source entropy is bounded by `C*card(T)`
on the moving warm caps. The density comparison uses the degree-normalized
edge bound in [EndpointDegree.lean](../../Combinatorics/EndpointDegree.lean)
and the supported sum comparison in
[SupportIncidence.lean](../../Combinatorics/PolymerGas/SupportIncidence.lean).
[WilsonHistoryLocalConfinement.lean](WilsonHistoryLocalConfinement.lean)
checks the aligned curvature guard restricted to inherited plaquettes
touching a free-root mask.

[CoordinateTaylorExpectation.lean](../../ProbabilityTheory/CoordinateTaylorExpectation.lean)
checks the expected Taylor increment using signed first moments and a
supported coordinatewise quadratic remainder. The paper uses this with
an exact local score identity under the full two-kernel Haar law.
Sufficiently small fixed retained chords and pin angles give a centered
source entropy bounded by `C*sum(q in T, xi_q)` on the full common domain,
using the exact group-cost or log-Haar minimum. On thermal pins the
matched completed-reference quotient has the same source-local entropy
after both minimum shifts are retained. For arbitrary exterior data the
shell argument gives a spatially weighted curvature and pin debit for
the global minimum and the full root moment. In the actual law the
source entropy bound only needs thermal reference chords and pin angles
within a projected radius `8*(R0 + Lguard*(1 + log beta))` of each
positive source face. The full winding terms enter the cross-boundary
force and the signed first moment in the source core.

At entry the analytic local incoming score comparison and the
fiberwise reference identity give a physical cutoff estimate with
the entire logarithmic collar integrated. The actual reference
partition stays at each collar value. Retained curvature is thermal
on the halo of the seed set, with arbitrary farther retained fields
and current pins. The matched insertion, including four local
ordered cutoff and weight contacts, costs at most
`exp(-c * p^2 * card X + C * beta * B_X)`. Here `B_X` is the
exponentially weighted retained plaquette curvature squared.
The reverse ratio for this particular uncut comparison grows at
least as `exp(9 * beta * L^4 / 40)` on a flat retained field of
side `L >= 3` at large coupling. Lean verifies the strict-trial
implication from the literal first-entry cost. The periodic input
uses rational group values and exact interval arithmetic. A second
trial shows exponential growth with an exterior good cutoff.
The [weighted cutoff induction](../../ProbabilityTheory/CutoffAvoidance.lean)
compares the actual good-cut partitions using uniform exterior
one-mark bounds. With a small retained-curvature debit and a free
halo around each tested cell, the analytic Wilson application
preserves the one-sided scalar insertion price with arbitrary
finite physical good cuts. The exactly cut reference partition
remains in the quotient.
`integral_incomingPatch_weight_eq` in
[WilsonMatchedCollar.lean](WilsonMatchedCollar.lean) reinstates the full
older field and identifies the changed incoming kernel rows exactly.
The analytic local-modifier comparison keeps both possibly vanishing
cut weights in the normalized replica measure. For a bounded merged
halo with the small retained debit and thermal held data, it gives
summable spatial responses through order four for the exact cut
insertion. Both core and held slots and all their mixed contacts are
included. The good-cut plateau and a joint angular bound give
analytic covariance decay for the full actual law with arbitrary
common exterior good cuts on a smaller thermal class. For separated
guarded cores, `mixed_incomingPatch_exponent_eq` isolates the mixed
reference energy and `abs_matchedInsertion_sub_mul_le` retains the
three matched partitions in the connected insertion bound. The
analytic estimate pays exponential decay in the seed count and
separation. `matchedIncoming_corners_factor` gives the exact older
factor at all interpolation parameters. At a matched edge a cavity
contained in the erasure sees the completed reference with its exact
outgoing kernel and source. A local moment bound in the manuscript
pays restoration of interacting good cuts with these cavities even
with arbitrary far pins. It also gives a thermal-width interval next
to the edge. For crossing patterns admitting two layers of Haar face
coordinates, the analytic power comparison keeps the original cutoff
support and bounds contacts through order four. A single-face inverse
slack moment of order `9/2` suffices for the same normalized comparison
in dense families. Its isolated-face part is bounded in the manuscript
by a one-link change of variables. A larger collective Haar move and
disjoint shell comparison control the same tails for a free box with
boundary slack and for many isolated near-boundary faces. A radial
move preserving the near-cut component labels also pays bounded
components under the actual law. The remaining dense tail requires
a connected path leaving the box. Its normalized probability, supported
connected activity sum, larger retained debits and running step remain open.

`has_full_guardedPairIncidence_budget` in
[WilsonWindingSupportBudget.lean](WilsonWindingSupportBudget.lean)
charges distant winding words using their actual current and retained
link supports, uniformly over the finite torus. The analytic fixed-ball
normalizer with rough distant pins expands the Gaussian density in its
mean while keeping the caps fixed. With small adjacent pins it gives
an absolute support-weighted row through four exterior rotations.
A rational one-root calculation rules out inferring that pin margin
from the same threshold on both sides. The
[seed closure theorem](../../Combinatorics/PolymerGas/SeedClosure.lean)
gives an exact decomposition using two angular thresholds, with the
smaller pin bound on the collar and the larger fixed cap throughout
the interior. The actual law pays a weighted rooted component count.

[MaskedPrecision.lean](../../ProbabilityTheory/MaskedPrecision.lean)
checks principal determinants and spectral bounds on a common coordinate
space, with a dimension-independent local diagonal log comparison under
mask changes. `sourced_fixedCost_noise_lower` in
[WilsonCollarWindingSource.lean](WilsonCollarWindingSource.lean) controls
the full two-layer rooted noise in the sourced normalized-kernel cost.
The analytic changing-mask expansion keeps the quadratic trial,
determinant and Haar factors explicit. On the smaller thermal class, a
centered full-group bound pays each scalar angular-sector mass against
the original matched denominator, including all exterior cutoff factors.

`excursionSectorWeight_factor` and `sum_excursionSectorWeight` in
[SeedClosure.lean](../../Combinatorics/PolymerGas/SeedClosure.lean)
give an exact smooth angular partition using three labels per root.
The padded score identity for the displacement between quadratic trials
lets the analytic argument keep one fixed chart origin. A connected
incidence graph places each long interaction label with every group
it reads. The actual first-entry Haar integral with physical cutoffs
and markers then has an analytic absolute activity row at the frozen
spatial weight, through four ordered rotations on the smaller thermal
class. The proof keeps the component bulk measures and delivers an
exponentially small logarithmic Hessian correction to the smooth
regular partition. The multi-region differentiated ratio to the
frozen matched reference and the larger retained-debit class remain
open.

[WilsonMatchedCollar.lean](WilsonMatchedCollar.lean) identifies the
completed reference Hessian at every flat current holonomy. One older
translation matches the two incoming Gaussian fibers for every
erasure and every common current factor. The lower bound on current
mass survives with rate `4 * uniformConditionalRate 4`. The exact
rooted Haar translation also keeps the nonlinear trial partition and
its common source. The analytic sector calculation gives a supported
four-response mismatch bound after integrating the entire older layer,
on a thermal current chart about an arbitrary flat field. An exact
periodic trial and Haar-tube estimate show that the auxiliary matched
law can instead have a positive density of rough current roots.
Outside a protected core, the conditional occupation estimate survives
when the good cuts are in the fixed exterior. For a detached angular
group, the exact small-angle shell gives the plateau of crossing good
cutoffs on the absent-sector cavity. The conditional insertion has an
analytic supported four-response bound with exponential cost per root.
`familyWeightSum_union_le` bounds the cost of restoring any catalogue
of detached groups with their actual interacting sector masses.
The analytic two-window comparison sums all detached groups and integrates
the rough profiles and their shapes inside the prescribed windows. The
residual log interaction has rate `2*eta` in their separation, and the
full-law covariance retains the probability of a protected group's escape
from its window. A large matched partition enhancement gives an escape
bound weighted by the physical insertion, including the periodic rough
trial. At identity retention and zero source, the matched exponent is
bounded by a weighted root potential with a uniform row sum per
erased link. Selected exponential moments with every common good cut
then transfer escape estimates through a fixed positive fraction of
the actual interpolation at a cost independent of coupling per erased
link. The analytic older-score comparison uses a logarithmic neighborhood
of the erased links and arbitrary older exterior values. It gives the
escape bound through the matched endpoint on this local small-angle
chart, with all common good cuts kept. The localized strict trial then
has an equal-mass crossing at bounded log partition change uniformly
for all torus sizes above the fixed geometric floor. The erasure-score
variance at the crossing is bounded below by a positive multiple of
`beta^2`. The finite convex moment, normalized equal-mass and restricted
tilt estimates are checked in
[ExponentialTiltTransition.lean](../../ProbabilityTheory/ExponentialTiltTransition.lean).
Thermal-size escape from the locally rough branch and the physical
cutoff contacts remain part of the running estimate.

[WilsonCutoffHolonomy.lean](WilsonCutoffHolonomy.lean) verifies the change
of an ordered loop chord across good side plaquettes, keeping the
noncommuting connectors. The chord can lose at most `m*n*theta` across `m`
layers of an `n`-edge rim. A physical tube with `n=16` gives the
fixed-profile obstruction, while the analytic joint moment bound pays
the mass of the transmitting profiles for bounded erasure cores.
The pivot coordinate lemmas also identify the exact Haar fiber for an
opened physical face. `measurePreserving_solvePivotLayers` allows a
second set of pivots to depend on the solved first layer through
measurable prefixes and suffixes. The scalar slack and derivative
power bounds are in
[PolynomialCutoff.lean](../../Analysis/PolynomialCutoff.lean).
`norm_radialWord_sub_one_le` bounds the chord along a radial scaling
of an actual ordered word with fixed unitary interleaves. It uses
the derivative bound `norm_iteratedDeriv_radialWord_le` with the sum
of the angular speeds as its base. The manuscript applies it in
a local tree chart to restore slack on overlapping interior faces
while charging every changed boundary cutoff and the Haar Jacobian.
`norm_square_paths_corner_eq` checks the plaquette chord in each
orientation of a tree-path swap.
[CutoffAvoidance.lean](../../ProbabilityTheory/CutoffAvoidance.lean)
checks the measure of thresholds with slack to finitely many cutoffs
and the stability of each label. These are used in the analytic
same-partition bound for a recovered component.
[WilsonCutoffFlux.lean](WilsonCutoffFlux.lean) checks compact abelian
plane flux quantization and transverse constancy on the small-angle
support. `setIntegral_le_sqrt_pow_mul_softened` in `CutoffAvoidance`
compares a small-cut marked sector with the half-power partition.
The analytic four-dimensional U(1) Wilson law with a real sine
source gives a superpolynomial ratio at a flux-sector pressure
crossing. The manuscript also uses exact Haar translations to
bound the signed response of gauge-invariant restrictions along
compatible cell gauge pin rotations in the actual SU(2) law.
[WilsonCutoffLens.lean](WilsonCutoffLens.lean) checks the cap width,
face slacks and transverse radius where two SU(2) cuts meet at
tangency. [EvenSquareResponse.lean](../../Analysis/EvenSquareResponse.lean)
checks the corresponding scalar derivative cancellation and relative
response estimate. In the analytic Haar integral both original
two-face partitions have the same twelfth-power factor. The resulting
ratio has a bounded second response along a physical cycle variation.
`transverse_cap_excess` and `three_cap_limit_density_lower` check the
third-cut scaling and positivity. `exists_abs_deriv_gt_of_sqrt_secant`
checks the unbounded derivative criterion. The analytic application
finds a nonzero square-root coefficient for the actual outgoing kernel
with regular held plaquettes. The uncut divisor preserves the cutoff
mass that pays for the normalized curvature and squared score.
[WilsonFieldPartition.lean](WilsonFieldPartition.lean) sums the exact
moving good and bad cell probabilities. The conditional score has mean
zero and second moment bounded by the local half-cutoff witnesses.
[WilsonRetainedOccupation.lean](WilsonRetainedOccupation.lean) integrates
this bound under the actual third Wilson marginal. At radius
`p / sqrt beta` any prescribed fraction of `beta` times the squared
link norm pays the score for an explicit floor on `p` independent of
volume. The pointwise bound applies at fixed retention and the
occupation probabilities under that conditional law improve it.
The manuscript derives sharp analytic `L^(5/k)` moments for the raw
ordered label responses through degree four by keeping each original
label probability in the moment.
[QuadraticInterpolation.lean](../../Analysis/QuadraticInterpolation.lean)
checks the stationary-endpoint estimate used to restore all imposed
faces at once on periodic tori with dense cuts and small
`L^8 * theta`. The manuscript uses a commuting reference away from
central holonomies and retains the near-central commutators, with
all current Haar variables and old fields integrated. The original
slack tail has power five and the
same-support square-root partition costs only a polynomial in the
coupling for any fixed number of marked faces.
`prod_softened_le_of_inward` checks the factor comparison.
[LocalizedQuadraticBound.lean](../../Analysis/LocalizedQuadraticBound.lean)
bounds an absolute quadratic row by the mass inside a set and an
explicit weighted exterior. The analytic joint-shell comparison uses
it with the exact incoming normalization cancellation. At flat
retention it pays the softened cutoff partition independently of volume
and erasure size on a fixed small interpolation square. For families
whose free cavities have homogeneous erasure guards, the same bound
holds on the whole square by comparing the un-erased and fully erased
endpoint costs. `softened_le_of_cutoffIntegral_ge` in
[CutoffAvoidance.lean](../../ProbabilityTheory/CutoffAvoidance.lean)
checks the final implication from the deletion ratio. The mixed-guard
large-volume estimate at general interpolation with the aligned
trial remains open.
[WilsonErasureDetour.lean](WilsonErasureDetour.lean) proves that
every erased edge of a single parity mask admits an exterior path
of at most five links. The simultaneous completion is continuous,
gauge equivariant, and within two good plaquette chords on every
edge. It reproduces flat fields including their holonomies.
`integral_trialMatchedWeight_varyingFiber` in
[WilsonMatchedCollar.lean](WilsonMatchedCollar.lean) retains the
literal reference conditional integral with this exterior-dependent
trial. For the first two-kernel law at flat retention the manuscript
bounds the resulting dense-cut bad-seed activity through four ordered
current-link contacts. The comparison keeps the full conditional
reference, its vacuum and both kernel normalizations.
`complete_agreeOn_readClosure` identifies the detour's physical
reads and mask bits. The enlarged support of `S` has at most
`6 * S.card` links and tree length at most
`treeLength S + 10 * S.card`. The analytic older pressure uses
this enlargement in its coefficient norm. In the dense parity
sector it gives an exact incoming ratio with local short factors and
summable long factors, including the four ordered jets. The current
reference denominator retains its own interface obligations.
[WilsonErasureReference.lean](WilsonErasureReference.lean) bounds the
full sourced reference Haar fiber on any submask of even seed roots
at a flat physical trial. `even_root_chord_budget` uses the distinct
single-root witness faces on the full group. With the frozen source rate
and width `4 * beta`, `even_root_flat_reference_fiber_le` retains the
fraction `wilsonReserve / 128` of the trial's outgoing cost in the
unnormalized integral and keeps the exact product Haar thermal factor.
The manuscript extends this bound analytically to small trial curvature.
Its one-root example shows that flat trial curvature allows the uncut
trial ratio to grow exponentially in `beta` if the outgoing fields are
misaligned.
[WilsonErasureCenter.lean](WilsonErasureCenter.lean) verifies that each
ordered two-link average reads at most one varied even seed root per
word. The normalized outgoing kernel has a two-sided centered cost
bound with the actual alignment and tangent force. The complete sourced
reference has two-sided full-group growth at flat trials and exact
product Haar bounds at flat stationary trials. The analytic extension
constructs localized stationary reference fields for arbitrary masks
in a common curved pool and gives selected-root moments. A one-root
example in the actual first generated law shows that the physical cut
can retain exponentially little of the uncut fiber. The cutoff factors
are local to at most three varied roots at each base site in this mask.
[WilsonErasureCut.lean](WilsonErasureCut.lean) proves exact Haar
regrouping and cutoff factorization by base. Keeping a translated guard
for each seed bounds each root's support diameter by 2θ.
The same-cut marked comparison keeps the actual normalizers. Its
two-path Haar calculation is the scalar input for the manuscript's
mixed-cost lower bound p²/8192 at primitive Wilson entry.
The analytic convex-coordinate result covers compatible cutoff
transports within a group.
[WilsonErasureCutRestoration.lean](WilsonErasureCutRestoration.lean)
checks the one-link detour telescoping and bounded extensions with
preserved supports. The oscillation of an extended sum in a free
cavity is paid by its incident coefficients. The normalized tilt
comparison retains arbitrary nonnegative exterior multipliers, and
the scalar log contact bound includes the squared cutoff score.
The manuscript applies these to the actual first-generated dense
cut and obtains uniform marked restoration and an $o(\beta)$
direct cutoff Hessian bound. The interpolation combines actual
generated log densities after the older Haar integration.
An analytic two-copy comparison with the complete source
sums the cutoff-score covariance over all separations on the
dense cut, including its mixed rows with the sourced detour score.
Long winding factors and the detour increments retain their exact
positive pair expansions.
[WilsonDenseCutComparison.lean](WilsonDenseCutComparison.lean)
proves a three-support tree bound from an $L^4$ covariance estimate,
with $L^8$ input marks, including overlapping supports. Its scalar
soft-cutoff score bound keeps the eighth-root singularity integrable
along the additive interpolation. The analytic application compares
the actual sourced dense-cut and uncut signed responses at the first
generated scale, with weighted row error $O(\beta^{49/50})$ at flat
retention and small thermal pins. It gives a positive dense-cut reserve
for arbitrary selected current logarithms in that small class. The local
guarded detour estimate allows rough distant fields.
[WilsonGuardedDetourComparison.lean](WilsonGuardedDetourComparison.lean)
checks the product of conditional partition ratios and exact marginal
reweighting. A uniform bound on an interior conditional mean's deviation
from a constant controls its covariance and third cumulant with exterior
marks, including repeated probes. The manuscript uses this to get the
same signed row and positive reserve at flat retention for separated
detour components with logarithmic guards. The number of components is
unrestricted. The regional ratios allow arbitrary older exterior values
and rough free current fields away from the guards. The joint interpolation
before the older integral also has an analytic positive reserve at flat
retention with overlapping detours and only the required side cuts.
`complete_chord_le_of_side_faces` gives the displacement from the one or
two actual side faces of each stencil. `coercive_of_amplitude_bands`
combines small- and large-angle costs in the positive full-group extension.
Its local barrier bounds actual normalized angular failures and the
signed marginal retains both cutoff and smooth score contacts. The side
cuts can be at scales between the thermal radius and a fixed positive
radius. Fixed-radius failure marks outside the required side cuts have
exponential activity bounds through four ordered contacts under the
same normalized law. Reconstructing the regional normalizers across
failed side faces, curved retention and the depth-uniform step are open.
An aligned reset also gives a pointwise comparison at the uncut regional
reference for arbitrary shapes with flat retention and small thermal current
pins in a logarithmic halo. The exact older trial factor uses the same older
variables and permits arbitrary fixed older pins beyond that halo.
`integral_incomingPatch_weight_eq_on` and the pairing bounds in
[WilsonMatchedCollar.lean](WilsonMatchedCollar.lean) verify the identities
used by the analytic interpolation. It pays thermal bad-cell marks through
four ordered contacts under the literal reference and its trial factor.
The short terms have a weighted connected sum. The exact reciprocal from
the longer reference paths remains explicit and needs its own supported sum.
The regional reference has an analytic covariance bound under arbitrary
preceding one-link caps in the same small-pin class. In the exact long-path
normalization, removing the caps costs a spatially summed four-response row
with both the path tail and thermal failure factors. The lemma
`hasDerivAt_logPartition_sub_cap` keeps the covariance with a cap failure
and the actual tilted cap probability. The cardinality-weighted support
expansion remains open.
The subsequent domain comparison allows changing the integrated set
by fixing arbitrary disjoint subsets at alignment, while retaining
any original one-link caps. The analytic residual rectangle after
subtracting the same quadratic reference is bounded by
$C(1+p)^5/\sqrt{\beta}$ times a spatial pair sum. The Gaussian
determinant and its shifted mean remain explicit.
`abs_logPartition_mixed_sub_le_of_caps` checks the mixed bound
for the sequence of literal cap probabilities on the four domains.
The same module checks the incidence lower bound from a full binary
parity coefficient. The auxiliary nearest-neighbor control in the
manuscript uses it to distinguish spatial rows through order four
from smallness in the exponential support-cardinality weight.
`bad_mass_div_le_of_cap_ratios` bounds a jointly failed cap pattern
relative to its literal fully capped window mass. The manuscript
uses this comparison in an analytic restoration of the whole
reference integral. Lean checks the exact identities for the padded
joint covariance, determinant and held-source solve. The analytic
application declares the free-mask and flat retained reads of the
connected reference ratio at the frozen spatial and cardinality
rates through four current-pin responses.
[WilsonMaskedReferenceCovariance](WilsonMaskedReferenceCovariance.lean)
also keeps the correction when older roots are held.
`pinnedIncomingQuadratic_eq` adds the squared projected displacement
from the minimizing profile to the complete incoming Schur cost.
`exists_pinnedIncoming_trial_shift` uses one shift before the mask
and held tangent. `pinnedIncoming_source_reserve` retains the
flat selected-source lower form with arbitrary older masks.

For the short reference at globally regular curved retention,
Lean checks the common vacuum transport and the incidence
bound for its supported Hessian defect. The affine solve keeps
both held-source components and the nonzero aligned force.
The manuscript proves a supported moving center and a
whole-group cost bound about it, with the actual kernel.
It uses this bound to control normalized local angular
tails of the uncut reference about the same center.
[WilsonCurvedReferenceMatching](WilsonCurvedReferenceMatching.lean)
The second generated Wilson law has volume-uniform exponential
sources for integer-path energies and fractional plaquette weights,
including their simultaneous insertion. The module also checks the
center-or-link witness at the physical plaquette cutoff. The
manuscript uses these results for the stationary center comparison
and for birth tails under the actual two-layer law.
[WilsonSecondGeneratedSources](WilsonSecondGeneratedSources.lean)
Right translation in a finite Haar window keeps a fixed radial sector
and the exact correction to a common translated cost. A uniform
cost difference `B` pays the failed-to-passed mass ratio by
`exp(2*B)` and preserves positivity of its denominator. The manuscript uses
these identities to normalize moving caps in the curved reference.
[WilsonMovingCapWindow](WilsonMovingCapWindow.lean)
[WilsonThermalCompletion](WilsonThermalCompletion.lean) bounds the
plaquette chord of a tapered log field by the tapered original chord
plus `24*M^2 + 2*K*M`, with log amplitude `M` and site slope `K`.
The manuscript combines this completion with a normalized comparison of
the full two-layer score and its variance on a logarithmically guarded
thermal patch. Distant retained and held group values are arbitrary.
[WilsonRetainedOccupation](WilsonRetainedOccupation.lean) integrates
conditional occupation bounds with a retained-curvature debit under
the first and second actual normalized Wilson marginals. The
manuscript uses these bounds for rough-exterior replica switching and
a signed Hessian estimate in the actual pin average at the second
transition.
[WilsonAxialBoundary](WilsonAxialBoundary.lean) proves the exact
axial mismatch recurrence and the joint Maxwell minimum when the
coarse links in an affine strip are free. The manuscript compares
the resulting axial fiber with the actual nonlinear Haar integral.
The bad mass divided by the trial and same-boundary completed
reference partition has zero exponential rate at thermal scale
even with a free logarithmic cubical collar.
[WilsonAxialMismatch](WilsonAxialMismatch.lean) gives a positive
Dirichlet profile and a quantitative outgoing mismatch at the
center of a slab with flat held holonomy. Its two-kernel minimum
retains all older and current quadratic modes. In the actual
fixed-retained law, the analytic weak-field limit gives a
nonzero pressure at thermal speed even when held and retained
plaquette curvatures vanish. The pressure is bounded by an
exponentially decaying fraction of the held outgoing cost as
the collar widens. The determinant term after the minimum
shift has a rank bound at fixed geometry.
[WilsonOutgoingBoundarySource](WilsonOutgoingBoundarySource.lean)
uses a spatial charge of the actual held roots and inherited curvature
in the full pinned Haar history. The alignment source controls both
the peak-relative kernel cost and the outgoing squared chord, including
zero means. `fixedLaw_marked_outgoingMoments_le` bounds products of the
exact conditional source ratios in their common exterior law at a
single source rate, with arbitrary overlaps among held sets and
distinct outgoing rows. The entropy and rate depend on history depth.
`noiseEnergy_le_of_alignmentGood` controls the relative root by up to
eight nearby face checks and one smooth outgoing check. The auxiliary
labels sum to the original density, have a volume-uniform information
bound and have an explicit price under the pinned normalized law. The
manuscript charges mixed face and outgoing marks at fixed boundary by a
finite exterior factor, with the original factor restored and differentiated.
[WilsonMatchedOverlap](WilsonMatchedOverlap.lean) checks the full
quadratic minimizers and strict positive fourth-order pressure
coefficients for two overlapping current slabs, their union, and
their intersection. The compact Haar comparison in the manuscript
uses the original matched ratios and exposes a high-order moment
obstruction in the actual common exterior law.
[WilsonHistoryCollarConcentration](WilsonHistoryCollarConcentration.lean)
proves `classical_pinned_potential_le` for arbitrary retained and held
data, including selected pins. The bound uses the action excess above
the pinned classical minimum and the exact boundary load from the
full-Haar moment. `capped_pinned_local_exponential_moment_with_boundary`
keeps this moment budget after exact conditioning on free-root angular
caps. The first-generated analytic argument allows arbitrary holds
outside a fixed regular collar and every flat next holonomy. It pays
fixed-angle bad regions with a buffer and four declared responses using
the complete common source. In the nested slab calibration, positive
residual pressure persists at zero incremental exterior energy, so
retaining the outer-boundary charge is necessary for that comparison.
`classical_pinned_weighted_potential_le` charges an arbitrary weighted
selection at its largest weight times the action excess, keeping the
individual boundary loads. In [WilsonMatchedCollar](WilsonMatchedCollar.lean),
`matched_log_ratio_abs_le_of_conditioned_defect` uses guard probabilities
and conditional mean defects under the two normalized weights to bound
the log of the original uncapped ratio in absolute value. The analytic
application pays the nested ratio with two regular collars in the
original sourced posterior. At the original thermal angle, Haar
stationarity gives a normalization price per root tending to zero
for thermal holds in a logarithmic collar. This pays buffered physical
bad cells at the first generated step for all flat next holonomies.
The declared response bounds allow arbitrary distant holds. Exact
pairing with the reference marginal pays touching rough roots in a
single enlarged region. In [WilsonAnnularComparison](WilsonAnnularComparison.lean),
`abs_log_trialPartition_sub_le` passes a pointwise rectangle to the three
trial-relative partitions. `integral_mul_conditional_source_le` pays a
bounded conditional probability using the marked exterior law's own
selected-set moment. In the first-generated analytic application the
joint occupation of old angular failures and rough current roots pays
paths between two paired regions. The averaged absolute bound includes
four ordered responses and decays exponentially in their separation.
The smooth ratio estimate also allows globally thermal retained plaquette
chords and fixed thermal current pins. The connected supported
reconstruction and full signed reserve remain open.
[GaussianBlockWeakening](../../ProbabilityTheory/GaussianBlockWeakening.lean)
bounds affine quadratic insertions after compatible block weakening by
the selected mean energy and the original row covariance trace. The
paper keeps the Wilson and cutoff factors in their fixed rooted
coordinates and bounds the cold insertions in the regular fiber's
exact affine representation.
The same module checks the geometric Taylor sums with a single
distinguished read. The analytic first-generated cap-restoration
expansion keeps every active mask, held and retained read, with a
weighted row through four responses. Its regularity guard is a
thermal halo of the free set. The exact completed-reference divisor
is retained. For the smaller common thermal tube about flat retention,
[`log_matched_affine_gaussian_ratio`](WilsonMaskedReferenceCovariance.lean)
keeps the determinant and affine shift relative to that divisor.
The paper proves a supported regular scalar comparison and attaches
it to the smooth physical angular gas. The connected densities keep
the original rough Haar variables. Their four-response row gains an
exponential factor for components carrying a physical mark. The
fluctuating rough guard and full signed reserve remain open.
[MaxwellAveragedReflection](MaxwellAveragedReflection.lean) proves
that the full-cell block intertwines a coarse coordinate reflection
of parameter `a` with the fine one of parameter `2a+1`, with
orientation reversal on that direction's links. Every complete
quadratic history cost is invariant. The manuscript uses this
symmetry and the axial minimum to bound the mixed response of an
actual forward single-plaquette source to distant regular pins
from below. Its Gaussian minimum shift is kept in the reference.
The paired comparison has an analytic four-response bound at
fixed history length on logarithmic volumes.
[WilsonAnnularComparison](WilsonAnnularComparison.lean) bounds
relative marked masses from an annular logarithmic rectangle
and restores the common cap with its relative missing masses.
The manuscript uses this bound for exact older Haar integration
with arbitrary distant retained values and a locally regular
annulus. It controls four paired thermal pin responses at the
frozen source rate for one patch, including the stated one-face
Haar substitution for a cutoff on pinned letters. The analytic
ratio bound for disjoint guards includes the exact source and
reference tails and is uniform in the number of guards.
The module also bounds the normalized Gaussian source moment after
subtracting its prescribed mean charge, and bounds the charge by a
second source moment. The manuscript applies these estimates to the
actual two-step law for touching bad cells in a common guard. It
controls four ordered responses of the supported compensated density
and integrates the compensating charge under the actual sourced pin law.
[WilsonReverseGuardedSource](WilsonReverseGuardedSource.lean) preserves
the compressed logarithmic Hessian reserve at thirty-two times the
frozen spatial rate for up to four actual normalized kernels. The
manuscript uses the estimate for source entropy under the full
three-kernel reverse law with the next field fixed and with arbitrary
thermal current-root holds. It retains the exact joint minimum shift.
The even-odd axial slope in `WilsonAxialBoundary` gives a one-face
order-`p^2` shift at equal thermal radii.
[WilsonShortHistoryPrecision](WilsonShortHistoryPrecision.lean) proves the
joint classical precision bound `1/4000000000` for three width-four
kernels, at every flat retained field and for all three colors. It checks
the halo arithmetic at the unchanged spatial and support-size weights.
The manuscript uses this result analytically for the supported inverse,
determinant and true joint minimum at sufficiently small curved retention.
It proves relative angular tails in the actual sourced Haar law with small
current holds. The flat gap also pays `2 * uniformConditionalRate 4` times
current mass with a separate full-history mass reserve.
[WilsonPhysicalWindowCompensation](WilsonPhysicalWindowCompensation.lean)
bounds the product of the frozen physical cutoffs with curvature compensation
across overlapping windows. The manuscript proves the connected log
normalization under the full three-kernel law at globally regular next
retention and thermal holds. Its integrated selected Hessian is at least
`beta * uniformConditionalRate 4` times selected mass. Literal good cutoffs
admit the same connected comparison with the stated center margin. In the
general class the physical mean charge stays in the exact source ratio.
[WilsonLiftedReferenceMatching](WilsonLiftedReferenceMatching.lean)
proves uniqueness of an absolutely summable lifted row from its torus
sums, a quadratic ordered endpoint gauge bound and the spatial inverse
budget. The manuscript uses these for the two older kernels to match the
classical force to quadratic accuracy in the curvature radius. The actual
and completed-reference uncut partitions on a common free region match
after division by the aligned trial factor at globally regular next
retention. A flat-pin example has a raw bad-cell sector whose probability
tends to one under that fixed-next law. The retained kernel deviation
has a thermal price in the joint law. Averaging over the actual exterior
pays the raw regional quotient and four ordered responses on the thermal
event. The second Wilson source bounds the exact minimum charge.
[WilsonAxialBoundarySmoothing](WilsonAxialBoundarySmoothing.lean)
checks the global half-threshold slope budget while keeping the affine
slope within `1 / (3 * R + 2)` of one half. The analytic pinned
example removes boundary cutoff loss even on the turning slices.
[`GaussianConditionalPeaks`](../../ProbabilityTheory/GaussianConditionalPeaks.lean)
checks that translating a symmetric Gaussian event costs at most half
the precision energy of the shift in the log probability. Applied
analytically with an alternating-slice cochain, this gives a connected
volume-order raw birth and excludes a surface-only payment for its
literal forward quotient. A fixed margin in the axial fixture restores
a positive exponential price. The reflected slab mode and pinned
alias-pair lemmas support a different analytic family in which
transverse modes raise the interior normal curvature above the cutoff
at any fixed exterior chord margin. For the actual one-kernel law
and the specified wrapping free slab the marked Haar quotient of a
connected core tends to one with the same regional reference normalization.
The axial Dirichlet maximum principle and slab slope estimate bound
the separate responses of two distant pin planes from below. The
analytic application has an algebraic mixed response of a single
original physical cutoff at strictly regular held data. The quotient
and its matched reference both carry that response.
[WilsonRegionalReserveDebit](WilsonRegionalReserveDebit.lean)
bounds the literal bad factors by the selected physical source and
pays the two adjacent-scale face sums from the exact older cost
and local outgoing kernel rows, uniformly in the older depth.
The manuscript keeps the completed-reference source ratio, with its
order-`p^2` lower bound and inverse-power mixed response. At three
kernels a regular annulus pays larger excursions through four
thermal responses on the same regional variables.
[WilsonAdjacentSource](WilsonAdjacentSource.lean) controls mixed sources
at adjacent levels by the union of their current and backward face
sets. For the actual second marginal it also keeps the selected winding
source. In a common guard the analytic reference comparison and debit
moment pay joined marks at the original cutoff, through four ordered
responses under the actual exterior law. The exterior-averaged price
extends to a finite collection of disjoint guards with a joint
normalizer.
[WilsonSourceSeparation](WilsonSourceSeparation.lean) preserves every
periodic linear curl when pinning the coordinate cycles and bounds a
distant entry of the neutral row and its square-source determinant.
The analytic Haar comparison for winding and contractible masks with
the contributing next rows integrated gives a polynomial lower bound
on the joint source normalization even at flat pins. The shared
determinant survives subtraction of separate classical minima and
single-source costs. A trace upper bound controls the unweighted
crossed source row under the stated covariance reserve.
[WilsonVaryingTrialSource](WilsonVaryingTrialSource.lean) checks the marked
link reset and the original cutoff price in the actual outgoing average,
given an upper bound on the uncut denominator ratio. The analytic
comparison supplies that bound with overlapping local guards and
arbitrary farther retention at the second Wilson marginal. The four
ordered responses use the same reference. A strict classical trial forces
the reverse uncut denominator ratio to grow exponentially at fixed
geometry. The exact rational trial and analytic Haar transfer give this
obstruction at flat outgoing fields, including volume-uniform repetition
and localization to a cube. The actual marked activity of that family has
a volume-order price through four responses.
`joint_fractional_boundary_source` controls rooted displacements and
retained face potentials under the joint two-incoming, one-outgoing law
with the exact winding-tilted prior. The analytic pressure bound charges
distinct face marks across arbitrary overlapping masks and retains each
actual and completed-reference divisor. The bad-branch score bound in
[WilsonFieldPartition.lean](WilsonFieldPartition.lean) pays the original
mass-weighted mean contact and variance in the guarded exterior average.
[`WilsonSeparatedSourcePressure`](WilsonSeparatedSourcePressure.lean) checks
the buffered flat-retained tail under any nonnegative local weighting, the
exact pair masses for four corners, the forced-window path budget and the
separated winding debit. Analytic replica switching with the complete
winding labels gives a spatial estimate for the weighted mixed physical
source pressure at fixed regular retention, with arbitrary reset masks
and four ordered outgoing rotations.
The same module verifies the one-copy marginals of replicas that
share cutoff labels and the normalized score bound with the cutoff
difference inside the connected term. The manuscript obtains a
spatial score estimate after averaging the original label histories
at three kernels and bounds their summed variance at globally
thermal fixed data by a Haar translation.
[`WilsonCapInterface`](WilsonCapInterface.lean) checks the exact
winding-pair cancellation at a shared free profile, the complete
support-weighted winding row and a log partition bound under a
common base measure. A forced-seed refinement of `SeedClosure`
keeps exact sector weights. An analytic fixed-cap comparison uses
these inputs at three kernels, allowing distant rough holds and
retaining exterior cutoff contacts.
[`WilsonRetainedOccupation`](WilsonRetainedOccupation.lean) pays a
fractional source and local curvature debit under the exact third
outgoing law. The exact attached sectors and finite weighted shape sum
are in [BoundaryExcursions.lean](../../Combinatorics/PolymerGas/BoundaryExcursions.lean).
An analytic application pays attached angular excursions and their
window-tested four-response sum in the actual marked Haar average,
keeping the uncut trial denominator.
[`WilsonSeparatedSourcePressure`](WilsonSeparatedSourcePressure.lean)
transfers local-probe bounds to exact held profiles and proves the
change-of-mask density identity. It checks the squared likelihood
moment when the observation reads the entire tilt and the strictly
positive quadratic cost of a moving minimum. The analytic application
at three kernels bounds the centered log likelihood by the number of
free current roots with thermal guards, uniformly over complete source
selections. A one-root example with flat retention shows why the
exact conditional minimum cost is needed. The same module checks
the normalized projected likelihood with hidden source reads and
the exact second-moment residual of the projection. At three kernels,
the analytic comparison across a thermal annulus screens the full projected
likelihood through four ordered responses, including when the observed
links are rough. For thermal profiles the exact minimum has a
branch-independent finite-difference comparison.
[`WilsonReplicaChart`](WilsonReplicaChart.lean) proves local cap
activation bounds with arbitrary distant retained fields and holds.
The actual third marginal pays the bad retained faces encountered
by a connection path. Analytically this retains four spatial
responses of the uncut moving normalizer with only a local guard
and bounds the total discarded covariance through three kernels.
`exists_regionalCap_stationary_center` gives an interior stationary
minimum for the exact cap with its Haar Jacobian. Its curvature and
small pin premises apply only on the interacting collar, with the
stated displacement margin. The paper prices the associated thermal
angular labels jointly with rough retained face labels at three kernels.
[`WilsonShortHistoryPrecision`](WilsonShortHistoryPrecision.lean)
proves the exact Chebyshev inverse series for each padded free block
with spectrum in `[1/8000000000, 256]`. Its degree is `10^8` and its
weighted residual row is below `exp (-20)` with the stated endpoint
and halo counts.
[`FiniteRangeChebyshev`](../../ProbabilityTheory/FiniteRangeChebyshev.lean)
checks exact agreement of the polynomial rows when the local matrix
and mask data agree. The paper uses these results to bound the nonlinear
cap pressure at three kernels and zero source, uniformly over masks
with thermal collars and through four ordered responses. The analytic
thermal-cap comparison includes the complete current source. It gives
a signed reserve in the uncut three-kernel posterior for
polynomially bounded selected sets near regular retained fields,
with arbitrary distant inputs.
[`WilsonDenseCutComparison`](WilsonDenseCutComparison.lean) checks
the change of contact minus covariance under a single cap and the
sum of exponential tree weights on three anchors. Analytically,
uniform covariance of the partially capped laws makes cap restoration
summable through four thermal responses. A thermal collar of the
whole free and selected region gives an uncut signed reserve of
`beta*gamma/2` for arbitrary sizes of both regions. The connected
activity norm with rough retained fields integrated remains open.
The same module checks the normalized marked-mass comparison with a
capped reference comparison. [`WilsonRegionalReserveDebit`](WilsonRegionalReserveDebit.lean)
bounds the physical face source by its reference and squared ordered
link displacements. The analytic application at a fixed next target
gives an uncut completed-reference price through four ordered responses,
under a local thermal halo of the free mask and a smaller threshold near
the marks. Both older Haar layers are integrated with the complete winding
source and physical tilt retained. The test-window price leaves literal
exterior support summation open.
[`WilsonAnnularComparison`](WilsonAnnularComparison.lean) checks the marked
density comparison with separate exact reference partitions. The analytic
screening argument uses the full pair Haar law to bound crossings of an
arbitrarily wide regular annulus, then transfers this rate to changes in the
normalized marked density and four local responses. The mixed-difference
lemma in `WilsonDenseCutComparison` shows that only terms reading both
boundary edits contribute to the corresponding support test.
[`SeedClosure`](../../Combinatorics/PolymerGas/SeedClosure.lean) bounds
forced angular sectors with both collar and free caps retained. It also
checks the exact short pressure split. On a thermally held free region
the analytic restoration of the angular caps gives a connected,
support-weighted pressure series through four ordered responses.
Its signed Hessian correction is bounded by the stated angular debit.
The completed reference has a positive plaquette coefficient after both
sources and keeps its literal winding squares. Lean checks the split,
the relative square bound and the discounted shell sum in
[`WilsonRegionalReserveDebit`](WilsonRegionalReserveDebit.lean).
The analytic full-Haar estimate bounds joint angular tails with arbitrary
distant pins and the cap correction per free root. It gives a two-sided
scalar normalization bound with the actual trial factor.
[`WilsonMaskedReferenceCovariance`](WilsonMaskedReferenceCovariance.lean)
checks determinant and covariance identities with independently chosen
older and current masks, and proves the older mask change for disjoint
enlarged releases. The analytic masked Schur comparison gives the
capped reference pressure with rough distant pins. It yields supported
reference cap restoration with a four-response row bounded by
`C*beta^(-2)`. The affine Gaussian subtraction keeps the older force in
the shifted current force. [`WilsonAnnularComparison`](WilsonAnnularComparison.lean)
checks averaging with the exact uncut older trial law. The analytic
regular comparison gives a supported bulk row `C*beta^(-1/4)` through
four responses and a scalar bound on the exterior remainder, with the
original trial cap probability present. The same Lean module checks
the relative failure-probability bound under an annular comparison.
The analytic application screens the exact exterior cap and tilt
responses through order four across a shared regular annulus.
[Replica switching](../../ProbabilityTheory/ReplicaSwitchingMeasure.lean)
keeps the mark envelope inside the connected probability.
`disconnected_cut_permutation_sum_zero` checks cancellation under
independent uniform replica permutations. At prescribed rough footprints
with thermal terminal collars and fixed inner cutoffs, the analytic
application bounds all four ordered cap responses using the occupied
physical labels in the actual retained average and the exact conditional
normalizers.
For isolated reverse cores, `complete_affine_source` keeps the full
quadratic source Hessian and computes the change of minimum.
`log_real_affine_source_moment` gives the remaining determinant.
The analytic full-Haar bound prices a marked core through four
responses with its affine debit explicit. The debit has a signed
Hessian bound of order `v*beta` in the same thermal collar. On the
alternating reverse fixture the exact three-kernel center has a chord
of order `63*theta/53`, and the raw normalized mass tends to one.
A pinned toron gives the same limit at a flat next field and with all
wholly held plaquettes flat.
The fixed-mask exterior average has an analytic four-response raw
price for logarithmically bounded total source load, using
`fine_source_envelope_le` under the exact two-source law.
The original third Wilson marginal pays the localized cutoff debit
with arbitrary source spans in the reverse conditionals.
`outgoingLaw_eq_withDensity` keeps the exact normalized outgoing
density ratio. `compensated_joint_cutoff_le` keeps the fully tilted
joint law and inserts a compensating retained curvature factor into
each physical label. The analytic bound is summable over rooted
connected labels and pays four ordered responses on a broad thermal
guard with the literal core divisor. `three_kernel_restoration_reserve`
leaves at least `7/8` of the classical history action after restoring
these factors and including both current sources. The Gaussian
matrix bound `mixed_covariance_row_le` gives a total mixed source row
of at most `135` for one retained plaquette in the identity-background
tangent law. [SU2WilsonAveragedKernelLikelihood](SU2WilsonAveragedKernelLikelihood.lean)
computes the exact fractional likelihood moment of two compact kernels
and gives its radial and angular budgets. Applied to the two actual
reverse conditionals at a shared retained field, it gives an analytic
local likelihood bound for one sourced reverse and unmodified forward
update from the original third marginal, uniformly in source span.
Unit radii still allow a growing likelihood cost on an actual
plaquette with differing center holonomies. The three-kernel
identity Gaussian law has spatially weighted mixed covariance rows
and an absolutely summable update tail with constants independent
of volume and both source masks. Lean verifies the weighted covariance
and increment estimates and the exact time-weighted spectral sum in
[GaussianSourceTrace](../../ProbabilityTheory/GaussianSourceTrace.lean).
The gradient projection and fractional inverse estimates are analytic.
The stationary sourced mass after restoration and the signed compact
sector sum remain open.
[SU2WilsonOutgoingInfluence](SU2WilsonOutgoingInfluence.lean) gives the
normalized law after the retained curvature tilt shifts a one-link
quaternion center. Its inverse-length Lipschitz bound gives an analytic
influence row at most `6/23` at `β ≥ 1024` on links with path mean at
least one half, for plaquette weights in `[0, 1/72]` and arbitrary
outgoing pins. For `β > 0`, the outgoing thermal mark and the
normalized local source increment are bounded for every current
field by a spatial load on its actual Wilson plaquettes when the
total outgoing weights stay in `[0, 1/72]`. An explicit
central sign field makes every path mean zero and defeats a
pointwise all-center influence contraction.
For a width-four link kernel with path mean at least one half,
the same Lean module bounds the normalized thermal moment under a
continuous source change of at most
\(\beta(bd+d^2/8)\) from its polar center at chord distance \(d\).
The paper uses this to bound the actual one-step log partition
increment at fixed preceding field, with the full ordered winding
source and physical source in the denominator. The added physical
weights range over \([0,1/4096]\). The bound charges
\(3840\log(5/2)\) per unit weight plus a spatial load on preceding
curvatures. Integrating across the preceding field leaves the
normalized moment under the marginal proportional to
\(W_1(X)Z_{\lambda,0}(X)\). It retains the induced source
\(Z_{\lambda,0}\) from both current tilts. An explicit preceding
field with zero means on two edges of a sourced face gives a
second derivative at most \(-4\beta^2\) along a bounded-support
curve for sufficiently large \(\beta\), with all current links
integrated. The example lies in the large-field region.
The same Lean module computes the derivative of the normalized
tilted link partition as the difference of the two source scores,
and bounds a finite change of the sampling law by source
oscillation. An additive source allowance costs only the
corresponding positive exponential factor in the chord moment.
With the previously selected \(z_*\leq\kappa/64\), the analytic
comparison uses the force at regular means and the oscillation
at small means to transfer a local curvature increment through
both averaged kernels. It leaves the exponential moment under
the finest marginal proportional to \(W_0 Z^{\mathrm{fine}}_{\lambda,0}\).
The induced factor can break reflection invariance for a single
physical source, even at the original Wilson scale.
[WilsonErasureCutRestoration](WilsonErasureCutRestoration.lean)
bounds the mean under the actual normalized finest cavity by
its classical minimum shift and a Haar entropy charge
\(|I|(5/2+16\log(1+54\beta))\) for the free links. The
finest-law moment reduces to an average of this shift under
the actual sourced exterior marginal. An explicit constant-flux
exterior forces a shift of order \(\beta\) on any fixed-size
cube, even with a nonzero allowed integrated source.
The same module checks the normalized mean bound when the
perturbed cost has a quadratic lower comparison with a linear
force. For the actual two-kernel source, a three-interval
cavity absorbs the distant curvature reads with coefficient
below \(10^{-38}\) in the finest-law moment. The remaining
boundary term is the mean squared chord of explicit based
holonomies in the sourced exterior law.
A rational Cartan trial has force in
`(19/100, 1/5)` per cell at erasure parameter `987/1000`. An analytic
localization integrates both conjugate neighborhoods over full group
variables and gives a log response at least `beta*abs(h)/8 - log 2`
on that part of the face fiber. The estimate for the unrestricted
fiber retains the normalized mass of the two neighborhoods.
Summing the squared relative edge distance over the strip also
gives a cubic holonomy cost for the actual cut law. A rim of chord
`a` persists for order `a/(n*theta)` layers, where `n` is its edge
count. With the simultaneous exponential moments and the marked
tilt bound, this pays large amplitudes in the normalized Wilson
comparison. The auxiliary compact Haar chain in the paper
has long moderate paths at bounded pressure from a linear
boundary force.
A rectangular filling gives the sum of its ordered face chords,
and a complete planar slice within `q` steps bounds the initial
square rim by `16*(q+1)*theta`. `CutoffAvoidance` checks the
shared-label sum and the marked bound with the common squared
partition. The full-law application sums the unheld cutoff labels
and their first four ordered cutoff contacts.

[WilsonWindingPeriodic.lean](WilsonWindingPeriodic.lean) selects
any residue class of the complete winding Fourier coefficients on a
shifted grid. The period-two formula keeps the four adjoint transports
in order. A second rational trial, certified with interval arithmetic,
has noncommuting plaquette holonomies and a lower cost at the same
six flat faces. A regional substitution bounds the actual normalized
mass of the specified Cartan windows by `exp(-beta*b^4/16)` uniformly
in the exterior. Normalized mass of the competing force sector remains
an input to the unrestricted path estimate.

[WilsonHistoryCollarConcentration.lean](WilsonHistoryCollarConcentration.lean)
controls local sources under the full actual history posterior at any
flat retained field, including flat holonomy. A configuration of large
rooted potential has a surrounding shell with small exterior potential
relative to its interior. The exact regional law cancels remote factors.
Upper and lower integrals in the same Haar variables give a thermal
volume ratio. A sum over the first such shell pays only the cardinality
of the source support.

`flat_current_winding_source` gives
`log E exp(rho_alpha*beta*E(k,T)(U)) <= H(alpha,j)*card(T)` for the
coarsest eliminated field U after j+1 actual integrations.
The rate `rho_alpha=min(1,localHistoryCoercivity(alpha))/(4*energyUpper)`
precedes volume, history depth and source index. The entropy and coupling
threshold depend on j. The unsourced and allowed tilted costs attain zero
at the aligned flat reference.
`first_generated_flat_bad_source` retains the physical mask and full
winding source at the frozen rate, with the literal first generated
current partition as denominator.

`integral_pinnedLaw` identifies the mixed Haar/Dirac reference with the
actual normalized integral over the complementary variables. For any
pinned set P with `beta*potential(b_i)<=u`, the pinned source and
bad-pattern theorems add at most `upperCoefficient(alpha)*u` to the
shell entropy per coordinate. Aligned pins preserve the constants. The
rate of `pinned_flat_winding_source` remains independent of depth.
`pinned_flat_potential_tail_boundary` charges these pins only inside a
buffer of width `4*R`. With `c=fixedNoiseRate(alpha,j)`,
`eta=shellSpatialRate(alpha,j)` and `delta=2*shellVolumeHalfRate(alpha,j)*exp(-2*eta*R)`,
the exact conditional law bounds the tail at total potential `t` by
`exp((2*B+1+beta*c*delta/4)*card(S)-beta*c*t/4)` where
`B=pinnedShellBudget(alpha,j,u)`. The fixed potential-density threshold
`theta` uses `shellBufferRadius(alpha,j,theta/2)` independently of beta.
The retained field is flat, the constants depend on history depth,
and pinned values beyond the buffer are arbitrary.
`integral_fiber_group` identifies the exact complementary log law at
identity for arbitrary prescribed logs and `integral_zero_fiber_group`
recovers the aligned case. Its root mass has source rate
`logSourceRate(alpha,j)=fixedNoiseRate(alpha,j)/32`, so
`mean_badProfile_zero_fiber_thermal` pays the bad input profile in that
same law. The completed reference quotient, nonflat retained fields and
score variance remain open.

[WilsonGeneratedSourceEntry.lean](WilsonGeneratedSourceEntry.lean) pays
source entry under the FULL first generated marginal of the actual Wilson
law. With bare beta>0, first width s>=4*beta and
`W1=coarseDensity(doubleIndex(n),s,wilsonDensity(doubleIndex(n),beta))`,
set `H1=1028*partitionCost+32`. The fixed existing source rate sigma obeys
`sigma*energyUpper<=wilsonRate/2`, so one use of exact transport gives

```
E_mu1 exp(2*sigma*beta*E(j,T)) <= exp(H1*card(T))
```

Both the short and complete integer-path references satisfy this bound.
`short_partition` retains W1 in both full Haar integrals. There is no
flatness, chart, exterior or Gaussian premise. The auxiliary factor two
is source slack; the physical beta and normalized kernel remain fixed.
The reference index j is not nonlinear integration depth.

Put `r=min(sigma*wilsonReserve/25231360,1/32)`,
`A=264*H1+256*r`, `P=16*A/r`, `c=r/16>0`. For p^2>=P the
source-marked physical bad-pattern integral, at potential threshold
p^2/(8*beta), is at most `exp(-c*p^2*card(B)+H1*card(Q))`.
For p>=0 this is chord threshold p/(2*sqrt(beta)), the cutoff onset.
The same bound prices rooted-noise patterns in the actual next joint law
with next width u>=4*beta, while retaining the source on its fine field.
Bad and source sets may overlap. Constants precede volume, bare coupling,
widths, reference index and sets. For the fixed implementing chain take
beta=betaStart and s=u=4*betaStart.

These are BULK integrals. They are not uniform conditional bounds after
fixing a retained field, nor regional reference-normalizer bounds or
four differentiated connected activities. Entry uses transport once;
later scales still require fresh source estimates from their actual
forms. No signed reserve or nonlinear source induction follows.

[WilsonReferenceScalar.lean](WilsonReferenceScalar.lean) splits the full
integer-winding reference exactly into transported vector and scalar parts.
The scalar row is a convolution of Wilson plaquette potentials: conjugation
removes every connector from its real component, without dropping windings.
Its clipped/tail decomposition retains both scalar cross terms.

Put `u=WilsonGeneratedSourceEntry.wilsonRate`,
`H=WilsonGeneratedSourceEntry.entropy`, `E=energyUpper`,
`delta=u/(8*E)>0` and `C=64*E*(H+1)^2/u^2`.
For `beta>=C/16`, `s>=4*beta`, every volume, reference index and selected
anchor set `T`, the actual full first generated law satisfies
`E_mu1 exp(beta*clippedScalar(j,delta,T)) <= exp(C*card(T)/beta)`.
The mark is clipped; the probability measure is unrestricted. The mark is
gauge invariant, and agrees with the uncut scalar reference when every
plaquette potential is at most delta. For any epsilon>0, the explicit threshold
`beta>=max(C/16,C/epsilon)` gives entropy at most epsilon per anchor.
The reusable [selected quadratic source theorem](../../ProbabilityTheory/SelectedQuadraticSources.lean)
uses no independence and has a polynomial constant in H. For `beta>=C/8`,
the marked version retains the raw complete winding-energy source at its
unchanged rate, with entropy `H*card(T)/2+C*card(S)/beta`; S and T may overlap.
These are value/source estimates; no cutoff derivative is asserted. The tail,
clipped/tail cross terms, fixed-retained collar payment and the remaining
actual/completed-reference quotient are not paid by this estimate.
Its reference index is not nonlinear depth; no generated-law induction or
signed reserve follows.

[WilsonKineticWindingSources.lean](WilsonKineticWindingSources.lean) pays
selected sources with every winding connector retained, at the unchanged
`sourceRate`. Its integer coefficient budget is at most `kernelBudget/4`;
the complete energy therefore obeys the existing `energyUpper` bound.
The fractional plaquette load has total at most `energyUpper*card(T)`.
For the original unconditioned Wilson law on side `2*(n+3)`, every `beta>0`
and reference index `j`, `initial_source` gives
`E exp(sourceRate*beta*integerEnergy(j,T)) <= exp(partitionCost*card(T))`.
`initial_mean` gives `E integerEnergy(j,T) <= partitionCost*card(T)/(sourceRate*beta)`;
`initial_short_source` covers the short reference. The index `j` belongs to
the reference, not to the probability law. General current-law versions
retain the selected Wilson-source premise under that same law.
`completed_regional_frozen_source` also inserts the frozen short source
under the completed reference and exact averaged kernel; it still assumes
flat retained fields and charges all integrated coordinates. The generated-law
source induction and signed reserve remain open.

[WilsonGeneratedRegionalJets.lean](WilsonGeneratedRegionalJets.lean) bounds
all ordered output responses through order four of the actual final Haar
integration by `[4*(s+1)]^length(w)` times its positive generated density.
The preceding positive history is arbitrary; its derivatives and depth do
not enter. Mixed and repeated links include every contact term.
`regional_prior_response` retains any nonnegative continuous regional weight
and prescribed positive denominator. Only the prior factor is differentiated.
At `s=4*betaStart`, `beta>=1`, `0<betaStart<=2*beta`, its fourth response divided
by `beta^2` costs at most `36^4*beta^2` times the undifferentiated integral.
`absorb_response_cost` and `logarithmic_window_payment` absorb this polynomial
cost in half of an assumed exponential bad-region price, with a support-weight
margin and one fixed choice of `p0`. The regional mass estimate, field-dependent
reference-normalizer/cutoff derivatives, spatial activity norm and signed
reserve remain open.

[WilsonReferenceBoundaryLocality.lean](WilsonReferenceBoundaryLocality.lean)
compares regional energy increments of the complete integer-path reference,
including winding terms, for exteriors agreeing within radius `R` of `S`.
With `eta=factorDecayRate/1024` and
`C=128*wilsonReserve*exp(2*eta)+6*exp(factorDecayRate/8)*pairResponseBudget 1+windingSupportBudget 0`,
the rectangular increment is at most `4*C*exp(-eta*R)*card(S)`.
Constants precede volume, reference depth and arbitrary group fields.

For `R>=12`, the actual normalized kernel contributes zero to that increment.
`conditionalWeight_eq` retains the complete reference times this kernel, for
all retained fields and real kernel parameters. The normalized regional Haar
ratio is at most `exp(4*beta*C*exp(-eta*R)*card(S))` for `beta>=0`.
`conditional_collar_expectation` replaces the remote exterior by identity
with cost at most `exp(card(S))` at the explicit logarithmic buffer.
`card_conditionalBuffer` bounds its size by an explicit constant times
`card(S)*(1+log(beta))^4` for `beta>=1`. The local exterior is unchanged.
The actual-generated-prior comparison, local collar payment and signed
reserve are still obligations; the reference is not a proved generated law.

[WilsonReferenceTruncation.lean](WilsonReferenceTruncation.lean) truncates
integer Fourier rows before squaring, preserving a continuous gauge-invariant
positive energy and the Wilson reserve. The original ordered connectors
retain every winding. For the coordinate cube of radius `N`, each positive
term has support radius `4*N+4` and cardinality at most
`4+(2*N+1)^4*(4*N+4)`.

With `eta=factorDecayRate/16` and
`C=48*integerResponseOrder(1)*coefficientBudget^2*exp(3*factorDecayRate/16)`,
`regional_tail_increment` bounds the change of the exact full-minus-truncated
energy between fields agreeing off `S` by `C*exp(-eta*N)*card(S)`.
Constants precede volume, reference index and arbitrary group fields.
The global tail can be extensive; only its regional increment is bounded.

`conditional_ratio_truncated` and `truncated_ratio_conditional` compare the
two exactly normalized Haar laws containing the same implementing averaged
kernel, with cost `exp(beta*C*exp(-eta*N)*card(S))` for `beta>=0`.
At `N=ceil(log(1+C*beta)/eta)`, the cost is at most `exp(card(S))`.
`conditional_ratio_common_cutoff` and
`conditional_expectation_common_cutoff` retain an arbitrary identical
positive continuous factor in both laws and compare the same nonnegative
continuous insertion. Thus a generated interaction need not be discarded;
no bound or preservation theorem for that interaction is supplied.
Local partition payment, overlapping-region allocation, retained debits,
fine-boundary/cutoff responses and the signed reserve remain open.

[WilsonRegionalBoundaryPayment.lean](WilsonRegionalBoundaryPayment.lean)
prices the physical bad-cell mask with an arbitrary rooted exterior and a
flat retained field, including nontrivial flat holonomy. Let
`a=wilsonReserve/65544`, `b=512*referenceUpper+2`, `h=8*log(4*b/a)`.
For `beta>0`, `4*beta<=s<=8*beta`, `t<=1/2`, `p>0`, and continuous
`E,F` satisfying `0<=F<=E` and `wilsonReserve*S_W<=E<=referenceUpper*S_W`,
`thermal_bad_source` bounds the source-weighted bad-mask integral divided by
the identity-exterior reference partition by
`exp(h*card(S)-a*p^2*card(B)/16384-beta*a*exteriorMass/4)`.
Here `S` counts integrated root coordinates and `B` counts physical bad cells.

`ratio_mul_conditional` retains the exact boundary partition ratio;
`reference_ratio_eq_kernel` identifies both integrals with the actual
normalized averaged kernel. `wilson_thermal_bad_source` uses the actual
Wilson starting action. `completed_thermal_bad_source` includes the complete
integer-path reference and selected winding source at every reference index.
`completed_fixed_kernel_bad_source` keeps `s=4*betaStart` throughout the
comparable-coupling window. The exterior cost is charged once. The local
Wilson estimate below removes remote factors; allocation to connected
activities and later generated-prior comparisons remain open.

[WilsonRegionalLocalCost.lean](WilsonRegionalLocalCost.lean) selects actual
Wilson/kernel factors touching integrated root coordinates `S`, their local
noise-reconstruction witnesses, and all plaquettes anchored at bad cells `B`.
The factor count is at most `332*card(S)+16*card(B)`; the rooted support count
is at most `10957*card(S)+528*card(B)`. Pure boundary witnesses are retained. The kernel parameter is `s=alpha*beta`.
For `beta>=0`, `alpha>=4`, the selected cost controls
`beta*sum_{i in S} potential(u_i)` with constant `25231360`.

`fixedCost_split` separates the complementary remote cost exactly.
`local_expectation_eq_actual` identifies the resulting conditional law with
the actual Wilson-plus-normalized-kernel law. `localWeight_collar` proves
finite rooted support dependence. Local coercivity is proved from local
witnesses before cancelling the remote factor.

For `beta>0`, `4<=alpha<=8`, `t<=1/2`, `p>0`, and continuous
`0<=F<=localAction(U_xi)`, `local_thermal_bad_source` proves

```
integral exp(t*beta*F)*physicalBadMask*localWeight_xi / localPartition_1
  <= exp(2*beta*retainedAction + h_local*card(S) - p^2*card(B)/32),
h_local = 8*log(4*514*25231360).
```

The constants precede volume and arbitrary retained fields, exteriors and
sets. The cutoff is `p/sqrt(beta)`. `retainedAction` is the local Wilson
action of `referenceLift V`; it vanishes at every flat retained field,
including nontrivial flat holonomy. `actual_local_thermal_bad_source` uses
the concrete maximal local Wilson source and identifies the left side as
the exact local boundary/reference ratio times the actual conditional
insertion. `fixed_kernel_calibration` retains `s=4*betaStart` throughout the
comparable-coupling window.

The nonflat retained debit is unpaid and may exceed the kinetic reserve.
Entropy counts all integrated roots; overlapping boundary witness costs
must be allocated compatibly. The complete integer-path reference tail now
has the normalized truncation comparison above; its local cost and later
generated priors still require estimates. These are not
uniform small conditional bad probabilities at arbitrary boundaries, and
no spatial activity summability or signed reserve is concluded.

[WilsonNormalizedResponse.lean](WilsonNormalizedResponse.lean) differentiates
actual normalized conditional densities in the next retained output field.
For `s>0`, arbitrary positive continuous incoming density and continuous means
of norm at most one, `conditionalDensity_response_bound` proves
`abs(D_w pi)<=a_k*[4*(s+1)]^k*pi`. `conditionalDensity_response_L1` bounds
`integral abs(D_w pi)` by `a_k*[4*(s+1)]^k`, for ordered words of length `k<=4`, with
`(a_0,a_1,a_2,a_3,a_4)=(1,2,6,26,150)`. Every denominator derivative is retained.
[OrderedQuotientJets.lean](../../Analysis/OrderedQuotientJets.lean) supplies the
reusable ordered quotient identities and bounds, preserving word order.

`conditionalDensity_mark_response` retains the actual mass of a nonnegative
continuous input mark. `transported_mark_response_bound` bounds its true
transported derivatives; `transported_mark_eq` identifies the integral with
the exact ratio of mixtures. Marks here are independent of the output field.
`chain_conditional_response_bound` covers any finite positive generated
prefix. `reference_conditional_response_bound` covers the complete winding
reference times the actual normalized kernel, with its regional Haar
normalizer. Constants precede volume, depth and boundary data.
At `s=4*betaStart`, `beta>=1`, `0<betaStart<=2*beta`, the fourth-response L1
norm divided by `beta^2` is at most `251942400*beta^2 = 150*36^4*beta^2`.
These are retained-field derivatives with the fine exterior fixed.

`quotient_restriction_response_bound` transfers a small removed mass and
its ordered derivatives through the full and restricted quotients.
For the negative log partitions, `neg_log_restriction_response2_bound`
retains both signed terms and gives `12*C^2*epsilon` when the restricted
partition is at least half the full one and the raw contact bounds hold.
The Wilson application uses the common normalization after summing
unheld labels and pays physical marker derivatives by the same birth
witnesses.
Fine-exterior/cutoff derivatives, a same-law small bad-region mass, spatial
activity summability and the full-Haar signed reserve remain open.

[WilsonReferenceInterfaces.lean](WilsonReferenceInterfaces.lean) controls
selected-reference sources across a region on the complete SU(2) field
space. Let `delta=factorDecayRate`, `D_1=pairResponseBudget 1`, and

```
eta_I = delta/128 > 0
C_I = 128*lambda*exp(eta_I)+12*exp(delta/8)*D_1.
```

Before every torus, reference depth, source set `T`, changed-link set `S`
and pair of arbitrary fields agreeing outside `S`, `energy_update_decay`
proves `abs(E_(j,T)(U)-E_(j,T)(W))<=C_I*exp(-eta_I*R)*card(S)` when every
source anchor is at distance at least `R` from every changed link. Actual
ordered connector supports pay one extra path-length moment. Anchors
outside the region are retained even when their connectors cross it.

`generated_regional_log_source_decay` applies this bound to the full
iterated Wilson density, with both regional Haar partition functions
explicit. The subtracted exterior source is exactly `s*E_(j,T)(xi)`.
The remaining logarithmic source cost is at most
`abs(s)*C_I*exp(-eta_I*R)*card(S)`. The buffer
`sourceBuffer(s)=log(1+abs(s)*C_I)/eta_I` makes that cost at most `card(S)`.
There is no field-size, coupling-sign or exterior-regularity premise in
this interface estimate. For a thermal insertion `s=t*beta_j`, its
coupling dependence remains in the stated buffer. Nearby source terms,
unsourced connected bad-region prices, differentiated activities and the
full generated-law source comparison remain unproved.

The same module gives an exact nearby-source reduction under the actual
positive regional weight. `regional_source_split` moves the nearby tilt
into that weight; no source terms are dropped. With
`K_I=1+(1+log(1+C_I))/eta_I` and
`C_halo=1572864*exp(1)*K_I^4`,
`generated_thermal_source_local_reduction` uses the implementing kernel
`4*betaStart`, the actual Wilson-generated density at every finite depth,
and `0<=t<=sigma`, `0<=beta_j<=betaStart`, `betaStart>=1`. For
`s=t*beta_j` the nearby anchor set has size at most
`C_halo*(1+log(betaStart))^4*card(S)` and the centered remote logarithmic
partition increment is at most `card(S)`.

`thermal_sourceHalo_entropy_le_of_threshold` proves that an entropy `H`
per nearby anchor fits half of a `c*p^2*card(S)` budget for
`p=p0*(1+log(betaStart))^2` when
`p0>=max(128,sqrt(2*H*C_halo/c))`, `H>=0`, `c>0`. This pays the geometric
count; it does not prove the supplied nearby entropy. The separate
`exists_regional_source_minimum_comparison` retains actual minima over
the full regional group space. Both the logarithmic ratio and the minimum
shift differ from the same exterior source by at most the interface cost;
their difference is at most twice that cost. At the stated buffer this is
`2*card(S)`. The two regional Haar partitions remain explicit. Converting
changed-link cardinality to bad-seed cardinality, nearby source estimates,
activity derivatives and the fixed reference-normalizer ledger remain
separate obligations.

[WilsonRootNoiseBirth.lean](WilsonRootNoiseBirth.lean) gives local
reconstruction and unconditioned birth estimates for the actual current
rooted noise. Write

```
u_e(V,U) = gaugeFix(U)_e * referenceLift(V)_e^(-1)
a_e(V,U) = potential(u_e(V,U)).
```

`noise_rootLink` identifies `u_e(V,rootedSection(V,u))` with the independent
coordinate `u_i` at the existing `rootLink(i)`. The retained integration
still uses the normalized full sixteen-path kernel; the ordered two-link
reference is only a comparison field. `noiseEnergy_set_le` proves

```
sum_(e in S) a_e <= 25231360*sum_(p in T(S)) potential(U_p)
                   +64*sum_(l in parent(S)) softGap(V,U,l),
card(T(S))<=264*card(S).
```

This deterministic statement covers the full group space, including zero
path means. `weighted_noise_source_le` retains every nonnegative continuous
fine-field insertion and the actual fine/joint normalizers. If the CURRENT
fine prior has selected Wilson sources with rate `rho>0` and entropy
`H>=0` per selected plaquette, `current_noise_source_le` gives a noise
source with `r=min(rho/25231360,1/32)` and entropy `264*H+256*r`, whenever
`beta>0` and `s>=4*beta`. The premise concerns that same current prior; the
source rate is not propagated repeatedly through the kernels.

The original Wilson instance discharges this premise:
`wilson_root_source_le` has `r0=1/206695301120` and
`H0=264*Periodic.partitionCost+256*r0`. For every selected root set `S`,
`wilson_thermal_bad_root_pattern_le` proves

```
P(forall i in S, p^2<=beta*potential(u_i))
  <=exp((H0-r0*p^2)*card(S)).
```

For `p>=birthThreshold=sqrt(528*206695301120*partitionCost+512)`,
`wilson_thermal_birth_le` sharpens this to
`exp(-p^2*card(S)/413390602240)`. All constants precede volume, coupling
and selected sets. `wilson_bad_chart_pattern_le` also
controls the actual complement of each exponential-coordinate ball of
radius `0<r<=1`, with exponent
`(H0-beta*r^2/1653562408960)*card(S)`. The excluded logarithm point is
covered pointwise, without an almost-everywhere substitution.

For a CURRENT positive-reference source at rate `sigma>0`,
`current_reference_marked_noise_source_le` uses
`r=min((sigma*lambda/2)/25231360,1/32)` and retains a second reference tilt
`t*beta*E_(j,Q)`, `t<=sigma/2`. Its entropy is
`(264*H+256*r)*card(S)+H*card(Q)`. The corresponding full source-weighted
bad-pattern numerator is bounded in
`current_reference_marked_bad_pattern_le`. These are joint-law estimates,
with the retained field integrated. Rare selected patterns do not construct
connected activities or their reference partition ratios. The generated-law
source premise, fixed-retained regional normalization, differentiated
activities and the full-complement signed reserve remain open.

[WilsonFieldPartition.lean](WilsonFieldPartition.lean) implements the fixed
cell partition with the actual SU(2) plaquette holonomies. The reusable
[PolynomialCutoff.lean](../../Analysis/PolynomialCutoff.lean) proves that

```
P(t)=1-126t^5+420t^6-540t^7+315t^8-70t^9
```

extended by one on the left and zero on the right is `C^4`, with values
between zero and one and scalar contacts of orders zero through four at
most `2000000`. The joins are included. Its radial form is exactly
`P((4*norm(x)^2-theta^2)/(3*theta^2))` for `theta>0`, with the constant
extensions. It equals one for `norm(x)<=theta/2` and zero for
`norm(x)>=theta`.

For `0<theta<=1`, the actual plaquette cutoff has simultaneous
left-exponential-chart contact bound `1152000000*(32/theta)^k`, `k<=4`.
`orderedWord_cutoff_jet_bound` also treats explicitly ordered quaternion
words with arbitrary continuous linear tangent maps of norm at most one;
its bound is `1152000000*(4*wordLength/theta)^k`. Word order and repeated
links are retained. The six-plaquette good cell cutoff and its complement
have bound `(221184000000/theta)^k`. Thus at `theta=p/sqrt(beta)`,
`beta>0`, `0<p<=sqrt(beta)`, their thermally normalized contacts are at most
`(221184000000/p)^k`. Constants precede volume and background. A cell's
support has at most twenty-four links; the cutoffs are gauge invariant.

`sum_sector` sums the exact product of bad factors on `B` and good factors
on its complement over every cell subset. `generated_sector_reconstruction`
identifies its integral against the actual finite-depth generated density
and transported mark with the original normalized expectation. No sector
or generated normalizer is replaced.

`badMask_jet_witness` proves that a nonzero contact of the selected bad
mask, including order zero, still has a plaquette chord strictly above
`theta/2` in EVERY selected cell. All four contacts vanish on the closed
inner plateau, including its join. The witness payment uses the six
candidate plaquettes rather than choosing a witness during integration.

For any CURRENT positive density `W` satisfying
`E_W exp(sigma*beta*E_(j,T))<=exp(H*card(T))` for every selected `T`, with
`beta>0`, `theta>0`, `sigma>0`, `H>=0`, `t<=sigma/2`, the exact sector
numerator obeys

```
E_W [sector(theta,B)*exp(t*beta*E_(j,Q))]
  <=exp((6*H-sigma*lambda*beta*theta^2/16)*card(B)+H*card(Q)),
```

where `lambda=1/557568` is the proved positive-reference curvature
coefficient. For `theta=p/sqrt(beta)`, `p>0`, and
`192*H<=sigma*lambda*p^2`, `sector_thermal_source_numerator_le` gives
`exp(-sigma*lambda*p^2*card(B)/32+H*card(Q))`.
`exists_thermalContact_source_majorant` additionally constructs a
nonnegative continuous integrable majorant for the thermally normalized
order-`k` bad-mask contact times the same source. Its integral is at most

```
(221184000000*card(B)/p)^k
  *exp(-sigma*lambda*p^2*card(B)/32+H*card(Q)),  k<=4.
```

The last theorem also requires `p<=sqrt(beta)`. It supplies a majorant,
without a measurability or integrability assumption on the contact itself.
These results pay cutoff contacts from a current-law source premise. They
do not prove that premise for generated interactions, differentiate the
full action or regional reference denominator, or construct connected
activities. The complete ordered Lie-response/activity dictionary, the
full-complement signed reserve and generated-state preservation remain
open.

[WilsonPhysicalConvexity.lean](WilsonPhysicalConvexity.lean) checks the
convexity premise against actual four-dimensional Wilson fields. Put
`U0(x,t)=exp(I*(a+t*h(x2)))`, `U1(x,t)=exp(J*(a-t*h(x2)))` and
`U2=U3=1`. `profile_action_second` proves exactly

```
S''(0)=L^3*(-8*sin(a)^2*sum_z h(z)^2
             +2*sum_z (h(z)-h(z+1))^2).
```

The first term is a signed non-Abelian contact. The same curve is the
actual left-exponential group curve. Its direction is orthogonal to
all infinitesimal periodic gauge variations. Centered finite tents have
zero mean in every color, squared mass at least `R^3/4` when `L>=4R`,
and transverse energy at most `2R`; `sin(a)^2*R^2>2` makes the action
Hessian negative. The exact product-Haar Jacobian contributes at most
`64*exp(2)` times the direction's counting mass. With `0<=a<=1`,
`sin(a)^2*R^2>=4` and `beta*sin(a)^2>64*exp(2)`, the full logarithmic
Hamiltonian still has a negative second derivative.

`exists_thermal_quiet_negative_logHamiltonian` proves, for every
`r>0`, a finite witness on the implementing even fine torus with all
link logarithms at most `r`, zero-mean profile, every plaquette chord
at most `2/sqrt(beta)`, and negative Haar-inclusive curvature. It uses
`beta=1/a^4`. Thus small link and plaquette data alone do not pay a
positive kinetic Hessian for the full forward prior in this product
logarithmic chart. This does not refute the curvature-dual implication,
a variance inequality proved by another method, or the conditional
soft-kernel reserve. The nonlinear comparison to a rooted chart and
conditioning that fixes additional physical modes are separate statements.

[SU2WilsonAveragedThermalResponse.lean](SU2WilsonAveragedThermalResponse.lean)
computes the actual ordered four-link Haar moment and pays its leading
thermal correction. Write `q_i=mean(U,linkAt(p,i))`,
`r_i=max(norm(q_i),1/2)`,
`c=Re(product4(oriented(q_i/r_i)))` and `R=sum_i 1/r_i`.
For every `beta>=1/4` and positive continuous current fine prior `W`,
with the implementing calibration `s=4*beta`,
`calibrated_thermal_error` proves
`abs(beta*E_generated(phi_p)-beta*E_W(1-c+3*R*c/(8*beta)))`
`<=512/beta+16*beta*Pr_W(exists i, norm(q_i)<1/2)`.
The constants precede volume, the plaquette and the prior. All
center-dependent normalizers remain. The clipped quaternions define an
observable counterterm, not a replacement block or density; its leading
normalized thermal term is `3/2` at the flat fine field.
The bad-center probability is explicit and is not propagated here.
The result concerns a fresh coarse plaquette under forward integration,
not an original finest mark or a reverse fixed-retained covariance reserve.

[LatticeGaugeResponse.lean](../../Analysis/LatticeGaugeResponse.lean) gives
an independent Abelian Fourier calibration of a proposed relative-error
estimate. Its four-component Hermitian Laurent response annihilates forward
gradients and constants, obeys the real-field conjugation identity, and has
stencil radius three with coefficient rows bounded by `2*exp(3*eta)`.
Yet at the side-`n+3` torus phase and polarization `(0,1,I,0)` its quadratic
form is `2*sin(theta)`, while the Maxwell form is `4*(1-cos(theta))`.
No volume-independent Maxwell-relative bound holds, even after any positive
scalar reduction. This is not an actual generated SU(2) interaction or a
failure of its signed reserve. It shows that the comparison needs controlled
local gauge-invariant interaction data or another proved cancellation;
linear Ward identities and local row estimates alone do not suffice.

[WilsonGaugeAverage.lean](WilsonGaugeAverage.lean) supplies a norm-preserving
gauge completion of supported interactions. Product-Haar averaging preserves
each support, Haar centering and the exact reconstructed density, including
its separate invariant reference and vacuum. Arbitrary nonnegative support
weights retain their interaction budgets, including spatial tree weights.
Gauge-invariant field regulators retain the same bounds. At every prescribed
order, ordered left-rotation finite differences keep the same coefficient,
with all frames conjugated and repeated links retained. The constant is one,
before volume, support weights or order.

`chain_reconstruction_average` applies the construction to the actual
normalized averaged SU(2) chain, conditional on a supplied decomposition;
`wilsonRegulator_gauge` supplies physical plaquette regulators. The module
does not prove existence or smallness of the needed generated decomposition,
a derivative dictionary, or the nonlinear signed reserve. It removes a
potential loss from enforcing termwise gauge invariance. An extraction
condition imposed only on the Taylor jet at identity need not survive;
gauge-compatible extraction requires its own proof.

[WilsonLocalGaugeCurvature.lean](WilsonLocalGaugeCurvature.lean) proves
a concrete source-mass-to-curvature dictionary for supported gauge-invariant
interactions. The functions act on full SU(2) fields; the response probes
are flat-background profiles in one fixed Cartan color. A translated box
of radius `R<n+3` is contractible even when it crosses a periodic seam.
Exact coordinate-path gauge transport and a Stokes identity turn a source
bound `abs(D_A^2 F)<=C*sum_e A_e^2` into a local curvature bound with
constant `64*C*R^2*(R+1)^4`.

For arbitrary finite families `F(i,x)` supported in such boxes of radii
`R(i)` and with source bounds `C(i)>=0`,
`weighted_curvature_bound` proves
`sum_i sum_x abs(D_A^2 F(i,x)) <= K(eta)*B*E_Maxwell(A)`, where
`B=sum_i C(i)*exp(eta*(R(i)+1))` and
`K(eta)=1024*10!/eta^10` for every fixed `eta>0`.
The constant precedes radius, volume, fields and family size. The
`exists_weighted_curvature_second_response` theorem retains C2 regularity
and certifies the genuine second derivative of the full finite sum.
The fixed-radius summed constant is `1024*C*R^2*(R+1)^8`.

`local_flat_profile` gives exact insensitivity to every locally flat
Cartan profile. In particular `constant_profile_invisible` permits
noncentral periodic winding holonomy. Wrapping reference interactions
therefore remain explicit. The existing Wilson plaquette satisfies the
local and gauge hypotheses, with source constant `16`; a side-three example
has genuine second response `1`. Its sharper exact Hessian remains unchanged.

This comparison requires termwise locality and gauge invariance, together
with the stated source bounds. It does not infer them from the linear Ward
identity of a total Hessian. Bounds and existence of an actual generated
interaction decomposition, mixed-color responses, nonlinear backgrounds,
current-law regulator costs and the conditional score-variance reserve
remain unpaid. No running-coupling step or nonlinear RG gain follows here.

[WilsonKineticCompletion.lean](WilsonKineticCompletion.lean) gives a
concrete nonlinear completion of a cycle quadratic form:
`K_C(h)=(1/2)*sum_i sum_j C(i,j)*inner(chord(h_i),chord(h_j))`, where
`chord(h)=quaternion(h)-1`. Its exact Wilson-loop expression retains
`h_i*h_j^-1` in that order. General cross terms use loops based at one
vertex. `completion_gauge` transports their common base frame, and
`completion_dependsOn` retains the union of the supplied loop supports.

The full curve Hessian includes cycle acceleration contacts. At identity
the chords vanish and the genuine second derivative is
`sum_i sum_j C(i,j)*inner(imaginary(A_i),imaginary(A_j))` for actual SU(2)
exponential curves. Its Taylor coefficient is half this value.
`hasDerivAt_deriv_remainder` removes a matched second response without
asserting a higher-response estimate. Positive semidefinite `C` gives a
globally nonnegative completion; the global action majorant has coefficient
`(1/2)*abs(C(i,j))` multiplying `psi(h_i)+psi(h_j)`.

`completion_wilson` reproduces the full Wilson starting action exactly,
for every torus and every real coupling. The nonzero one-cycle calibration
has second derivative `beta*norm(A)^2`. `completion_actual_normalizer`
also identifies the leading sixteen-path normalizer interaction with
`C(i,j)=(3/512)*(16*delta(i,j)-1)`, at every fine field. This centering
matrix permits common-endpoint open paths and both endpoint gauge frames;
its completion is the positive loop sum already retained by
`SU2WilsonAveragedNormalizerExtraction`.

The module does not construct a controlled local decomposition of a
generated log density, prove positivity of its individual coefficient
matrices, bound the actual conditional score variance, or establish a
running-coupling step. These remain analytic obligations for the actual
generated measure.

[WilsonFiniteKernelExtraction.lean](WilsonFiniteKernelExtraction.lean)
retains the exact finite-parameter coefficient
`lambda_s = s*(1-radialMean s 1)`. For `s>=0` it lies in `[0,8]` and differs from its
asymptotic value `3/2` by at most `64/s` for positive `s`. Its actual loop
coefficient is `lambda_s/512`, and its centering completion uses
`lambda_s/256`. The unchanged normalized Haar kernel factors exactly into
its vacuum, Gaussian constraint, retained completion and smooth remainder.

For `1/2 <= r <= 1`, the remainder satisfies
`abs(R_s(r)) <= (s/2+424)*(1-r)^2`. It has zero value, first and second
responses along actual C² fine-link curves at unit-center fields. Exact
unitary tangent cancellation bounds radial speed by path dispersion.
Consequently the complete one-step remainder has second variation at most
`4210688*(s+424)*epsilon*sum_e norm(A_e)^2` on link geodesics whenever all
fine plaquette potentials are at most `0 <= epsilon <= 1/4096`. The constants
precede volume, fields and frames; every path acceleration contact remains.

With `s=4*beta_start`, `beta>=1` and `0<=beta_start<=2*beta`, the per-kernel
thermal value bound is `1795162112*p^4/beta`. The beta-normalized one-step
second-response coefficient is at most `1819017216*p^2/beta`, on the stated
regular set. For `s>848`, actual nonzero fields exist inside every positive
regular radius. The negative quartic constraint term is retained; its sign alone
is not an instability test. Third and fourth radial derivatives inherit
the existing Haar bounds. Full ordered higher link responses, generated
priors, chart and regional normalizers, and source-weighted bad regions
remain application obligations.

[WilsonGeneratedNormalizerMoments.lean](WilsonGeneratedNormalizerMoments.lean)
extends the value bound to every path mean, including zero:
`abs(R_u(q)) <= (64*u+1024)*(1-norm(q))^2` for `u>=0`, `norm(q)<=1`.
Let `H=WilsonGeneratedSourceEntry.entropy` and
`r=sourceRate*wilsonReserve`. For the actual full first Wilson marginal
`mu_1`, `beta>=1`, first width `s>=4*beta` and next width `0<=u<=8*beta`,
the source-marked selected-link bound is
`integral exp(sourceRate*beta*energy j T U) * sum_(l in L) abs(R_u(mean U l))
 <= C_R*card(L)/beta*exp(H*card(T))`, where
`C_R=1536*256^2*(4*(256*H)^2+8)/r^2`.
Constants precede volume, link selection and short-reference source anchors.
A shifted-tail estimate makes the price quadratic in `H`; no global chart
conditioning or Gaussian replacement occurs. The estimate also holds under
the actual next joint law, averaging retained fields. This pays one explicit
kernel interaction value. Uniform fixed-background collar/reference ratios,
ordered derivatives, the score variance and later generated laws remain open.

`WilsonGeneratedNormalizerMoments.source_neighborhood_power` proves every
source-marked local curvature moment with price
`((512*H)^k+2^k*k!)/(r*beta)^k`. The existing square-moment API is its
specialization, with unchanged constants.

[WilsonGeneratedKernelFourth.lean](WilsonGeneratedKernelFourth.lean)
identifies the fourth linear-center derivative of the actual normalized
kernel cost with its fourth cumulant, retaining all three pairings. Set
`M4=((512*H)^4+384)/r^4` and
`C4=9*kernelFourthBudget+14*512^4*8^4*M4`, before volume, source anchors,
reference index, direction fields and retained outputs. For `beta>=1`,
first width `s>=4*beta` and next width `0<=u<=8*beta`,
`source_rowFourth` bounds the source-marked absolute response by
`C4*beta*b*exp(H*card(T))` when `norm(D)^4<=b`. The finite-product response
has the linear sum of row budgets. At frozen width `u=4*beta`,
`source_kernel_fourth` gives conditional fourth cumulant price
`C4*b*exp(H*card(T))/(256*beta^3)`. The full first generated prior and
zero-mean region are included. The joint fourth cumulant still contains
variance-of-conditional-variance corrections; nonlinear path contacts,
prior-score correlations, the collar/reference quotient and iteration
remain open. Curvature moments of every order do not prove all-order
response control.

[WilsonGeneratedRegularNormalization.lean](WilsonGeneratedRegularNormalization.lean)
bounds regular insertions under that same full first generated law. Its
physical cutoff is the frozen polynomial at
`(8*plaquettePotential-theta^2)/(3*theta^2)`, multiplied over each actual
path neighborhood. At `theta=p/sqrt(beta)`, `beta>=3*2^39*p^4`,
`beta>=1`, `s>=4*beta` and `0<=u<=8*beta`, the signed insertion
`t*sum_(l in L) chi_l*R_u(mean_l)`, `abs(t)<=1`, has absolute log normalizer
at most `Creg*card(L)/beta`. Here `Cexp=2^20*exp(1)*remainderPrice` and
`Creg=Cexp+remainderPrice`, before volume, cutoff, rows, source anchors and
reference index. The complete integer-winding source is retained:
`E exp(sourceRate*beta*integerEnergy j T+t*Rreg)` is at most
`exp(H*card(T)+Cexp*card(L)/beta)`. After exact normalization the source
price is `H*card(T)+Creg*card(L)/beta`.
The existing logarithmic row collar has price
`Creg*bufferVolumeCoefficient*(1+log(beta))^4/beta` per seed row. A fixed
fraction of the frozen `p^2` budget absorbs it eventually, uniformly in
volume. The construction is gauge invariant; for `u>848` it retains a
strictly negative remainder on an actual side-six field at every `theta>0`.
The complementary interaction remains in an exact density factorization;
its isolated exponential still grows at least `exp(2*beta-6)` on the existing
six-link witness. These are regular-insertion bounds, with a changed law
explicitly normalized from the first generated prior. They do not pay the
full current/reference quotient, conditional score corrections, differentiated
bad interfaces or arbitrary-history iteration. The kernel-row geometry is
not silently identified with a physical bad-cell activity.

[WilsonKernelRemainderSeparation.lean](WilsonKernelRemainderSeparation.lean)
shows why this mean estimate cannot become a uniform bound for the isolated
unit-strength exponential. On the actual side-twelve to side-six first Wilson
marginal, with both widths `4*beta`, six fixed side-three transverse links obey
`E exp(-sum R_(4*beta)) >= exp(2*beta)` for every sufficiently large `beta`.
The threshold is chosen before `beta`. A single negative central current link
makes those six means zero. Its incoming identity lift costs `8*beta`, whereas
the six negative remainders contribute at least `12*beta-6*kernelCorrection`.
Continuity and positive Haar measure turn that witness into the integral
bound, with the actual Wilson partition and kernel normalizers retained.
This defeats separation of that exponential from the coupled constraint;
it does not refute the complete kernel, exclude smaller exponential strengths,
or settle the collar/reference comparison.

[WilsonKernelCompletion.lean](WilsonKernelCompletion.lean) proves the
pairwise cubic response bound for the actual kernel residual on its
nonconvex regular path set. Fine plaquette potentials at most
`0<=epsilon<=1/4096` give path dispersion `rho=128*sqrt(epsilon)`.
The SU(2) exponential is globally 1-Lipschitz in quaternion chord distance.
The existing ordered-path L1 overlap bound is 130, before volume.

A single family of continuous gauge-invariant factors is constructed before
volume, retained fields and source data. Each factor depends on its actual
ordered-path support, of cardinality at most 160, and is bounded globally
by `(s/2+424)*(2048*epsilon)^2`. It agrees exactly with the kernel residual
on fine-regular fields, and on a neighborhood at every strictly regular
field. For `s>848` and every positive admissible regular radius, any such
agreeing family has a strictly negative component on the actual side-six
witness; the total regular residual is also strictly negative on such a
witness. Supports have metric radius at most 6, Steiner tree length at most
1920 and incidence at most 130. For `a,eta>=0`, regrouping equal supports
gives spatial value norm at most
`130*(s/2+424)*(2048*epsilon)^2*exp(160*a+1920*eta)`, before volume.
In the thermal window this is at most
`233371074560*exp(160*a+1920*eta)*abs(p)^4/beta`.
A common finite starting threshold makes it arbitrarily small for the
whole comparable-coupling window. This is the completed fine-space kernel
component: its agreement with the actual residual is on regular fields.
No third/fourth response-norm or generated coarse interaction estimate is
inferred.

Their sum in the exact rooted Haar section has coordinate Lipschitz
coefficient `L=130*4*(s+424)*(128*sqrt(epsilon))^3`, uniformly in all root
centers, retained fields and independent isometric Lie frames. The
normalized auxiliary law with density proportional to `exp(-R)` relative
to the complete identity-background Gaussian of precision `beta*H_j` has
a source-row comparison with `epsilonK=L/sqrt(beta)`, before Gaussian
depth, selected plaquettes, source means and tilts. General means retain
the Gaussian minimum, determinant and displacement. At zero offset the
price is `9*card(T)*(-log(1-t)/2 + noisePrice(1-t,sqrt(t)*epsilonK*B))`,
with the unchanged response-column budget `B`. The volume-dependent value
bound is used for integrability and cancels from this price.

For `s=4*beta_start`, `beta>=1`, `0<=beta_start<=2*beta` and
`epsilon=p^2/beta`, the local response parameter is at most
`471104225280*abs(p)^3/beta`. A finite uniform starting threshold is proved
for `p=p0*(1+log(beta_start))^2` and all `beta>=beta_start/2`. The generic
bounded-completion APIs remain available. Locality and gauge invariance
hold for the constructed physical factors everywhere; global smoothness
of their auxiliary extensions is not asserted.

[WilsonHaarCompletion.lean](WilsonHaarCompletion.lean) retains the exact
coordinate Haar factor. With `C=64*exp(2)`, its vacuum-subtracted negative
logarithm has zero first jet at the origin, size at most `C*r^2` and
Lipschitz coefficient `C*r` on `0<=r<=1`. A radial clipping gives a bounded
nonnegative continuous one-link completion, preserving locality and all
isometric rotation frames. On the chart, the actual product Jacobian is
exactly its value at zero times the exponential of minus the completed
cost; the vacuum factor is explicit.

`exists_local_kernel_haar_comparison` constructs one local gauge-invariant
kernel factor family before all volumes, Gaussian depths, retained fields,
root centers, frames, source means and tilts. Its sum with the Haar cost
has the full normalized Gaussian source comparison and the same factor
family has the spatial value bound above. The source parameter is
`(L + C*r)/sqrt(beta)`. At `r=abs(p)/sqrt(beta)<=1` the parameter is at most
`(471104225280*abs(p)^3 + C*abs(p))/beta`. A common starting threshold is
proved for the whole comparable-coupling window, before the volume and
depth. These are comparisons under the explicitly declared auxiliary law.
The generated prior, nonlinear block-constraint and inserted-source Taylor
remainders, complete matched flat kinetic data, actual nonlinear minimum
and sourced regional/bad normalizers remain application obligations.

[WilsonCycleResponse.lean](WilsonCycleResponse.lean) proves the ordered
cycle-response part of the regular dictionary. Diagonal SU(2) adjoint
invariance forces the first cycle jet to vanish. After the second jet is
removed, a pointwise summed third-response budget `K3` gives value, summed
first and summed second bounds `rho^3*K3`, `rho^2*K3`, `rho*K3`.
Coincident words are included; the sum remains before the configuration
supremum.

The exact first differential through an SU(2)-valued map uses its
quaternion tangent in the moving left frame. The logarithm is differentiated
only at the identity. Actual ordered words of norm-one linear Lie letters
and fixed SU(2) factors satisfy the all-order chart bound
`norm(D^k word(x)) <= (length*exp(norm x))^k`. Undifferentiated unitary
factors cost one. Reversed links use the existing adjoint isometry and
reverse the list order exactly, preserving the letter norm budget.
The first derivative has the sharper global bound `norm(D word(x)) <= length`.

For a word-length bound `ell`, cycle radius `rho=ell*theta` and cubic
Taylor budget `T >= rho^3*K3`, `wordMap_first_taylor_le` proves
`theta*norm(first response) <= T`, with no number-of-cycles or base-radius
factor.

[WilsonCycleSecondResponse.lean](WilsonCycleSecondResponse.lean) proves the
genuine curved second derivative: the ordered second cycle response plus
the first score applied to the left-frame acceleration. For an actual
ordered word map at coordinate base `x`, the same cubic Taylor budget gives
`theta^2*abs(second response) <= (1+rho*exp(2*norm x))*T*norm v^2`.
The acceleration contact is retained. Supplied forests give physical-link
counting-mass bounds. `rootedChart_word_form` identifies the existing
nonlinear Haar chart exactly with these word maps, at every retained field;
its root-coordinate projections have operator norm at most one.

For `a>0` and a fixed chart radius `r`, the price
`C=1+16*exp(2*r)*(2+4/a^2)` absorbs the polynomial cycle length across the
fixed margin from weights `exp(2*a*card S+2*eta*treeLength S)` to
`exp(a*card S+eta*treeLength S)`. The existing spatial seminorm is reused.
`cycle_contact_thermal_allowance` prices a genuine local response family by
`beta*gamma/8` times its tangent mass if its declared Taylor budget obeys
`8*C*R <= gamma*p^2` and `theta^2*beta=p^2`. Actual generated budgets,
local dependency supports and filling bounds are hypotheses to discharge;
this second-order dictionary does not establish their preservation,
source ratios, score-variance payment or bad-sector reconstruction.

`ForestCoordinates` reuses the existing finite forest with either
orientation on each physical edge. It proves exact gauge reconstruction,
endpoint-root covariance, diagonal adjoint invariance of the cycle
function, and the corresponding first-response bound for actual link
rotations with norm-one frames. A root path has height at most `card I`;
the based word has length at most `2*card I+1`, below `16*(1+card I)^2`.
The forest is an explicit input; its non-tree coordinates are based cycles
when it spans each support component. An explicit product filling supplies
logarithms of norm at most twice its total face-chord budget, including
the point excluded by the ordinary logarithmic chart. Constructing the
lattice fillings, proving generated quadratic extraction, paying third and
fourth coordinate contacts and identifying the completion with the restricted
Haar law remain separate obligations.

[WilsonKineticCurvature.lean](WilsonKineticCurvature.lean) gives a positive
curvature representation of the pole-cleared Gaussian precision symbol
after every positive finite number of averaged eliminations. Its coefficients are
`c(mu,nu)=1/(h_mu*h_nu*a)`, with
`1/278784 <= c(mu,nu) <= 138412032`, before volume, depth and compatible
unit Cartan phases. The physical zero gradient is included. Each scalar
curvature coefficient has a uniform holomorphic continuation and an
exponentially decaying finite-torus kernel. The spatial rate is
`precisionRadius/(2*pi)`, and the half-rate row bound is
`2*1107296256*exponentialVolumeBound 4 (rate/2)`.
Identification with the full repeated Schur operator uses the existing
nonresonant Cartan or identity-background dictionaries. The coefficient
bounds alone do not extend those operator identifications to other resonances.

[WilsonKineticReference.lean](WilsonKineticReference.lean) factors these
coefficients after subtracting `lambda=1/557568`. The factor has an
explicit positive radius independent of volume and depth, Fourier kernel
bound `80000*exp(-factorDecayRate*dist)` and a corresponding weighted row
bound. Its exact action on every finite-torus character is proved.
Ordered shortest coordinate connectors transport each plaquette to its
row base. They are gauge covariant and have length at most four times
the torus sup distance, including across the seam.

The resulting continuous nonlinear energy is a positive Wilson term plus
two squares per plaquette row. It is gauge invariant, nonzero for an
explicit field, and globally dominates `lambda` times every selected
Wilson energy. Thus `q*coherentSource S U <= energy j N(S) U`, with
`q=lambda/2151710784`, for every field and depth. The full second
derivative on smooth curves through identity is calculated, including
the cancellation of connector contacts. The scalar factor symbol agrees
with the actual Gaussian precision. `energy_hessian_eq_generatedPrecision`
identifies the full real-field Hessian with the actual repeated Gaussian
Schur precision in all three Lie algebra components, including the gauge
and harmonic kernel. The Taylor coefficient is half this second derivative.
The flat-Cartan wrapping dictionary remains separate.
No generated-action remainder bound, normalized source partition ratio,
bad-region recombination or nonlinear iteration is inferred.

[WilsonKineticResponse.lean](WilsonKineticResponse.lean) gives spatial
all-order responses of this same nonlinear reference at every SU(2)
background. The exact pair-interaction expansion is termwise gauge
invariant. It retains ordered relative loops and includes coincident
plaquettes. With `eta_g=factorDecayRate`, its absolute order-`k` pair
responses, summed over both endpoints with weight
`exp((eta_g/4)*(dist(x,y)+dist(x,z)))`, are bounded by
`12800000000*exp(eta_g/4)*k!/(eta_g/32)^k*
(exponentialVolumeBound 4 (eta_g/2))^2`.
The row and whole energy-term responses also have explicit factorial
budgets. Constants precede volume, depth, background and derivative order.
These are bounds for each fixed anchor and its endpoint interactions;
derivatives use simultaneous link-exponential coordinates. Conversion to
ordered Lie derivatives with repeated-link commutators, conversion to a
support-membership interaction norm and bounds for the actual generated
remainder are additional obligations.

The same module proves the global comparison
`energy j univ U <= C_E * totalAction n U`, where
`C_E = lambda + (80000*exponentialVolumeBound 4 (eta_g/2))^2`.
It holds at every SU(2) field, volume and depth. With the existing positive
classical history constant `kappa = localHistoryCoercivity 4`, fix
`sigma = min(1/16384, kappa/(16*C_E)) > 0` and
`rho = sigma*sourceReserve/2 > 0` before volume and depth.
`initial_source` gives the selected-energy exponential-moment bound under
the full original Wilson law at this same `sigma`, for every positive
coupling. `history_source_reserve`, `minimum_source_reserve` and
`selected_absoluteCost_source_reserve` retain the classical barrier
`(15/16)*kappa*totalAction` after inserting `sigma*energy j T`.
The last cost is relative to the aligned-kernel baseline. Its physical
probability law still divides by its own partition function. These
pointwise comparisons do not bound a local normalized partition ratio
under a generated law; that estimate must be derived from the actual
current action at each level.

[WilsonKineticLocalization.lean](WilsonKineticLocalization.lean) splits this
positive shortest-connector reference by real masks with `sum chi_a^2=1`.
Masked curvature energies are nonnegative and gauge invariant; their exact
signed difference from the original energy is
`-(1/2)*sum_(p,y,z) (sum_a (chi_a(y)-chi_a(z))^2)*pairTerm(p,y,z)`.
For squared variation at most `a*dist(y,z)^2`, its absolute value is at most
`a*C_loc*totalAction`, with `C_loc=4*kernelBudget^2/factorDecayRate^2`.
These constants precede volume, depth and every group field.

Cosine/sine masks of `min(pi/2,infDist((y,0),X)/R)` give an explicit region
and complement allocation. For every `epsilon>0`,
`R=1+sqrt(2*C_loc/(wilsonReserve*epsilon))` makes the total allocation error
at most `epsilon*energy`. Every interface pair retains its original
ordered path support and gauge invariance. Its order-`k` responses summed
at a fixed anchor with endpoint-distance weight at rate `responseRate/2`
are at most `8*pairResponseBudget(k)/(R^2*responseRate^2)`.
Geometric masks are fixed during differentiation. All ordered-connector
contacts are included, but field-dependent bad-cutoff derivatives are a
separate matter. Long paths, winding interactions and the actual regional
Haar normalizers remain explicit obligations. The total-energy estimate
is not a selected-source entropy bound or the generated-activity norm.

The [finite-torus calibration](../../../../../tools/yang-mills/kinetic_reference_calibration.py)
and its [results](../../../../../tools/yang-mills/kinetic_reference_calibration_results.json)
separate the identity Hessian from the full flat-background kinetic data.
At side three and one elimination, the one-axis coefficient is
`c(k)=4/(5-cos(k))`. A charged phase `pi/3` gives the matched coefficient
`8/9`; the finite identity-sampled factor with shortest transports gives
`lambda+((2*sqrt(1-lambda)+sqrt(8/11-lambda))/3)^2`.
Their difference exceeds `1/100`, certified at 192 and 256 bits.
The Fourier/Cartan interpretation is analytic and these scalar checks
are outside Lean. A leading winding kinetic correction must therefore
remain explicit; its whole Hessian cannot be assigned a beta-small
remainder budget. The same program checks a concrete degree-nine
transition polynomial with zero endpoint derivatives through order four
for the regional cutoff. No nonlinear Haar limit or formal cutoff
regularity theorem is inferred.

The program also checks a scalar Gaussian scaling model for the proposed
irrelevant norm. A degree-64 polynomial has zero jets through order three
and thermal `C4` norm below two, yet its canonically scaled Gaussian
average, after exact vacuum and quadratic extraction, has value greater
than fifteen. This is not a counterexample to the lattice block. It shows
why zero jets and this response size alone do not justify contraction.
The analytic target therefore pairs the response norm with a
radius-weighted third/fourth cycle Taylor norm. Appendix M establishes
a gain for tagged changes at small β, a large-β completed pair bound
and a restricted comparison after recombination on one cycle.
The full weak-coupling norm comparison
across generated supports remains open.

[WilsonKineticSources.lean](WilsonKineticSources.lean) reduces the
normalized reference source to selected local Wilson sources under the
same current probability law. Its explicit loads satisfy
`0 <= load(q) <= C_E`, `sum_q load(q) <= C_E*card(T)` and
`energy j T U <= sum_q load(q)*plaquetteAction q U`.
If that law pays every selected Wilson source at rate `u`, entropy `H>=0`,
and `sigma*C_E <= u`, then it pays the reference source at `sigma` with
the same entropy `H*card(T)`. No independence is assumed.
The reusable [fractional-source lemma](../../ProbabilityTheory/FiniteExponentialSources.lean)
proves integrability and retains `sum_q w(q)*H` for all `0<=w<=1`.
Normalizing vertex sources before expansion avoids an extra entropy loss.

`partition_source_of_wilson_sources` fixes `u=kappa/16` and retains both
physical partition functions for every positive continuous density `W`.
It applies in particular when `W` is the actual averaged-chain density;
the selected local Wilson source premise is still under that same law.
Proving this premise uniformly for generated states remains open. This
comparison does not transport a source bound from a previous scale or
discharge the nonlinear source/activity-preservation gate.

[SU2WilsonAveragedSmallFieldVariance.lean](SU2WilsonAveragedSmallFieldVariance.lean)
proves dimension-independent nonlinear variance for the actual averaged-Haar
posterior conditioned to its small product chart. Multivariate C2 regularity
identifies the full Frechet Hessian, with every normalized-kernel factor and
Haar Jacobian retained. For `alpha>0`, `j+1` eliminated levels,
`beta>=B_j` and `0<r<=r_j/4`, the variance coefficient is
`2/(beta*gamma_j)`, before volume and every flat retained field.
The actual finest Wilson plaquette has gradient norm at most12 and
variance at most `288/(beta*gamma_j)`. The physical `beta*phi_p` mark has
variance at most `288*beta/gamma_j`.

Every selected coordinate region retains the same coefficients when frozen
exterior coordinate norms are at most `2*r`. Exact exponentiation identifies
these logarithmic laws with their actual normalized Haar kernels. The full
history weight, frozen exterior and generated normalizer remain explicit;
the outside Haar Jacobian cancels only as a constant in normalized tilt.
The frozen kernel equals the existing weighted integration map.
The packet is `currentYangMillsAveragedSmallFieldVariance_packet`.

The rate, radius and threshold retain depth dependence. These are restricted
conditional estimates. The global chart has vanishing mass at fixed finite
coupling, so local bad-region and interface estimates remain necessary.
Neither spatial distance decay nor finite-temperature relative free-energy
ordering follows from the variance theorem.

[SU2WilsonAveragedRegional.lean](SU2WilsonAveragedRegional.lean) proves
finite-range conditional locality for every actual normalized history factor.
Each factor has at most33 free coordinates, each coordinate meets at most67
factors, and `card(collar S)<=2212*card(S)`, before volume and depth.
The regional law retains full `fixedWeight` and its generated normalizer and
is exactly the existing `weightedProject` kernel. Only the collar exterior
matters; remote group fields may be arbitrary. Regional nonlinear plaquette
variance thus requires smallness on the collar, rather than the full exterior.

For `alpha>0`, finite depth `j+1` and `delta>0`, put
`c_j=fixedNoiseRate(alpha,j)`, `C=512+9*alpha/2`,
`B=max(normalizerThreshold(alpha,1,j),correctionThreshold(2*C,c_j*delta/4))`
and `epsilon=c_j*delta/(17696*C)`. These constants precede volume, every
flat retained field, region and exterior. At `beta>=B`, collar exterior
potentials at most `epsilon` give full selected-Haar probability
`Pr(sum potential >= delta*card(S)) <= exp(-beta*c_j*delta*card(S)/2)`.
This also bounds the event that every selected coordinate has potential at
least `delta`. No selected-coordinate chart restriction is imposed.
The all-flat classical upper coefficient `C` is independent of depth;
`c_j` and `B` retain depth dependence. The packet is
`currentYangMillsAveragedRegional_packet`.

The stronger threshold `epsilon<delta` is proved. Nonquiet collars,
intermediary field regions and their interfaces still need payment.
These conditional estimates do not give a single-threshold good/bad
partition, full-law spatial covariance or signed relative free energy.

[SU2WilsonAveragedGauge.lean](SU2WilsonAveragedGauge.lean) proves exact rooted
Haar integration for continuous root-gauge-invariant integrands of the actual
averaged kernel. The auxiliary ordered products remain integrated alongside
the co-tree links; they are not the prescribed averaged field. This removes
only the fifteen redundant tree coordinates per cell, retaining forty-nine
free group variables and every generated interaction. Gauge invariance of
the generated density persists at every finite iteration. Marks enter the
reduced integral only when they satisfy its invariance hypothesis.

[SU2WilsonAveragedLimit.lean](SU2WilsonAveragedLimit.lean) proves the exact
leading variational limit of the actual normalized chain. For alpha>=0,
each fixed finite volume, positive depth and retained field satisfy
`G_beta(V)/beta -> min_h H(V,h)`. The minimum is attained, nonnegative,
zero at the identity and gauge invariant. Finite-temperature free energy is
also gauge invariant. The thresholds in this limit come after volume, depth
and field; there is no volume-uniform threshold or Haar entropy prefactor.


### Soft averaged histories and the nonlinear homogeneous sector

[MaxwellAveragedSoft.lean](MaxwellAveragedSoft.lean) pays every squared
block mismatch in an arbitrary finite real anchored-path history:
`alpha/(alpha+32)*E(coarse)<=E(finest)+alpha*sum(mismatch^2)` for alpha>0.
The coefficient precedes volume, depth and history, and is `2/5` at
alpha=64/3. All three linearized colors have the same rate. The proof keeps
coarse connector gradients explicit and uses the full-cell mass contraction
`1/4`, the geometric error budget `4/3` and `E<=24*mass`.

[SU2WilsonQuarticModes.lean](SU2WilsonQuarticModes.lean) proves
`not_maxwell_upper_comparison`: every positive link-logarithm ball contains
constant noncommuting fields with zero linear Maxwell curl and positive
Wilson action. Their `(0,1)` plaquette potential is exactly `2*sin(t)^4`.
A nonlinear proof must retain this quartic sector.

[SU2WilsonAveragedHomogeneous.lean](SU2WilsonAveragedHomogeneous.lean)
computes the actual ordered sixteen-path mean on homogeneous fields as four
shared conjugation averages applied to `u_mu^2`. It constructs actual
Haar-history configurations for every positive depth J when the finest
link potentials are at most `4^(-J)/32`. All leading soft penalties vanish,
and `19/24*Sfinest<=Scoarse<=Sfinest`. Both constants precede volume and
depth; every intermediate small-link condition is proved. An explicit
noncommuting family retains `Scoarse>=19*card(Site 4 n)/49152>0` uniformly.

The matching packets are `currentYangMillsAveragedSoftHistory_packet`,
`currentYangMillsAveragedHomogeneous_packet` and
`currentYangMillsAveragedNonzeroHistory_packet`. The nonlinear statements
construct a terminal field and require a depth-dependent fine-link radius;
they do not cover all prescribed small-plaquette terminal fields or arbitrary
spatial histories. The homogeneous family has Haar measure zero. Its zero
leading soft penalty does not remove finite-beta kernel corrections, prove
a generated free-energy lower bound or supply a volume-uniform threshold.


### The complete normalized averaged Hessian

[SU2WilsonAveragedHessian.lean](SU2WilsonAveragedHessian.lean) identifies the
full second derivative of the actual normalized path kernel at the trivial
background. With actual ordered path tangents p, mean q and coarse tangent b,
it equals `s*norm(b-q)^2+s*(1-c_s)*Var(p)`. The radial Haar mean c_s is
explicit. For s>=0 the Ward bound gives `0<=s*(1-c_s)<=8`, and the complete
path-variance sum is at most `1024*E(A)`, uniformly in volume.

For the actual relative joint cost C along fine `exp(t*A)` and coarse
`exp(t*B)`, `actual_joint_hessian_error` proves
`0<=C''(0)-beta*quadraticAction(alpha,A,B)<=8192*E(A)` when alpha*beta>=0.
The classical form is `E(A)+alpha*sum(norm(B-Qa*A)^2)`, so its leading Taylor
coefficient is beta/2, with the separate finite-s correction retained.
For alpha>0 and beta>=0, `actual_conditional_hessian_gap` gives the actual
fixed-coarse quotient gap `beta*min(1,alpha)/40960` before volume and field.
The statement concerns the Haar density; conditioning changes its cost by
a fine-field-independent constant. No chart Jacobian is silently included.

The consumer packets are `currentYangMillsAveragedFullHessianGap_packet`
and `currentYangMillsAveragedHessianComparison_packet`. The beta-normalized
curvature error is at most `8192/beta` for beta>0. This is not a covariance
comparison, nonlinear convexity on a chart, a nontrivial-background estimate
or a depth-uniform classical/generated-law barrier.


### Charged response about constant flat backgrounds

[MaxwellAveragedBackground.lean](MaxwellAveragedBackground.lean) proves the
sharp four-dimensional complete-cell comparison for complex covariant
Maxwell fields with arbitrary constant unit phases. The phases square at
scale two; coarse covariant gradients leave the energy unchanged. The
coefficient is one before volume, depth and phases, and remains one along
any finite hard history.

[SU2WilsonAveragedFlat.lean](SU2WilsonAveragedFlat.lean) identifies this
operator with the actual charged derivative of the ordered SU(2) mean about
constant Cartan links u. The two transverse Lie directions form one complex
field, with adjoint phase `zeta=u^2`. Shared connectors contribute exactly
`-gradient(zeta^2,connectorMean)` to the connector-free phased block.
`hasDerivAt_mean_variation` differentiates the actual exponential Wilson
variation; `wilson_action_hessian` identifies its action Hessian with the
phased Maxwell energy, retaining the one-half Taylor coefficient.
`energy_history_le` certifies every finite chain of these actual derivatives.
`actual_kernel_hessian` identifies the full finite-s single-link Hessian as
`s*norm(B-Qa_u*A)^2+s*(1-c_s)*chargedPathVariance`. For s>=0, the correction
lies between zero and eight times that exact path variance. This extends
the charged kernel formula, while its summed curvature comparison and flat
quotient gap remain separate obligations.

The corresponding packets are `currentYangMillsAveragedFlatResponse_packet`,
`currentYangMillsAveragedFlatAction_packet` and
`currentYangMillsAveragedFlatHistory_packet`. Noncentral torus holonomies are
allowed; `currentYangMillsAveragedFlatKernel_packet` records the finite-s
formula. The statements concern the charged tangent sector of constant flat
backgrounds; they do not extend the full finite-s normalized conditional gap,
prove a nonlinear neighborhood or establish an integrated history barrier.

### Nonlinear lattice curvature compatibility

[WilsonBianchi.lean](WilsonBianchi.lean) proves that the six oriented actual
cube plaquettes, transported to a common vertex in the specified order,
have product one. Their summed imaginary quaternion parts have norm at most
six times the sum of the six original Wilson potentials. If every plaquette
potential is at most epsilon>=0, then for every fixed ordered direction
triple, `sum_x norm(covariantDefect U x)^2<=1296*epsilon*S(U)`. The constant
precedes volume and field. The transports use U itself; no logarithm or
commuting substitution is made. This is a nonlinear compatibility estimate,
not a curvature-response contraction or a lower bound on history action.

The exact identity `norm(skew(q))^2=V(q)*(2-V(q))` also compares the actual
three-color curvature with Wilson action: `(2-epsilon)*S<=E_im<=2*S` under
the local bound, and `S<=E_im` when `0<=epsilon<=1`. The relative squared
Bianchi error is then at most `1296*epsilon*E_im`. No reverse comparison
holds at the central element -1 without a small-field premise.

[SU2WilsonAveragedCurvature.lean](SU2WilsonAveragedCurvature.lean) proves the
actual finite-field estimate, with constants before volume and both fields:

```
sqrt(Scoarse(V)) <= (1+65536*sqrt(epsilon))*sqrt(Sfine(U))
                    +8*sqrt(softPenalty(V,U))
```

Its hypothesis is that every fine plaquette potential is at most epsilon>=0.
All sixteen ordered paths and their common-endpoint connectors are retained.
The six centered pair terms in the product-of-means error, exact four-face
rectangle, and full incidence counts are proved. The actual polar block has
zero soft penalty, hence action at most `(1+65536*sqrt(epsilon))^2*Sfine`.
At zero mean it uses an identity fallback; its gauge covariance is asserted
in the nonzero-center sector. The actual stochastic kernel is unchanged.
Local epsilon<=1/4096 keeps all center norms at least one half and gives
`0<=C-beta*H<=16384*Sfine` for alpha*beta>=0, without small total action.
The packets are `currentYangMillsAveragedCurvature_packet` and
`currentYangMillsAveragedLocalNormalizer_packet`.

The same curvature module proves `coherent_energy_le`: the quaternion mean
of complete translated holonomies has chord energy at most fine Wilson
action, with coefficient one and no small-field premise. It is a proxy;
the signed correction from polar link normalization is kept explicit.

[SU2WilsonAveragedDissipation.lean](SU2WilsonAveragedDissipation.lean) proves,
for every actual fine field and volume,

```
1/4*sum_p V_p^2 +1/16*covariantCurvatureEnergy <= Sfine-Erectangle
sum_links |polarBlock-mean|^2 <= 2^26*(Sfine-Ecoherent)
```

The covariant term retains both directions of every plaquette plane.
No small-field or nonzero-center premise is used. A center norm at most
one half forces coherent loss at least `2^(-26)`. The exact signed identity
is `S(polarBlock)-Ecoherent = Covariance-RadialDiscount+CoherentVariance`;
the discount is nonnegative when each polar coarse plaquette potential
is at most one. A contracting estimate on that signed correction remains
open. Neither coherent proxy is the actual coarse connection or a new law,
and the weak-center dissipation is not a depth-uniform history barrier.
The packets are `currentYangMillsAveragedDissipation_packet` and
`currentYangMillsAveragedSignedCorrection_packet`.

The same dissipation module identifies every ordered left-link derivative
with the actual fine Wilson force, in unit quaternion Lie generators:

```
forceEnergy <= 3*covariantCurvatureEnergy
forceEnergy +12*sum_p V_p^2 <= 48*(Sfine-Erectangle)
```

Covariant translations preserve the Wilson action exactly before averaging.
The fine-force statement alone does not bound the coarse force. The actual
coarse-force estimate is in the later force module below; exact action
monotonicity of the averaged map is not asserted.

[SU2WilsonAveragedCoherence.lean](SU2WilsonAveragedCoherence.lean) gives an
explicit periodic SU(2) field with arbitrarily small total fine action and
every mean norm greater than one half. The correction
`S(polarBlock)-Erectangle` has leading order `1024*card(Site 4 n)*s^10`,
while `sum_p V_p^2` has leading order `2048*card(Site 4 n)*s^12`.
For every finite K and every positive radius, even on a fixed volume, the
correction therefore exceeds K times that quartic budget. Theorems
`correction_scaled_limit`, `quartic_scaled_limit` and
`no_uniform_quartic_payment` use the actual sixteen ordered paths and polar
normalization. This rules out a quartic-only estimate; it supplies no cheap
history or depth-uniform stability result. The packets are
`currentYangMillsAveragedForce_packet` and
`currentYangMillsAveragedQuarticCorrectionObstruction_packet`.

The same module tests site reflection in the second coordinate, reversing
and inverting normal links. Its exact unit-quaternion family has a change
`4*c^5*s^5` in the squared norm of the direction-zero ordered path mean.
For `c=(1-t^2)/(1+t^2)` and `s=2*t/(1+t^2)`, the defect divided by `t^5`
tends to 128. In every volume, every fine link can be arbitrarily close
to the identity while no pair of endpoint gauge frames repairs the
reflected mean at the fixed coarse link `(0,0)`.
`reflection_mean_normSq_defect`, `smallReflection_scaled_limit` and
`exists_small_reflection_defect` rule out direct pointwise reflection
covariance of this coordinate-ordered mean. They do not decide reflection
positivity of the integrated generated law. Transferring the starting
Wilson chessboard bounds therefore still needs a measure-level proof or
a separately controlled replacement argument.

[WilsonCovariantEnergy.lean](WilsonCovariantEnergy.lean) retains the actual
covariant Hodge identity, all twelve signed transport commutators, and the
ordered Bianchi defect. With Q=sum_p V_p^2, its squared Bianchi defect is at
most 864Q and `-32Q <= Egradient+2Ecubic-Eforce <= 896Q`, for all fields.
[WilsonLatticeSobolev.lean](WilsonLatticeSobolev.lean) proves the critical
four-torus estimate `sqrt(sum f^4) <= 72*sum(Df)^2+2/L^2*sum f^2`.
[WilsonCovariantSobolev.lean](WilsonCovariantSobolev.lean) applies discrete
Kato, bounds every transported cubic contact and absorbs them at total
`Sfine<=2^(-25)`, giving `Egradient<=4Dplane+72*Sfine*sqrt(Sfine)/Lfine^2`.
The periodic mass term remains explicit.

[SU2WilsonAveragedStability.lean](SU2WilsonAveragedStability.lean) proves,
for the actual sixteen-path polar block,

```
S(polarBlock)-Ecoherent <= 2^17*sqrt(Sfine)*sqrt(Q)+2^32*Q
Sfine <= 2^(-80) ->
  S(polarBlock)+3/4*(Sfine-Ecoherent)
    <= Sfine+2^20*Sfine*sqrt(Sfine)/Lfine^2
```

All constants precede volume and field. The all-field first bound includes
zero means. The second uses small total action; it does not assume or
establish the desired local coarse-plaquette hypothesis. The harmonic
error is explicit. The later coarse-force and actual soft-history estimates
below compose this payment. The one-step theorem alone gives no integrated
free-energy conclusion. The packets are `currentYangMillsWilsonCovariantIdentity_packet`,
`currentYangMillsWilsonCriticalGradient_packet` and
`currentYangMillsAveragedSmallAction_packet`.

[WilsonCovariantTransport.lean](WilsonCovariantTransport.lean) controls
ordered transport words, their plaquette commutators and full quaternion
face chords.

[WilsonCovariantCommutator.lean](WilsonCovariantCommutator.lean) proves a
polynomial bound for actual signed transport words on fields with
plaquette chord norms at most `theta`. Their commutator has counting-L2
norm at most `2*theta*length(a)*length(b)` times the input norm. An
exponential spatial weight adds exactly
`exp(eta*(length(a)+length(b)))`. Negative steps and winding transporters
remain explicit. The coordinate words give exactly the existing
reference connectors, and applying their Fourier filter to the actual
plaquette chords gives exactly `WilsonKineticReference.row`.

Set `Ccom=(responseBudget 1)^2/2`. For
`0<=eta<=responseRate/4`, both the actual real/imaginary filters and the
filter/counting-adjoint pair have commutator norm at most `theta*Ccom`
in weighted counting-L2. The counting adjoint reverses order and link
orientations; it is not a coordinate-ordered return path or a weighted
adjoint. The existing `frozenSpatialRate` lies in this interval. Constants
precede volume, both reference indices, background and spatial centre.
On the actual rooted chart, retained curvature at most `theta`,
`0<=r<=1` and coordinate norms at most `r` give the Gram-commutator bound
with `theta+12*r`.
For `p>=0`, `epsilon>0` and
`beta>=max(1,(Ccom*p/epsilon)^2)`, the two-filter commutator on the thermal
chart `theta=p/sqrt(beta)` is at most `epsilon`, without a factor growing
with either reference index.
These are regular-field operator estimates. Full generated-Hessian and
leading winding comparison, the actual current inverse and unrestricted
bad-region output localization remain open.

[WilsonCovariantFourierProduct.lean](WilsonCovariantFourierProduct.lean)
identifies the two real factor Gram operators exactly:

```
lambda*I + K_Re^* K_Re + K_Im^* K_Im = P + W + C
||C||_(eta,o) <= theta * 3*Ccom
||W||_(eta,o) <= Cwind * exp(-factorDecayRate*(n+3)/8)
Cwind = 2*80000^2*exponentialVolumeBound(4,factorDecayRate/2)^2
```

Here `P` covariantizes the sampled identity-phase Gaussian coefficient
using the actual ordered connectors. The curvature estimate assumes
plaquette chord norms at most `theta`; the winding estimate holds for
all SU(2) fields. Both hold for `0<=eta<=responseRate/4`, including the
frozen rate, with constants before volume, reference index, background,
spatial centre and quaternion input. The principal entries retain the
sharper precision decay rate and its uniform weighted row bound.
The module proves explicit coupling and side thresholds for an error
at most `epsilon` on the thermal chart. On any exactly flat field the
curvature defect is zero and the winding defect remains explicit.
This does not identify `P` with the full charged multiplier or current
generated Hessian; the actual kinetic/winding comparison remains open.

[WilsonKineticBounds.lean](WilsonKineticBounds.lean) proves the actual
Gaussian curvature coefficient is at most `78125/128 < 611`, uniformly
in volume, positive finite depth and compatible unit Cartan phases.
It retains the coupled diagonal/gauge denominators. The reusable
[dyadic root bound](../../Analysis/DyadicRootAveragingBounds.lean)
proves the squared principal filter is at least `2/5` at every finite
depth, using four rational root bounds and the telescoping tail.
The improved coefficient also bounds the complete pole-cleared Gaussian
curvature form, including zero covariant gradient. It does not prove
the current nonlinear law's conditional gap or source normalization.

[WilsonCovariantPrincipalBound.lean](WilsonCovariantPrincipalBound.lean)
uses the positive complement `sqrt(1024-c)` of the actual Gaussian
curvature coefficient. Its holomorphic germs have the same factor radius
and `40000` bound, hence the same `80000*exp(-factorDecayRate*d)` kernel
envelope. For `delta=theta*Ccurv+Cwind*exp(-factorDecayRate*(n+3)/8)`,

```
||lambda*I + Gram + complementGram - 1024*I||_(eta,o) <= 2*delta
||Gram||_counting_L2 <= 1024+2*delta
||P||_counting_L2 <= 1024+lambda+3*delta
```

The defect bound holds for `0<=eta<=responseRate/4`, including the frozen
rate. The small operator upper bounds use counting L2 and the true
nonnegative Grams; they do not assert positivity in a spatially weighted
inner product. The same explicit coupling and side thresholds replace
`delta` by any positive `epsilon`, uniformly in volume, reference index,
background and quaternion input. The scalar-kernel Gram, moment,
curvature and winding estimates are implemented once in
`WilsonCovariantFourierProduct`; the existing actual-factor results are
specialization corollaries. All previous public theorem types are retained.
The current weighted inverse, actual generated kinetic/winding/remainder
comparison, current-Hamiltonian Haar and kernel-normalizer contacts,
source normalization and bad-output payment remain open.

[WilsonConditionalOperatorBounds.lean](WilsonConditionalOperatorBounds.lean)
uses the positive counting Gram to bound actual differentiated reference
rows without discarding connector derivatives. With `M=1024+2*delta`
and `B3=pairResponseBudget 3`,

```
||D referenceCurvature[A]||^2 <= 2*M*physicalDerivativeMass +432*B3*theta^2*mass(A)
|D2 pairEnergy -sum ||D row[A]||^2| <= 54*B3*theta*mass(A)
```

The second estimate is exposed by `pairEnergy_second_gram_error` in
`WilsonConditionalReferenceCoercivity`; its existing contact calculus is
reused. The primitive normalized-kernel/Haar Hamiltonian has absolute
Hessian upper constant `2^23+64*exp(2)` for `beta>=1`, `0<=alpha<=8`
and coordinate radius at most `1/66`, for every retained field.
For `thetaStar=min(1,1/(1+486*B3))`,
`B(p)=max(1,(2*Ccurv*p)^2,(p/thetaStar)^2)`, `beta>=B(p)` and the explicit winding-side
floor, actual fine chords at most `p/sqrt(beta)` give source derivative
constant `65536` and constructed-reference Hessian upper constant
`2^23+2^16+64*exp(2)`. All constants precede volume, reference depth,
retained field, chart point, direction and selected anchors. The exact
primitive/reference identity subtracts the complementary Wilson reserve.
These are counting upper estimates, including the actual one-step kernel
normalizer and Haar contacts. The complete current generated kinetic,
winding and remainder comparison, current gap, fixed-rate inverse,
nonzero source mean and full normalized bad-region payment remain open.

[WilsonConditionalReferenceLocality.lean](WilsonConditionalReferenceLocality.lean)
assembles the actual physical-chord derivative and the ordered principal
kernel in root coordinates. The derivative has weighted rows `4*exp(eta)`
and columns `6*exp(eta)`. The principal root form is adjoint-symmetrized,
which preserves its real quadratic form without assuming curved transports
commute. In arbitrary local orthogonal colour frames, the leading Hessian

```
A0 = Sym(Dphysical* P Dphysical) + beta^(-1)*D2(chartCorrection)
```

is Hermitian and has weighted rows at `precisionRowRate` bounded by the
explicit constant `C0=leadingHessianRowBudget<=10^120`. Here `Dphysical*`
denotes the counting adjoint; `chartCorrection` retains the actual kernel
normalizer and Haar cost. These bounds hold for `beta>=1`, `0<=alpha<=8`,
all volumes, reference indices, retained fields and local frames, on root
radius `r<=1/66`. If actual fine chords are at most `theta>=0` and
`defectBudget(theta)<=1`, its absolute counting quadratic form is bounded
by `Mref=2^23+2^16+64*exp(2)`. The literal inverse-rate parameters
`(gamma/8,Mref+1,precisionRowRate,C0)` retain twice the frozen spatial
rate. The complete-reference comparison and inverse use this calibration
as follows.

[WilsonConditionalReferenceContacts.lean](WilsonConditionalReferenceContacts.lean)
retains the physical and pair second-action contacts and all three
products from differentiating the two connectors. A single supported-pair
matrix estimate pays their spatial row sums with one additional length
moment. Each nonlocal contact family has row bound
`162*exp(eta_g/8)*pairResponseBudget(4)*theta`.

[WilsonConditionalReferencePerturbation.lean](WilsonConditionalReferencePerturbation.lean)
proves the exact identity and frozen-rate error estimate

```
beta^(-1)*D2(Hpositive) = A0 + E
weightedRows(E,eta_f) <= Kcurv*theta + Kwind*exp(-eta_g*Lfine/8)
```

Here `Kcurv=lambda*Kphys+2*Kpair+Kgram*Ccurv`,
`Kwind=Kgram*Cwind` and `Kgram=72*exp(2*eta_f)*V4(eta_f)`.
The actual winding defect is retained even at flat backgrounds.

[WilsonConditionalReferenceInverse.lean](WilsonConditionalReferenceInverse.lean)
chooses explicit positive regular-chart thresholds and proves
`reference_hessian_inverse_weighted`: for `beta>=referenceCouplingFloor`
and `4<=alpha<=8`, the actual reference Hessian inverse has weighted rows
at the unchanged `frozenSpatialRate` at most
`referenceUniformInverseBudget/beta`. Constants precede all volumes,
reference indices, regular retained fields, chart points and arbitrary
local orthogonal frames. Large sides use the proved error estimate;
small sides use the complete-reference gap and torus diameter, so every
volume is covered. The fixed chart is inhabited at every volume.
`reference_hessian_inverse_thermal` uses the explicit floor
`max(referenceCouplingFloor,(p/referenceAngle)^2,(p/referenceRadius)^2)`.
The calibration is very conservative: at fixed `p=128` its numerical
floor is about `6.05e1472`. The exact inequalities are Lean proved;
400/800-digit evaluations are diagnostics.
`reference_hessian_inverse_frozen_window` proves existence of one starting
threshold before couplings, volume and reference index, with
`p=p0*(1+log(beta_start))^2`, `beta_start/2<=beta<=beta_start` and
`alpha=4*beta_start/beta`. The kernel strength stays `4*beta_start`.
This reference-family corollary does not prove generated-state preservation.

The reusable probability module
[LocalizedResolventPerturbation.lean](../../ProbabilityTheory/LocalizedResolventPerturbation.lean)
proves the finite same-rate absorption rule
`rows(H0^-1)<=I0`, `rows(E)<=epsilon`, `I0*epsilon<=1/2`
imply `rows((H0+E)^-1)<=2*I0`, with positivity premises explicit.
The current generated-law kinetic/holonomy/remainder comparison, fresh
source normalizers and full bad-region reserve remain open.

[SU2WilsonAveragedForce.lean](SU2WilsonAveragedForce.lean)
identifies the existing source with words of length at most six and proves,
for every actual field and volume, including zero means,

```
forceEnergy(polarBlock) <= 2^17*fullFineGradient+2^48*Q
Sfine <= 2^(-80) ->
  S(polarBlock)+forceEnergy(polarBlock)/2^56+(Sfine-Ecoherent)/2
    <= Sfine+2^21*Sfine*sqrt(Sfine)/Lfine^2
```

[WilsonActionTaylor.lean](WilsonActionTaylor.lean) retains all four ordered
contacts in a finite Wilson action comparison. Its quadratic chord error
has coefficient 12, without a chosen logarithm or small-field premise.
The exact soft-link identity converts it to the actual kernel mismatch.
Its signed flat-reference expansion transports every relative link
increment to the same initial vertex. The cubic is the inner product of
the imaginary linear sum with half the ordered quadratic commutator sum.
It vanishes when that linear sum is zero and is nonzero on a checked SU(2)
example. Its absolute value is at most `3/2` times that linear norm and
the relative quadratic mass. One quarter of the squared linear norm is
bounded by the actual potential plus `45` times the chord fourth-power sum.
The global quartic error is at most `36` times the sum of relative
chord fourth powers, and the squared beta-normalized error is paid by
`5184/beta^2` times normalized eighth moments. All group configurations
are covered; the reference holonomy must equal identity. Loop gauges give
common conjugation of all relative increments. This is an exact physical
plaquette estimate, rather than a proof of actual moment smallness.

[WilsonCurvedActionTaylor.lean](WilsonCurvedActionTaylor.lean) extends the
same `WilsonActionTaylor` namespace to arbitrary reference holonomy. Put
`d_l=norm(quaternion(V_l)-quaternion(W_l))`, and let `D_W(V)` be the exact
Wilson first response in the pure directions `im(V_l*W_l^-1)`. If every
background plaquette chord is at most `theta`, then

```
abs(S(V)-S(W)-D_W(V)-sum_p potential(hol_p(V)*hol_p(W)^-1))
  <= 12*theta*sum_l d_l^2
abs(S(V)-S(W)-D_W(V)-sum_p (norm(L_p)^2/2+Cubic_p))
  <= 12*theta*sum_l d_l^2+216*sum_l d_l^4
```

All fluctuating links range over SU(2), with both reversed contacts retained.
The relative score is not a logarithm, and `L_p` need not be affine in log
coordinates. At `beta>0`, `theta=p/sqrt(beta)`, multiplication by beta gives
coefficients `12*p/sqrt(beta)` and `216/beta` against normalized second and
fourth moments. These volume-independent coefficients bound the Wilson
action term. The matching normalized-kernel estimate follows below.
The moments, Haar contacts, generated interactions and regional partition
ratios remain additional obligations; no conditional-center location or
full-Haar activity price follows from these pointwise terms.

[WilsonWordTaylor.lean](WilsonWordTaylor.lean) retains every occurrence in
the actual sixteen connector paths. Its recursive `wordRelativeScore` is
pure and is the exact first response in the original imaginary relative
fine-link scores. For every ordered pair of group words, the product
increment minus this response has norm at most half the squared sum of
factor chords. `averagedPathPairs_budget` identifies that sum exactly with
the existing `pathBudget`; inverse contacts and repeated links are included.

[WilsonKernelCurvedComparison.lean](WilsonKernelCurvedComparison.lean)
proves the matching full normalized-kernel estimate. Put
`F_s(q)=relativeKernelCost s q 1`,
`a_i=path(U)_i*path(W)_i^-1`, `b_i=path(W)_i*V^-1`, and let `X_i` be the
actual fine-word response in the left path frame. If `s>=0`, `theta<=1/16`
and every `norm(b_i-1)<=theta`, then

```
abs(F_s(avg(a_i*b_i))-F_s(avg b_i)
    - DF_s(avg b_i)[avg(X_i*b_i)] - F_s(avg a_i)+F_s(1))
  <= 2^75*(s+1)*theta*sum_i pathBudget(chord(U,W),l,i)^2
```

`hasDerivAt_cellFirstResponse` identifies the displayed score with the
actual original fine-link Lie derivative. All fluctuating links range over
SU(2), including zero path means, and every Haar normalizer remains.
The existing squared overlap 2056 gives lattice coefficient
`2^87*(s+1)*theta` against the fine squared chord mass. With unchanged
`s=4*betaStart`, `beta>=1`, `beta>=256*p^2`, `p>=0`,
`0<=betaStart<=2*beta` and `theta=p/sqrt(beta)`, the coefficient is
`2^91*p/sqrt(beta)` against beta-normalized chord mass.

The annular quaternion jet bound is `2^60*(s+1)` through order three;
it reuses the exact thermal Haar cumulants. The finite comparison uses a
global Lipschitz estimate away from that annular regime, and pays both the
normal increment and fine-link/path-score contacts. These pointwise
constants are conservative and independent of volume. Background-path
alignment must still be located or debited at the actual conditional
center; regular retained plaquettes alone do not imply it. The generated
prior, Haar factors, sourced regional normalizers, connected bad activities
and the full signed reserve remain additional estimates under the same
actual generated law. No depth-iterated source transport bound is asserted.

[WilsonKernelJointComparison.lean](WilsonKernelJointComparison.lean) lets
both fine and retained fields fluctuate. Each original ordered path is
followed by the retained inverse; `hasDerivAt_jointFirstResponse` proves
the resulting word score is the simultaneous original-link Lie derivative.
The full normalized-kernel comparison has coefficient
`2^88*(s+1)*theta` against fine plus retained squared chord mass, uniformly
in volume. At `s=4*betaStart`, `beta>=1`, `p>=0`,
`0<=betaStart<=2*beta`, `beta>=256*p^2` and background-path alignment
`theta=p/sqrt(beta)`, the coefficient is `2^92*p/sqrt(beta)` against
beta-normalized mass. Both fluctuating fields range over the entire group.
The relative path reference, inverse contacts and vacuum remain explicit;
`kernelCost_eq_log_density` identifies the actual normalized product kernel.
This supplies a joint pointwise ingredient. Locating its background and
integrating a collar with its reference partition, moving minimum, sources
and generated interactions remain open, as does the signed curvature reserve.
The chord-mass error does not supply an all-history kinetic-relative bound.

[WilsonKernelRadialKinetic.lean](WilsonKernelRadialKinetic.lean) isolates
the signed radial subtraction in the actual log-normalizer Hessian.
For sixteen unit paths `a_i`, tangent velocities `w_i`, mean `q`, dispersion
`F=1-norm(q)^2` and `E=avg(norm(w_i-avg(w))^2)`, it proves
`inner(q,avg(w))^2 <= F*E` and the genuine dispersion response bound
`(dF)^2 <= 4*F*E`. At `r=norm(q)>=1/2`, the radial subtraction
`(s*radialMean(s,r)/r-s^2*radialVariance(s*r))*(inner(q,avg(w))/r)^2`
is at most `8*s*F*E`. The exact second-response identity retains the
mean-acceleration contact with its actual coefficient and sign.

The physical curvature witness gives coefficient `4096*s*neighborhoodAction`
against `E`. Fine plaquette chords at most theta in the declared neighborhood,
with `0<=theta<=1/512`, imply `r>=1/2` and coefficient `2^19*s*theta^2`.
For `s=4*betaStart`, `beta>=1`, `p>=0`, `0<=betaStart<=2*beta` and
`beta>=262144*p^2`, local plaquette chords at most `p/sqrt(beta)` give
thermal coefficient `2^22*p^2/beta` against `beta*E`.
At every locally flat background, `E` is at most 256 times
the neighborhood's squared plaquette-holonomy derivatives. The global
coefficient is `2^18`, with arbitrary flat torus holonomy and no counting
gap. These constants precede volume and rotation frames. Comparing the
rows at curved fields with the complete generated kinetic form, paying
bad means and the full posterior variance, and integrating the collar
with its reference partition remain open. No clock law is assumed.

[WilsonRootedCenterComparison.lean](WilsonRootedCenterComparison.lean)
pays the path-alignment premise at a localized rooted center. For
`W=rootedChart(V,b)`, every original path has chord at most `2*norm(b)`
relative to its retained link, at arbitrary V. The rooted chart fixes both
coordinate connectors; the remaining two links give this constant. If V
has plaquette chords at most theta, W has chords at most `theta+4*norm(b)`.

`primitiveFirstResponse` is the proved genuine first derivative of the
existing primitive joint cost in the same relative imaginary fine-link
scores. `relativePrimitiveCost` keeps the ordered relative plaquette and
path words, all kernel normalizers and the aligned vacuum. For beta>=1,
0<=alpha<=8, p,C>=0, beta>=(32*C*p)^2, regular V at p/sqrt(beta) and
norm(b)<=C*p/sqrt(beta), `primitive_thermal_comparison` gives

```
abs(jointCost(U)-jointCost(W)-firstResponse(U,W)-relativeCost(U,W))
  <= 2^92*(1+C)*p/sqrt(beta) * sum_e beta*chord(U_e,W_e)^2
```

The constants precede volume and fields, and U ranges over all SU(2).
The frozen kernel calibration is included by alpha=4*betaStart/beta on
the comparable-coupling window. `exists_current_center_comparison`
instantiates this geometry at the actual sourced next conditional's
minimum, with C equal to the existing current source-center constant and
threshold max(couplingThreshold(p),(32*C*p)^2). That center is chosen before
U. Every inherited first regular-prior, chart, exterior, source and
reference-lift hypothesis remains; the source reference index is not an
arbitrary nonlinear depth. The primitive Wilson action in the comparison
is not the generated prior in that current Hamiltonian. Its stationarity
does not cancel the primitive response alone. Generated-prior/Haar terms,
source minimum shifts, local normalizers and bad activities remain to be
paid under the same actual generated law; no entropy or full signed
reserve follows from this pointwise comparison.

The [Gaussian conditional-center diagnostic](../../../../../tools/yang-mills/averaged_conditional_centers.py)
and [recorded calculations](../../../../../tools/yang-mills/averaged_conditional_centers_results.json)
keep the full prior aliases and 49 non-tree cell coordinates. At prior penalty
four, coarse curvature bounded by one, and corner `(0,1,0,0)` in plane `(0,1)`,
the floating-point optima for `(side,depth,current penalty)` equal to
`(4,3,4)`, `(4,3,8)`, `(6,4,8)` and `(8,4,8)` are `0.3524801`,
`0.4830754`, `0.4979776` and `0.4986455`. The last run has primal-dual
gap below `1.9e-15` and solve residual below `2.3e-15`; earlier direct
Schur checks were not repeated in that run. The current penalty and
prior history are explicit independent parameters. A strict margin uniform in volume/depth and its nonlinear
counterpart remain open. These calculations enter no Lean theorem.

The [charged-center data](../../../../../tools/yang-mills/averaged_charged_centers_results.json)
extend the bridge to the physical complex norm of the two charged colors,
with Coulomb gauge and charged wrapping modes retained. There are 68 tested
positions across seven finite cases. Polygon LP estimates are numerical;
the separate [Arb verifier](../../../../../tools/yang-mills/charged_center_certificate.py)
reconstructs one dyadic witness using integer Fourier transforms, complete
alias sums and ball-matrix solves at 128 and 256 bits, without an optimizer.
On sides `16 -> 8 -> 4`, one prior Gaussian integration and penalty four
at both steps, the coarse adjoint phase is `(pi/4,0,0,0)`. Its coarse
curvature is strictly below one, but a fine conditional-mean plaquette
has norm above `0.356`; scaling the perturbation by `sqrt(2)` gives norm
above `0.503`. This rejects a half-threshold quiet-center estimate on
that enlarged radius domain, outside Lean. It does not refute an estimate
at actual adjacent radii or an activity retaining its reference minimum
price. If `beta_next >= beta-d`, `beta>0`, `d>=0` and `beta>=6*d`, the
thermal radius ratio is at most `sqrt(6/5)<1.1`; the running-coupling
estimate, a uniform mean margin and the nonlinear collar comparison
remain obligations.

The [complete Gaussian bridge diagnostic](../../../../../tools/yang-mills/averaged_gaussian_bridge.py)
and [recorded checks](../../../../../tools/yang-mills/averaged_gaussian_bridge_results.json)
evaluate curvature transport from Gaussian level `j` to `j+r`, with penalty
four at every level, all aliases and the full weighted gauge projection.
Independent rooted solves, charged conjugation and resonant zero-curvature
modes are checked. The finite calculations probe the `4^r` rescaling
without multiplying one-step norm envelopes. They do not prove a uniform
Gaussian or nonlinear center bound, a collar/reference partition estimate,
or the signed reserve.

[SU2WilsonAveragedHistoryStability.lean](SU2WilsonAveragedHistoryStability.lean)
proves a classical barrier uniform in volume and every positive depth:

```
delta = 2^(-80)
C = 2^56+48
kappa(alpha) = alpha/(2*(alpha+C)) > 0 for alpha>0
kappa(alpha)*min(Scoarse,delta) <= H_alpha
not WellCentered(history) -> kappa(alpha)*delta <= H_alpha
```

Here H_alpha is the actual finest Wilson action plus alpha times every
intermediate soft mismatch. `WellCentered` checks every actual mean at
every intermediate scale. All constants precede volume, depth and fields.
A comparison budget closes with amplification `2-4^(-J)<=2`; no generated
prior or kernel is reset. `no_cheap_classical_histories` excludes costs
tending to zero at fixed positive retained action, even when volume and
depth both vary. The attained minimum and absolute generated cost inherit
the barrier. For the identity-normalized generated free energy, the proved
threshold B(alpha,theta,n,j) follows volume and depth and precedes every
retained field with action at least theta. Its lower coefficient
`kappa(alpha)*min(theta,delta)/2` is uniform.

The later [SU2WilsonAveragedLocalHistory.lean](SU2WilsonAveragedLocalHistory.lean)
proves a full extensive classical comparison, stated below. A coupling
threshold chosen before volume and the required relative Haar entropy
remain open. The packets for the earlier truncated statement are
`currentYangMillsAveragedCoarseForce_packet`,
`currentYangMillsAveragedUniformClassical_packet` and
`currentYangMillsAveragedNormalizedBarrier_packet`.

[WilsonLatticeWindows.lean](WilsonLatticeWindows.lean) constructs actual
finite tensor-tent windows. Their gradient/mass ratio is at most `16/R^2`,
and the two-axis correlation is at least one quarter of their mass for
`2<=R<=L`. [WilsonCovariantLocalization.lean](WilsonCovariantLocalization.lean)
uses exact translated-window IMS identities and all twelve Hodge contacts.
If every translated support has actual fine Wilson action at most `delta`
in each plane, `0<=delta<=2^(-40)`, it proves

```
Gfull <= 4*Dplane+2^23*sqrt(delta)*M/R^2
```

Here M is the full imaginary-curvature energy. The same local premise
bounds the actual positive cubic and quartic moments, with constants
`72,2048` and `144,4096`. It implies small individual fine plaquettes;
it does not require small total action.

[SU2WilsonAveragedLocalStability.lean](SU2WilsonAveragedLocalStability.lean)
retains the actual cubic correction for every field, including zero means:

```
S(polarBlock)-Ecoherent <= 2^39*sum_p Vp^(3/2)+2^32*Q
```

At `delta<=2^(-200)`, the local premise gives, for every actual coarse V,

```
S(V)+(3/4)*(Sfine-Ecoherent)
  <= Sfine+2^60*sqrt(delta)*Sfine/R^2+(2^56+48)*softPenalty(V,U)
```

The hard-step left side additionally retains the actual coarse force
energy divided by `2^56`. Constants precede volume and fields. At
`R_i=2^i`, the relative error is at most `2^(-40)*4^(-i)`. The fine-window
premise must still be proved through actual histories or its exits paid
on regions of bounded overlap. This is not yet the requested extensive
history comparison from local coarse-plaquette smallness or a relative
integrated Haar-entropy bound. The exact packets are
`currentYangMillsWilsonLocalGradient_packet` and
`currentYangMillsAveragedLocalSoftStep_packet`.

[WilsonCovariantCutoff.lean](WilsonCovariantCutoff.lean) localizes the
actual Wilson curvature estimate to one cutoff support and its eight
adjacent translates. At per-plane action `0<=delta<=2^(-40)`,

```
G(chi*F) <= 8*Force_chi+2^16*Boundary_chi+2^18*sqrt(delta)*Mass_chi/L^2
```

The exact covariant product rules keep all boundary contacts. For a
normalized radius-R tent with `0<R<=L`, `Boundary_chi<=2*OuterAction/R^2`, with the
outer action explicitly on those nine supports. Weighted cubic and
quartic potential moments have the same local force and boundary control.
No assumption concerns distant fields.

[SU2WilsonAveragedSpatialWeights.lean](SU2WilsonAveragedSpatialWeights.lean)
constructs the positive adjoint of the actual rectangle stencil. It
preserves the constant weight one and a weighted coherent reserve with
leading action coefficient one. Iterated rooted weights and the actual
six-plaquette link incidence give, for `alpha>=0`, nonnegative local classical costs whose
sum equals the original finest action plus every soft mismatch, exactly
at every depth. Assigned finest-action support lies within radius less
than two in original lattice units. This is a cost partition, not yet a
local coercivity bound: the actual polar correction needs neighboring
plaquette planes and spatial buffers. Uniform local exit prices and the
relative integrated Haar entropy remain open. The packets are
`currentYangMillsWilsonCutoff_packet`,
`currentYangMillsAveragedSpatialCost_packet` and
`currentYangMillsAveragedSpatialSupport_packet`.

The actual weighted polar correction has a positive finite-curvature
payment in `polarCubicPull`. For coarse weights `0<=w<=1`, it is at most
`2^40` pointwise and is supported within six fine steps of an actual
coarse support. `weighted_polar_error_cubic` retains the actual ordered
path and connector data and introduces no factor from the region size.

At per-plane fine action `0<=delta<=2^(-200)` on the nine tent supports,
`0<R<=Lfine`, and scaled weighted coarse support within `R/2-6` of c,
`weighted_polar_error_small_cutoff` gives

```
weightedPolarError <= 2^(-42)*FineForce_chi+2^(-25)*OuterAction/R^2
```

The tent inequality alone does not give iteration. Its rescaled plateau
counterpart below pays actual fine force with a coherent reserve and
explicit local boundary action. The local-history theorem below closes
classical propagation through the actual stochastic histories;
identity-reference Haar entropy remains separate. The exact regional packet is
`currentYangMillsAveragedRegionalPolar_packet`.

The rescaled plateau construction keeps the leading action coefficient
one. For coarse core radius `P>=0`, taper `B>0`, and arbitrary actual fine
field and center, `plateau_force_le_local_reserve` proves

```
FineForce_chi <= 3072*WeightedCoherentReserve
                 +1572864*FineBallAction/B^2
```

The fine cutoff has core `2P+B/2+8`, taper `3B/2`, and doubled center;
`FineBallAction` is literal Wilson action within radius `2P+2B+64`.
Both ordered rectangle orientations and every shifted force contact are
retained. No small-field premise is needed for this reserve estimate.

For `B<=Lfine` and `FineBallAction<=delta<=2^(-200)`,
`local_hard_descent` gives

```
CoarseBallAction(block U,P) + WeightedCoherentReserve/2
  <= (1+2^72*sqrt(delta)/B^2)*FineBallAction
```

Constants precede volume, field and center. `WilsonLatticeWindows`
proves that tapers `(3/2)^j B0` have summable physical widths and squared
slopes; radii `r_(j+1)=2r_j+2B_j+64` stay within physical radius
`r0+4B0+64`. The hard-block
estimate is complemented by the actual local soft comparison in
`local_forceCorrected_soft_comparison` and `localEnvelope_nested_step`.
The packets `currentYangMillsAveragedLocalReserve_packet`,
`currentYangMillsAveragedLocalHard_packet` and
`currentYangMillsAveragedLocalSoft_packet` retain the precise local premise.

[WilsonWeightedAction.lean](WilsonWeightedAction.lean) defines the actual
weighted Wilson force, including both scalar contacts. For `0<=a<=1`,
its squared norm `E_a` is at most `48 S_a`. The local variational envelope
minimizes `S_a(W)+(K/4+12)*ChordEnergy_a(W,V)` over actual SU(2) fields.
For `K>=96` it lies between `S_a/2` and `S_a` and is monotone under
enlargement of nonnegative weights. These are comparison certificates;
they change no density or kernel.

[SU2WilsonAveragedLocalHistory.lean](SU2WilsonAveragedLocalHistory.lean)
proves full extensive classical stability. Define

```
delta = 2^(-200), C = 2^32+48
N = exp(140)*StrongCouplingCrossing.exponentialVolumeBound 4 1
kappa(alpha) = alpha*delta/(48*N*(alpha+C)) > 0
```

For every `alpha>0`, this coefficient is chosen before every volume,
depth, retained field and actual stochastic history:

```
kappa(alpha)*Scoarse(V) <= H_alpha(V,h)
```

There is no retained small-field premise or truncation of `Scoarse`.
Small local budgets bootstrap through all actual steps with amplification
at most two; large budgets pay the bounded retained plaquette. Action and
soft masks have original physical radius at most seventy and overlap at
most `N`. The attained minimum and absolute generated cost divided by
positive beta inherit the bound. The exact packet is
`currentYangMillsAveragedExtensiveHistory_packet`.

[SU2WilsonAveragedEntropy.lean](SU2WilsonAveragedEntropy.lean) pays the
actual kernel-normalizer correction by curvature for every path mean,
including zero. Put `A(s)=1024*(16+2*kernelCorrection s)`. Its recursive
curvature budget is sharpened by the exact suffix argument in
[WilsonHistoryNormalizerBudget.lean](WilsonHistoryNormalizerBudget.lean):
`sum_intermediate S <= J*H_alpha/min(1,kappa(alpha))`, with `J=j+1`.
For `alpha>0`, `epsilon>0` and fixed depth, the existing explicit
`normalizerThreshold alpha epsilon j`
precedes every volume, retained field and actual history. Above it,

```
beta*H_alpha <= actualHistoryCost <= beta*(1+epsilon)*H_alpha
```

`relativeDensity_classical_sandwich` integrates this comparison against
the actual product Haar measure. The new direct coefficient is
`A(alpha*beta)*J/min(1,kappa(alpha))`; its dependence on coupling and depth
remains explicit. These estimates retain all normalizers and do not cancel
the identity-reference vacuum entropy.
`classicalAction_zero_rigidity` fixes the whole rooted fine field at zero
cost, and `historyCost_zero_iff` identifies the exact finite-parameter
zero locus with the classical one when `alpha,beta>0`. A Haar Laplace
prefactor and the relative entropy comparison are not inferred.
The global `rootedDistance_le_action` gives
`D_root <= (65536+32/alpha) classicalAction` for every positive alpha,
volume and pair of fields, including zero path means. The reference lift
locates the fluctuations of the unchanged full-cell averaged law.

`SU2WilsonAveragedRooted` removes precisely the redundant tree variables
by exact Haar transport and keeps every auxiliary ordered product and
co-tree link. Its translated coordinates satisfy
`D_root = sum_i potential(u_i)`, and the actual one-step relative density
is their exact normalized-kernel integral. For every positive alpha,
before volume and every flat retained field, including nontrivial torus
holonomies, `flat_classicalAction_comparison` gives
`D_root/(65536+32/alpha) <= H_alpha <= (512+alpha/4) D_root`.
The actual finite-parameter kernel has a global exponential majorant.
`SU2HaarLaplace.tendsto_scaled_integral` gives the fixed finite-product
Haar Laplace limit with its exact Jacobian, assuming the stated pointwise
tangent limit. `SU2WilsonAveragedRooted.tendsto_relativeDensity_flat_scaled`
discharges that limit for the actual one-step Wilson law at every fixed
volume and flat background, including every normalizer. Its tangent is
half the true Hessian and obeys the volume-uniform bounds
`2 mass/(pi^2 (65536+32/alpha)) <= Q <= (256+alpha/8) mass`.
`tendsto_generatedFreeEnergy_flat` identifies the actual entropy limit
with `-log(Z_tangent(V)/Z_tangent(1))`. Eventual nonnegative flat free
energy requires `Z_tangent(V) <= Z_tangent(1)`. The exact matrix dictionary
and the small-alpha sign comparison are proved by the modules below. No
uniform convergence rate in volume or depth follows from this fixed-volume
theorem.

`SU2WilsonAveragedRootedHistory` extends the exact Haar coordinates through
all finite histories. Every section is translated relative to its actual
parent field. `chain_density_eq_noise` retains all coupled kernels and
uses gauge invariance of the generated prior and Fubini. For positive alpha,
its global noise-potential majorant has coefficient
`(65536+32/alpha) (R_j(alpha)+1)` before volume and all fields; its depth
dependence is explicit, including histories with zero path means.

`SU2WilsonAveragedHaarHistory` identifies the actual coupled-history tangent
as half the true joint Hessian. Its coercivity rate is
`2/[pi^2 (65536+32/alpha) (R_j(alpha)+1)]` before volume and every flat
holonomy, at each fixed depth. The tangent partition is finite and positive.
`tendsto_relativeDensity_history_flat_scaled` gives the exact full-history
Haar prefactor, and `tendsto_generatedFreeEnergy_history_flat` identifies
its relative entropy with `-log(Z_tangent,J(V)/Z_tangent,J(1))`.
All Schur factors and actual normalizers remain. The general tangent and
partition specialize exactly to the original one-step construction.
Eventual nonnegative actual free energy requires the corresponding
partition inequality, which is not assumed. The matrix-diagnostic dictionary
and volume-uniform finite-temperature errors remain open. The packets are
`currentYangMillsAveragedHistoryTangent_packet` and
`currentYangMillsAveragedHistoryHaar_packet`.

`SU2WilsonAveragedHaarQuadratic` computes that genuine coupled tangent:
`historyTangentAction_eq_firstJets` is `1/2 * (finestWilsonJet + alpha *
historyPenaltyJet)`, retaining every actual parent-child mean mismatch. The soft-gap acceleration terms cancel
at an aligned unit background. The supporting identities allow arbitrary
smooth field curves and flat retained holonomies. No intermediate bare
action is silently added, and every actual ordered path remains in its
mean derivative. The finite-parameter kernel normalizer correction is paid
in the preceding Haar limit rather than dropped from a finite-parameter
Hessian. This first-derivative identity does not identify a supplied Fourier
matrix or certify its determinant sign.

`SU2WilsonAveragedFixedRoot` gives independent coordinates for the same
actual coupled history. A shared `integral_chain_rooted_step` now handles
any continuous rooting reference; both coordinate constructions reuse it.
Each eliminated field is centered on its own fixed canonical reference.
The full noise potential is paid by
`2 (65536+32/alpha) 17^j (R_j(alpha)+1) H_alpha`, before volume and all
fields. This is a fixed-depth domination estimate with its depth growth
kept explicit. `fixedTangentPartition_eq` proves that the genuine Hessian
integral in these coordinates equals the parent-relative integral. Both
are exact limits of the same normalized Haar density, so no Jacobian is
left as a premise. The canonical references can be nonconstant parity
fields. The independent tangent also has its exact first-derivative formula,
using the shared aligned-history curve calculus rather than a separate
coordinate-specific derivative proof.

`SU2WilsonAveragedHaarFrames` identifies those references with any compatible
flat background family, including explicit constant Cartan square roots at
every scale. Each free group variable changes by a fixed conjugation that
preserves Haar measure. The full history cost, every finite-parameter kernel
normalizer and every intermediate coupling are unchanged. The induced
adjoint rotations preserve three-dimensional Lebesgue measure and then its
actual product; `freeTangentPartition_eq` therefore identifies the raw
background Gaussian partition without a supplied Jacobian.

`SU2WilsonAveragedCartanJets.freeTangentAction_charged` computes the charged
restriction of that actual joint tangent at all finite depths. It is one
half of the finest phased Maxwell energy plus alpha times the sum of every
parent-child mismatch. Tree amplitudes are zero, and every actual free
link variable remains. These are exact real-space ordered-path identities.

The neutral sector is now identified as well. `historyCost_neutral` proves
that compatible constant Cartan backgrounds cancel from the complete actual
history cost on torus-valued fluctuations, at every real finite coupling.
All normalizers remain. Its genuine neutral Taylor coefficient is therefore
background independent. A global Cartan half-turn fixes the neutral color
and reverses the charged pair; this exact stabilizer symmetry and the
quadratic parallelogram identity force every mixed term to vanish.

The true product Lebesgue measure splits into the two sectors, with no extra
factor. `historyTangentPartition_color_factorization` and
`historyTangentPartition_ratio_charged` prove factorization and cancellation
of the common neutral integral. Both Gaussian factors are positive and
integrable for alpha>0. Thus `tendsto_generatedFreeEnergy_charged` identifies
the actual flat free-energy limit with minus the log of the complete charged
integral ratio, at each fixed finite volume and depth. Explicit compatible
circle roots supply nonvacuous families.

[SU2WilsonAveragedGaussian.lean](SU2WilsonAveragedGaussian.lean) identifies
the complete complex row operator and its Gram matrix. The rows retain the
finest phased plaquette curl exactly once and every parent-child mismatch.
The actual connector derivatives are proved zero on the free coordinates;
the full translate average remains. The matrix is positive definite, with
coordinate coercivity `2*fixedNoiseRate(alpha,j)/pi^2` before volume and
compatible flat background. Its depth dependence is explicit.

The reusable
[GaussianMatrixIntegral.lean](../../ProbabilityTheory/GaussianMatrixIntegral.lean)
proves the exact positive-Hermitian Gaussian ratio under the genuine product
Lebesgue measure by real Haar transport. No extra Jacobian is assumed.
`historyTangentPartition_ratio_det` identifies the complete actual ratio;
`tendsto_generatedFreeEnergy_det` gives the limit
`log(det M_background.re)-log(det M_identity.re)` at fixed volume and depth.
A strictly smaller background determinant implies actual negative free
energies at arbitrarily large beta. The determinant comparison and
volume-uniform relative finite-temperature errors remain open.

[SU2WilsonAveragedFourier.lean](SU2WilsonAveragedFourier.lean) proves the
complete one-step finite momentum reduction. The parity-cell geometry,
periodic seam phases and all sixteen paths are exact. The 49 free cell
directions are identified with the actual rooted indices. The Fourier
transform is invertible; its inverse and discrete Parseval retain the
counting-measure factors. Every cell Gram matrix is positive definite at
rate `2*fixedNoiseRate(alpha,0)/pi^2` before volume, momentum and compatible
flat background. A common positive finite Haar scalar is proved to cancel,
so the actual tangent ratio equals the full product of cell determinant
ratios. `momentumEquiv` identifies all characters with the torus momenta.
The nonlinear one-step free-energy limit has exactly this product.
Multi-step identification is in `SU2WilsonAveragedAlias`; the determinant
comparison remains open.

[SU2WilsonAveragedSchur.lean](SU2WilsonAveragedSchur.lean) proves exact
all-depth Schur elimination of the actual charged Wilson Gram matrix.
The finest action starts as Maxwell; subsequent eliminations carry the
generated link precision `alpha I-alpha^2 Q H^{-1} Q*`, keeping all older
mismatch penalties. Both conditional and remaining history precisions
inherit positivity. The full determinant is the complete product of all
conditional determinants, at their changing volumes. The actual Haar
free-energy limit uses this product at every fixed finite volume and
depth. The reusable `GaussianSchurComplement.partition_fromBlocks`
factors the genuine Gaussian integral, including its conditional
normalization. The exact Fourier identification is in `SU2WilsonAveragedAlias`;
the small-alpha physical determinant ordering is in
`SU2WilsonAveragedGaussianOrdering` below. Uniform finite-beta relative errors
remain an additional obligation.

[SU2WilsonAveragedAlias.lean](SU2WilsonAveragedAlias.lean) identifies the
complete recursive Fourier product with the actual Wilson Haar tangent
at compatible constant Cartan backgrounds. Every coarse character has
exactly sixteen fine extensions; `aliasEquiv` enumerates them as `p+L*epsilon`, with the exact half-momentum and corner
phases. Restriction to all 49 actual free directions gives the factor
`1/16` and the full alias matrix. The physical block and its adjoint,
conditional inverse and generated four-component symbol agree mode by
mode. Conditional determinants factor over every momentum by linear
conjugacy. The first conditional cell equals the existing one-step cell
Gram. `chargedDeterminant_eq_symbolProduct` retains every generated Schur
factor, and `tendsto_generatedFreeEnergy_symbolProduct` gives the actual
fixed-volume, fixed-depth Haar limit. `tendsto_calibrationCorrection`
instantiates the side-three two-step flat toron. A negative computed
correction implies actual negative free energies at arbitrarily large
beta; that numerical inequality is an explicit premise in
`calibration_frequently_negative`. Interval computations and the Lean
axiom audit remain distinct evidence.

[MaxwellAveragedBackgroundSoft.lean](MaxwellAveragedBackgroundSoft.lean)
extends the soft-history estimate to compatible unitary background phases.
Squared link mass contracts by `1/4`, so the final curvature of the sum of
propagated errors is at most `32` times the total mismatch squared mass. The coefficient
`alpha/(alpha+32)` precedes volume, depth and flat holonomy.
[WilsonFlatKineticComparison.lean](WilsonFlatKineticComparison.lean)
proves the geometric quadratic comparison at arbitrary compatible flat
SU(2) backgrounds, including inhomogeneous and noncentral fields. The
actual deterministic polar center contracts curvature energy with
coefficient one. Its derivative is the canonical transported average plus
an explicit coarse gauge gradient. The canonical average contracts counting
squared mass by `1/4` and maps fine gauge gradients to coarse ones.
Gauge compensation retains every actual mismatch; its propagated
curvature cost is at most `32` times their total squared mass. Thus
`alpha/(alpha+32)` times the coarse curvature is bounded by the finest
curvature plus `alpha` times every mismatch, before volume, depth and flat
background. The coefficient is `1/9` at `alpha=4`. The existing rooted
reference family instantiates these hypotheses over every flat retained
field. The soft-penalty and one-step classical Wilson Hessians are
identified exactly; the quadratic Taylor coefficient is half the Hessian.
The geometric history comparison is instantiated with exact rooted Gaussian
elimination below. Curved or spatially weighted reserves and nonlinear
source normalizers and bad regions remain separate.

[WilsonFlatKineticElimination.lean](WilsonFlatKineticElimination.lean)
constructs the complete real row map of the actual rooted joint Hessian,
with all three physical colors and every intermediate mismatch. The true
normalized-kernel cost has half its squared norm as its pointwise thermal
tangent at every flat retained field. Exact Gaussian elimination uses
[HilbertQuadraticElimination.lean](../../Analysis/HilbertQuadraticElimination.lean)
and retains the full background-dependent Haar tangent partition. The
resulting Schur cost is at least `alpha/(2*(alpha+32))` times the coarse
covariant curvature, before volume, depth and flat background. For
`alpha >= 4`, the coefficient is `1/18`. The next physical soft-block
tangent gives a root-coordinate gap of `4 * uniformConditionalRate 4`;
any selected leading plaquette-curvature tilt with `0 <= t <= 1/64`
retains `2 * uniformConditionalRate 4`. No Cartan classification or
identity-background determinant substitution is used. These are leading
Gaussian bounds and a pointwise joint-cost limit. Uniform marginal
Laplace errors, finite-beta generated curvature, fixed spatial weights,
nonlinear source moments and normalized bad-region estimates remain open.
The fractions are stiffness lower bounds, not an RG contraction gain.
The explicit matrix dictionary below retains its stated Cartan hypotheses.

[WilsonFlatGaussianSources.lean](WilsonFlatGaussianSources.lean)
re-derives normalized regional source bounds from the complete current
Gaussian form at every flat background. Its density retains the finer
Schur cost and the next actual polar-block derivative. For the tangent
`F_T` of the selected frozen nonlocal reference energy and penalty
parameters `alpha, delta >= 4`, every
`0 <= t <= WilsonKineticResponse.sourceRate` gives
`log E exp(t*beta*F_T/2) <= 6*card T` and leaves a conditional gap
`(7/4)*uniformConditionalRate 4`. Constants precede volume, finer depth,
reference index, positive beta and flat background. Ordered connector
conjugations and all three colors remain; there are exactly nine real
source rows per selected anchor plaquette. The actual nonlinear source
has `F_T/2` as its quadratic Taylor coefficient in the rooted Haar chart.
[GaussianRealRows.lean](../../ProbabilityTheory/GaussianRealRows.lean)
provides the reusable real-row Gram and normalized Gaussian moment bridge.
These estimates do not pay nonlinear generated-law sources, curved
spatial comparison, sourced minimum shifts or bad-region interfaces.
The current Gaussian conditional also has a minimizing retained-field
shift with `4*gamma*mass(m) <= delta*mass(A)`, uniformly in volume and
finer depth, where `gamma = uniformConditionalRate 4`. This bounds the
current shift, not the combined shift of every eliminated history level.

[WilsonFlatGaussianSourceTrace.lean](WilsonFlatGaussianSourceTrace.lean)
prices the same normalized reference source by the complete source covariance
`C H⁻¹ C*`, retaining the generated Schur precision and the next block term.
Writing `u=9*energyUpper*t`, its logarithmic moment is at most the smaller of
`6*card T` and `u*Re tr(C H⁻¹ C*)/(2*(1-u))`. At the unchanged source rate it
also satisfies `log E exp(t*beta*F_T/2) <= 6*kappa*card T`, where
`kappa=localHistoryCoercivity 4`. The hypotheses remain `alpha,delta>=4`,
`beta>0`, a flat retained background and `0<=t<=sourceRate`; constants precede
volume, finer depth, reference index and background. The source rows are the
existing scaled reference rows, so their covariance trace lies in
`[0,9*card T]`. The count is by source anchors, not bad-region seeds.
[GaussianSourceTrace.lean](../../ProbabilityTheory/GaussianSourceTrace.lean)
supplies the reusable estimate and its bounded-nonlinear-weight corollary,
which keeps the perturbed potential's own infimum and the existing Lipschitz
displacement and noise costs. No curved generated-Haar comparison, connected
activity estimate or signed reserve follows from these Gaussian bounds.

[WilsonHaarSchurResponse.lean](WilsonHaarSchurResponse.lean) preserves the
actual generated partition under left translation of the independent
SU(2) noises. Its complete Gaussian minimizing shift removes the leading
retained score for every fluctuation. The exact generated curvature is
`2*beta*generatedQuadratic(A) + E[Rcontact] - Var(Rscore)` under the full
normalized Haar-coordinate posterior, including every field-dependent
kernel normalizer. The Gaussian law is not substituted for this posterior.
At a flat background and zero noise, `Rscore = 0` and
`0 <= Rcontact <= 2^22*mass(m)`. For `0 <= r <= 1/66` and every noise
coordinate of norm at most `r`, its absolute contact is bounded by
`2^24*(1+alpha)*beta*r*(mass(m)+mass(A)) + 2^22*mass(m)`.
The coefficients precede volume and finite depth; the full history-shift
mass remains explicit. These pointwise bounds do not pay full-law contact
or score moments, compare counting mass with the fixed spatial kinetic
norm, or normalize connected bad-region interfaces. A positive nonlinear
signed reserve remains open. Generated flat-holonomy interactions are
retained in the remainder and cannot be discarded by a curvature-only bound.

[WilsonCurrentWard.lean](WilsonCurrentWard.lean) proves global colour
Ward identities for arbitrary selected root marginals at the identity
retained field. The first action jet and every mixed Hessian entry between
distinct colour axes vanish, for all real `beta`, `alpha`, volumes and
finite depths. Every complementary group variable and all finer histories
keep their full Haar law. Complementary left translations preserve the
selected partition; their score has exact mean zero. The selected action
Hessian is `E[contact] - E[score^2]` under one unchanged normalized
complementary law. The actual selected Haar-coordinate factor adds exactly
`(2/3)*sum_i norm(A_i)^2`. Its potential is identified with the normalized
selected density, up to the constant generated partition. These exact
cancellations leave the diagonal signed reserve and its spatial estimates
open; they give no running-coupling law.

[WilsonHaarCompensation.lean](WilsonHaarCompensation.lean) constructs a
smooth field-dependent score correction on the full SU(2) Haar chart. It
has exact mean zero and an integration-by-parts covariance identity under
the unchanged normalized Wilson law. Its inverse equation uses the actual
raw action Hessian plus `(4/3)*countingMass`; both the Haar volume and the
field divergence contribute. At the identity background, nonnegative
`beta,alpha` make this finite equation positive without assuming a
nonlinear generated-law gap. The existing `fixedChartCost` is reused.
All finite-order jets exist, including at zero path means; this supplies
no quantitative all-order response bounds.

The same Haar-compensation module also proves a general positive-form
normal form in `QuadraticTrace`. With `K=D2H(0)+(4/3)*mass` positive and
`Q=D2f(0)`, let `C0=-(1/2)*K.inverse*Q`, `d_i=localTrace_i(K.inverse)`,
`t_i=localTrace_i(C0)/(1+d_i/3)` and
`C=C0-(1/3)*K.inverse*Diag(t)`. The denominator is at least one,
`localTrace_i(C)=t_i`, and the complete quadratic jet of `f+U_C` vanishes.
The actual Haar mean of `U_C` is zero; its constant `-sum_i t_i` and
linear response `DH(0)(C B)` stay explicit. No colour-Ward or stationary
action hypothesis is used. A source collar in the input columns of `Q`
is preserved by this same `C`; output locality does not follow.

For the actual primitive law, the existing thermal threshold gives
`K >= (beta*kineticRate(alpha)/4+2/3)*mass` for every volume and
thermally regular retained field, including curved ones. The scalar rate
and threshold precede volume and fields. This supplies the primitive
instance of the general quadratic cancellation. Generated-level
positivity, uniform kinetic/spatial coefficient bounds and nonlinear
remainder moments remain unproved. The trace contact `2/3` is separate
from the selected-coordinate Haar contact with the same numerical value.

[WilsonCurrentScoreNormalForm.lean](WilsonCurrentScoreNormalForm.lean)
instantiates the correction for every selected root set, with all
complementary variables and finer histories integrated under their actual
full Haar law. For every finite volume and depth and arbitrary source
frames, `current_score_quadratic_normalForm` cancels the complete quadratic
noise jet when `beta,alpha >= 0`. The correction has zero value and first
jet, so the original linear score stays explicit. It is chosen separately
for each finite system; a uniform spatial norm is not asserted.
`current_corrected_signed_hessian` retains the corrected score square and
both added contact terms. `current_corrected_coordinate_hessian` also
retains the distinct selected Haar contact `(2/3)*sum_i norm(A_i)^2`.
The identities use every actual normalization and hold for all real
`beta,alpha` when a correction is supplied. Positive signed reserve,
curved and winding-background comparison, full-law remainder bounds and
inductive source preservation remain open.

[WilsonHistoryNormalizerBudget.lean](WilsonHistoryNormalizerBudget.lean)
removes the coarsest field exactly and charges every intermediate curvature
to its finer suffix. For `alpha>0`, the resulting nonlinear budget is linear
in `J=j+1`, with rate `min(1,localHistoryCoercivity(alpha))`, before volume,
fields and histories. The actual cost comparison uses the existing global
normalizer coefficient even at zero path means; centered histories have
coefficient `16384` instead. This replaces the older exponential curvature
majorant without changing the Haar law or transporting source envelopes.

For `alpha>=4`, every flat retained background and arbitrary tangent frames,
`normalizer_second_kinetic` bounds the complete actual normalizer contact by
`147456*J` times the Gaussian row form. The actual joint Hessian at zero lies
between `beta*P` and `(beta+147456*J)*P` for `beta>=0`.
`stationary_normalizer_kinetic` gives `294912*J*generatedQuadratic` after the
complete Gaussian minimizing lift. `current_regularized_linear_window`
compares the actual identity-background correction form with
`beta*P+(4/3)*countingMass`, within a factor two when `147456*J<=beta`.
This is an origin Hessian comparison. Spatial coefficient norms, full-law
score variance and contacts, curved generated actions, source normalizers,
bad interfaces and a repeatable linear-depth RG theorem remain open.

[WilsonBoundaryScoreForcing.lean](WilsonBoundaryScoreForcing.lean) identifies
the actual retained-boundary score with zero compensating history shift as
a function of its adjacent rooted path means. All older kernels and
normalizers remain in the law. For source frames bounded by `a`,
`actual_score_second_weighted` bounds the quadratic-forcing row sum by
`2304*exp(4*eta)*abs(alpha*beta)*a` for every `eta>=0`, volume, finite depth,
retained field and independent unit frames, including diagonal contacts.
The derivative is at the fixed-chart origin. Each mean uses at most 32
roots and each root enters at most two means.

The complete flat-history row form controls its coarsest roots with
`Gamma=1/(147474*pi^2)` for `alpha>=4`, before volume, depth and flat
holonomies. `actual_bounded_score_normalForm` chooses, at the identity
retained field and `beta>0`, coefficients whose per-colour kinetic energy
is at most `(36*alpha*a/Gamma)^2` times the input energy. These same
coefficients cancel the full bilinear quadratic score jet and have zero
correction value and first jet. For `alpha<=8`, the coefficient is at most
`(288*a/Gamma)^2`. The original linear score stays explicit. The spatial
forcing estimate is not a spatial norm of the solved correction. Nonzero
history shifts, spatial correction norms, curved or winding correction
forms, full-law remainder moments and the signed reserve remain open.

[WilsonCurrentScoreForcing.lean](WilsonCurrentScoreForcing.lean) proves the
corresponding kinetic bound for actual selected-current scores with zero
complementary shift. The coarsest coordinate score depends on only the first
two root layers, exactly at every configuration and background. The full
normalized history law stays unchanged. For every flat background,
`prefix_kinetic_gap` bounds their mass by `N*P`, where
`N=(2*Gamma+8/9)/Gamma^2` and `P` is the complete kinetic row form.

For `4<=alpha<=8`, `beta>=1` and frames bounded by `a>=0`, chosen before
volume and finite depth, `selected_score_second_kinetic_sq` gives
`abs(D2 score(0)[B,C])^2 <= (134*beta*factorThirdBudget*a*N)^2*P_S(B)*P_S(C)`.
Here the reference is the identity, the selected set is any set of coarsest
roots, `P_S(B)=P(complementL S B)`, and `factorThirdBudget` is the existing
explicit normalized-kernel third-jet constant. The genuine variable-retained
kernel is included. Each history root enters at most 67 factors.
`bounded_current_score_normalForm` chooses coefficients with
`P_S(axis_c(C_c B)) <= (67*factorThirdBudget*a*N)^2*P_S(B)`, cancels the full
bilinear quadratic score jet, has zero correction value and first jet, and
preserves zero corrected-score mean under the actual complementary Haar law.
The same coefficients can be inserted in `current_corrected_signed_hessian`,
which retains both derivative contacts and the full corrected second moment.
These origin bounds do not estimate those full-law terms, a spatial inverse
norm, nonzero history shifts or curved-background corrections. The actual
kinetic-relative source constant and positive signed reserve remain open.

[WilsonCurrentScoreRemainder.lean](WilsonCurrentScoreRemainder.lean) proves a
source-local cubic Taylor remainder for the actual selected score at the
identity reference, with zero complementary shift. The selected set can
be any set of independent history roots. Each normalized factor depends
on at most two adjacent root layers. Its fourth derivative is bounded by
`2*beta*F4` at every finite depth, with the explicit positive constant
`F4=factorFourthBudget`, for `0<=alpha<=8` and `beta>=1`.

Write `R(B)=f(B)-f(0)-Df(0)B-(1/2)*D2f(0)[B,B]`. For frames bounded by
`a>=0`, `selected_score_cubic_remainder` gives
`abs(R(B)) <= (67/3)*beta*F4*a*sum_(i in collar(S)) norm(B_i)^3`.
Only roots in the interaction collar must have norm at most `1/66`;
all other roots are unrestricted. The collar has at most `2212*card(S)`
roots. At radius `p/sqrt(beta)` with `(66*p)^2<=beta`, this becomes
`(148204/3)*F4*a*p^3/sqrt(beta)*card(S)`. The thermal-window version
keeps the common raw history coupling `beta` separate from a chart scale
`b>0`: if `beta<=2*b` and `(66*p)^2<=b`, its coefficient is `296408/3`
and its denominator is `sqrt(b)`. These constants precede volume,
finite depth, selected roots and frames.

The true constant, linear and full mixed quadratic score jets are retained.
For any actual Haar correction, `selected_corrected_remainder_bound`
keeps the additional term `abs(U_C(B)+(1/2)*D2f(0)[B,B])` explicit.
Its full-law moments and spatial coefficient estimates are not proved.
Squaring the pointwise cardinality bound does not give a variance bound
proportional to the source size.
The raw local bound does not condition or replace the generated measure,
and does not convert physical small-plaquette sectors to small root-log
coordinates. That chart conversion, curved-background corrections,
normalized bad-region estimates, the actual kinetic-relative source
constant and the positive signed reserve remain obligations. The thermal
power is not an RG contraction or a running-coupling law.

[WilsonCurrentScoreEnergy.lean](WilsonCurrentScoreEnergy.lean) replaces a
maximum-frame/cardinality estimate by the actual source mass for the same
identity-background Haar correction coefficients. Choose `4<=alpha<=8`
and `beta>=1` before volume, finite depth, a selected set `S` of embedded
coarsest roots and arbitrary frames `A`. Let `P_S` be the complete
complementary kinetic row energy, `F3=factorThirdBudget`, and
`N=twoLayerBudget`. The explicit local profile `W(A,B)` retains both
source and noise masks. The same coefficient solve satisfies
`P_S(axis_c C_c B) <= 67*F3^2*N*W(A,B)`.

If only the source collar has root radius `r>=0`, this is at most
`4489*F3^2*N*r^2*mass(A)`; distant roots are unrestricted. For every
finite family `B_a` orthonormal in the kinetic row norm,
`sum_a P_S(axis_c C_c B_a) <= 444411*F3^2*N^2*mass(A)` per colour,
or three times that jointly. A full frame of the actual row range is
constructed, so this is a kinetic Hilbert-Schmidt bound. It uses no
uniform counting-mass gap for the entire history. The shared
[QuadraticRowFrames](../../Analysis/QuadraticRowFrames.lean) proves the
finite-frame dual Bessel bound and the full row-range lift construction.

The complete origin form `K=D2H(0)+4/3*mass` also satisfies
`K(axis_c C_c B,axis_c C_c B) <= 67*beta*F3^2*N*W(A,B)`.
Its auxiliary mass pays the output counting mass without using a
counting gap for the whole history. Under the normalized reference,
`b*E sum_c mass(axis_c C_c B) <= (3999699/2)*beta*F3^2*N^2*mass(A)`.
If `beta<=2*b`, the expectation is at most
`3999699*F3^2*N^2*mass(A)`. This window is an explicit hypothesis;
no running-coupling law follows from it. The coordinate-to-field map
is shared by the output mass, regularized energy and kinetic row marks.

The nested `Gaussian` namespace defines the complete classical kinetic
reference with density proportional to `exp(-b*P_S(B)/2)` and its full
product-Lebesgue partition. For the SAME coefficients, for every `b>0`,
`b*E sum_c P_S(axis_c C_c B) <= 2666466*F3^2*N^2*mass(A)`.
The coefficient choice precedes `b`. Its actual Haar correction still
has zero constant and first jet, cancels the complete quadratic score
jet, and preserves the original full-Haar mean. The shared
[GaussianRowMoments](../../ProbabilityTheory/GaussianRowMoments.lean)
justifies the normalized second-moment estimate from exponential
integrability and the dual row bound.

The Gaussian reference is distinct from the actual nonlinear generated
Haar law. These coefficient bounds alone do not give source-mass estimates for
the full nonlinear correction or both derivative contacts, its output spatial
tails, curved/winding generated laws, sourced regional normalization,
local bad-region interfaces, the actual kinetic-relative source constant
or a positive signed reserve. The original common history parameters
and all field-dependent normalizers remain unchanged.

[WilsonHaarCorrectionMoments.lean](WilsonHaarCorrectionMoments.lean)
uses two integrations by parts under the actual full-Haar law. For a
linear coefficient `C_c` independent of colour-`c` inputs, let
`Y_c=axis_c C_c B`, `V_c(i)=a_i(B)*Y_c(i)` and
`a_i=sinc(norm(B_i))^2`. Then
`E U_c^2 = E [D2H(B)(V_c,V_c) + sum_i g_ic(B)*(C_c B)_i^2]`,
where `g_ic=2*(D_ic a_i)^2-a_i*D_ic^2 a_i`.
The geometry equals `2/3` at the origin and has absolute bound
`144*exp(4*r)` at local root radius `r`. This complementary geometry
and the selected-coordinate Haar contact remain separate. No division by the Haar
Jacobian or regular-chart conditioning is used.

For the same actual current coefficients, choose `4<=alpha<=8,beta>=1`
before volume, finite depth, selected coarsest roots and arbitrary source
frames. Keep the identity retained reference, selected coordinates zero
and zero complementary shift. Define the signed remainder
`R_c=D2H(B)(V_c,V_c)-K(Y_c,Y_c)` and the explicit constant
`T=(67+(201/4)*144*exp(4*pi))*F3^2*N`. The full nonlinear correction obeys
`E U^2 <= 3*sum_c E R_c + 9*beta*T*E W(A,B)`.
Every expectation here uses the actual normalized complementary current
Haar law. The same coefficient choice keeps its original mean and
cancels the full quadratic score jet.

The second derivative-contact mean is exactly `E U^2`. The first has
`(E D_C f)^2 <= Var(f)*E U^2` and, for `epsilon>0`,
`2*abs(E D_C f) <= epsilon*Var(f)+E U^2/epsilon`.
These are bounds on signed means, not mean absolute contacts or
restricted bad-region estimates. The following local factor comparison
reduces the profile and signed Hessian remainder further; Gaussian
reference moments do not pay its remaining bad-field contributions.

[WilsonCurrentHessianRemainder.lean](WilsonCurrentHessianRemainder.lean)
uses the exact colour symmetry at the identity retained reference:
`D3H(0)(B,axis_c y,axis_c z)=0`. With every normalized factor and its
fourth jet retained, the regular-factor error is quadratic in the root
radius. For `0<=r<=1/66`,
`R_c <= (201*beta*F4*r^2-4/3)*mass(Y_c)+badCorrectionEnergy_c`.
The last term is a SIGNED sum of the same factor errors over factors
whose own support fails regularity. The input profile separately obeys
`W <= 67*r^2*mass(A)+badProfile`. Its nonnegative bad part vanishes
when only the selected source collar is regular. No global chart event
replaces the original normalized law.

Write `T(u)=currentMomentBudget+(40401/4)*u*F4*F3^2*N`. For
`4<=alpha<=8,beta>=1,p>=0,b>0,b>=(66*p)^2,beta<=2*b`, choose these
parameters before volume, arbitrary finite depth, selected coarsest
roots and arbitrary frames. The SAME Haar-mean-preserving correction
coefficients, chosen before `b,p`, satisfy
`E U^2 <= 1206*p^2*T(2*p^2)*mass(A)
 +9*beta*T(2*p^2)*E badProfile+3*sum_c E badCorrectionEnergy_c`.
Every expectation is under the unchanged actual complementary Haar law;
integrability of both local bad terms is proved. The regular contribution
has no factor depending on volume or depth. Common raw history parameters
remain explicit; the thermal window is a hypothesis about `b`.

The local comparison leaves two actual bad-term expectations. The following
source dictionary treats the input term; the signed correction-output term
remains. Moving-centre chart conversion, curved/winding backgrounds, fixed
spatial output estimates, the actual kinetic-relative source constant,
sourced minima and normalized interfaces remain obligations.

[WilsonCurrentSourceGeometry.lean](WilsonCurrentSourceGeometry.lean)
connects the input profile to actual physical insertions. A coarsest score's
touching factors use only the first two independent root layers, while every
finer history stays in the normalized probability law. The positive insertion
`activeEnergy` keeps nearby plaquette potentials and the actual soft-kernel
mismatch, including the parent contribution for a second-layer root. Its
one-step curvature stencil has at most 264 plaquettes. On the principal
root domain, `norm(activeProjection B i)^2 <= 8*activeEnergy V B i`.

For arbitrary frames, `profileLoad_spatial` bounds the exponential spatial
mass of the input loads by `2211*exp(4*eta)` times the corresponding source
mass, for every `eta>=0` before volume and finite depth. The loads vanish
at distance greater than four from the selected roots. This does not bound
the spatial output of the solved correction.

Write `F_f` for the sum of these physical insertions on the actual factor
support and `w_f` for its squared masked source frame. A bad touching factor
forces `F_f > r^2/8`. Under the SAME actual complementary Haar law,
`E badProfile <= (16/t)*exp(-t*r^2/16)*sum_f w_f*E exp(t*F_f)`.
`factorSourceRatio_eq_partition` identifies each moment with its actual
source-modified partition ratio, retaining all kernel normalizers.

If these ratios at `t=rho*beta` are bounded by `exp(h)` for the touching
factors, `mean_badProfile_of_sources` gives
`beta*E badProfile <= (1072/rho)*exp(h-rho*beta*r^2/16)*mass(A)`.
With `b<=beta`, radius `p/sqrt(b)` gives exponent `h-rho*p^2/16`.
`current_joint_thermal_source` then bounds the actual correction moment by
`[1206*p^2*T(2*p^2)+(9648/rho)*T(2*p^2)*exp(h-rho*p^2/16)]*mass(A)
 +3*sum_c E badCorrectionEnergy_c`, on the preceding thermal window.
The ratio bound is an explicit hypothesis, still unpaid uniformly in
volume and depth. It must follow from the current generated form, with
sourced minima and interfaces retained, rather than from repeated source
transport. This auxiliary mixed insertion does not replace the calibrated
physical source of the fixed integration contract.
The identity retained field, selected coordinates zero and zero
complementary shift remain the scope of this moment theorem.

`flat_fine_nonzero_root` exhibits a zero-curvature fine field with root
noise energy one, principal logarithm `pi/2` and soft gap one relative to
the identity retained field. `no_curvature_only_root_domination` therefore
rules out paying the rooted displacement by bare Wilson curvature alone.
The mixed insertion keeps its necessary kernel cost. Neither the input
source reduction nor its spatial load bound proves the signed marginal
reserve, nonlinear preservation or an RG gain.

[WilsonKernelGlobalJets.lean](WilsonKernelGlobalJets.lean) proves the
actual normalized-kernel derivative bounds on the complete quaternion
centre domain, including zero. The logarithmic Hessian is exactly the
same-law covariance times `s^2`; its norm is at most `2*s^2`.
At zero centre the real-direction Hessian is exactly `s^2/4`, so a global
linear-in-`s` second-jet bound is impossible. This leaves regular-domain
estimates and paid bad sectors intact.

With `R=exp(pi)+1` and `G=4096*R^2`, every actual history factor on the
principal root domain has second-jet norm at most `2*beta^2*G`, for
`0<=alpha<=8`, `beta>=1`, before volume, retained field and finite depth.
Ordered paths, all normalizers and the changing retained-link term remain.

[WilsonBadCorrectionEnvelope.lean](WilsonBadCorrectionEnvelope.lean) puts
`D=2*G+2*F4+2*pi*F3` and proves
`E abs(badCorrectionEnergy_c) <= beta^2*D*E badCorrectionMass_c`.
The nonnegative mass sums the SAME solved correction outputs over the
actual bad factors. It is distinct from the local input profile.
All expectations use the full current complementary Haar law.

`current_joint_global_moment` and `exists_current_global_correction`
give the unconditional estimate `E U_C^2 <= beta^3*C_global*mass(A)`,
with `C_global=603*pi^2*((13467/4)*D*F3^2*N+currentMomentBudget)`.
Choose `4<=alpha<=8`, `beta>=1` before volume, finite depth, selected
coarsest roots and arbitrary frames. The retained field is identity and
the complementary shift and selected coordinates are zero. The same
witness keeps lower jets, full mixed quadratic cancellation and Haar mean.
`current_joint_thermal_output` instead retains the source-ratio hypothesis
and the explicit term `3*beta^2*D*sum_c E badCorrectionMass_c`.

The global bounds precede volume and depth and have polynomial coupling
cost. At identity and zero selected logs,
`current_joint_thermal_output_zero_fiber` pays the input profile from
the pinned source estimate and retains the bad output energy.
`mean_hessianProbe_zero_fiber` bounds the mean Hessian contact for every
fixed direction by its zero-noise value plus or minus
`meanContactError(alpha,j,beta)*mass(Y)`. The error is uniformly bounded
in coupling and volume at each fixed depth. The selected-coordinate
lower bound includes the exact Haar contact and subtracts the full
score variance.

[WilsonCurrentCorrectionLocality.lean](WilsonCurrentCorrectionLocality.lean)
uses the actual regularized colour precision divided by `beta`, including
the kernel normalizer Hessian and diagonal mass. Choose `4<=alpha<=8`
and a depth `j` before `beta>=1`, volume, pins and directions.
`precision_inverse_exp` gives inverse decay for the range-four precision
in the root-origin pseudometric. Local third forcing and the inverse give
`coefficient_weighted_rows_sq` with rate `inverseRate(alpha,j)/2`
and row-square budget `D_row=rowSquareBudget(alpha,j)` per unit source mass.

At identity and aligned pins, for `beta>=normalizerThreshold(alpha,1,j)`
and every `r>=0`, `mean_badCorrectionMass_zero_fiber` gives
`beta*E badCorrectionMass_c <= (134/sigma)*exp(17*h-sigma*beta*r^2/2)*D_row*mass(A)`
under the full complementary law. Here `sigma=logSourceRate(alpha,j)`
and `h=noiseSourceEntropy(alpha,j)`. This pays the output energy for the
same correction. For selected coarsest roots the mean-preserving
correction cancels the quadratic score jet and satisfies
`E U_C^2 <= correctionMomentBudget(alpha,j)*mass(A)`.
The signed reserve still requires the matched score variance and
reference comparisons on the regular retained domain.

[WilsonCurrentStationaryResponse.lean](WilsonCurrentStationaryResponse.lean)
uses the same full pinned law at identity and zero selected logs.
It solves the finite-coupling regularized free form against the selected
score's linear jet. The Haar-amplitude divergence correction preserves
the mean and cancels that jet. The origin Schur reserve uses
`currentRate=1/(147474*pi^2)`, independent of finer history depth.

`mean_current_mixed_contact_error` pays the actual mixed derivative
using only the first two history layers. The kinetic bound on the
stationary shift controls their mass without a full-history counting
gap. With `K=134*factorFourthBudget`, `N=twoLayerBudget`, and
`C=meanContactBound(alpha,j)`, the remaining sufficient condition uses
`eps=currentRate/(4*(K+currentRate))` and
`E residual^2 <= eps*beta*currentRate*mass(A)`.
Above the pinned-source threshold, `beta>=1`, and
`beta>=8*(2+K*N)*C/currentRate`, this gives curvature at least
`beta*currentRate*mass(A)/4`. The hypotheses fix `4<=alpha<=8` and
current selected roots. The residual covariance enters this module as
a hypothesis. The paper below treats it analytically at fixed depth.

[WilsonCurrentMarginalResponse.lean](WilsonCurrentMarginalResponse.lean)
identifies the exact active marginal of the pinned Wilson law. Each older
coordinate has zero mean Haar correction at every fixed active field.
The retained correction differentiates the generated active cost.
`active_score_residual_pair` preserves the full signed pairing. Above the
same fixed-depth thresholds, the bound `E f_K R_K <= beta*currentRate*mass(A)/2`
implies curvature at least `(3*beta*currentRate/8+2/3)*mass(A)+(4/3)*mass(m)`.

The normalized stationary forcing from one selected spike has range
four. `stationary_shift_coordinate_decay` proves exponential decay of
its actual finite-coupling shift. `mean_stationary_mixed_contact_exp` and
`mean_stationary_mixed_contact_tail` control the signed Ward contact
between spikes, including the average cost of bad factors. Their
constants precede volume at each fixed depth. The exact finite
change of one pin has range four, with cost bounded by
`(6+18*alpha)*beta` times the pin chord. `regionLaw_pin_response`
uses the normalized likelihood covariance. The conditioning
error from a common nonnull event is at most `10*exp(4)` times
the mark bound, cost modulus and sum of the two bad probabilities.

[WilsonHistoryLocalConfinement.lean](WilsonHistoryLocalConfinement.lean)
controls the rooted history by finest plaquettes that are flat at
the repeated reference lift and the full history kernel penalties.
For changed root set \(D\), the exact cost increment lies between
\(\beta M/L_j-\beta B_D\) and \(\beta(48+5\alpha/2)M+\beta B_D\).
Here \(M\) is the rooted potential, \(B_D\) charges only incident
reference plaquettes, and \(L_j\) is the explicit confinement factor.
At fixed depth, the curved regular log-Hamiltonian Hessian is at
least \(\beta\gamma_j/2\) times coordinate mass, with
\(\gamma_j=4/(\pi^2 L_j)\) and the stated curvature, radius and
inverse-coupling thresholds.

[WilsonHistoryRegionalAllocation.lean](WilsonHistoryRegionalAllocation.lean)
splits the full fixed-root cost at kernel width \(\alpha\beta=4\beta\)
into an on-site term, nonnegative box and residual terms, and the
exact inherited Wilson plaquettes. Each normalized kernel remains in
the split. The on-site coefficient is at least \(\beta/(2L_j)\) at
fixed depth, before volume and retained field. Any selected subset of
box and residual Hessians can be removed at alignment. For a selected
sum of inherited plaquettes, the remaining Hessian is bounded below
by \((\lambda-216\beta\theta)\) times coordinate mass, where \(\lambda\)
is the on-site coefficient and \(\theta\) bounds chords only on the
inherited faces read by the direction. The box side is
\(\lceil248704L_j\rceil+8\).
The integrated signed reserve still requires the source-weighted
regional partition bounds and posterior variance.

[WilsonCurrentCostAllocation.lean](WilsonCurrentCostAllocation.lean)
charges the coarsest eliminated roots to exact history factors within
80 projected lattice units. The allocation counts at most
\(D=49\cdot161^4\) current stencils per factor and leaves on-site
coefficient \(\beta/(DC)\), with
\(C=1+1664\cdot264\cdot8\cdot2^{200}\max(1,\texttt{localHistorySoft}/4)\).
The constants precede volume, depth and retained data. At flat
retention the current mass survives arbitrary removal of its local
and residual Hessians. Combining the two allocations keeps positive
all-root mass and the depth-independent current coefficient.
The manuscript separately integrates one finer root with the other
roots pinned at alignment and bounds the sourced signed Hessian.

[WilsonIncomingScoreSupport.lean](WilsonIncomingScoreSupport.lean)
counts 24 distinct link reads and exactly eight free middle links in
the last direction. The squared row weight is \(3/16\) and the total
squared derivative has coefficient \(1/4\). The manuscript uses
these bounds for a normalized nonlinear variance estimate on all
finer roots of one score row and a \(5/6\) gain in its earlier-field
derivative bound under local mean alignment. An analytic pinned
example has unit incoming lengths and strictly negative signed
curvature, so the exterior comparison must retain orientation.
The exact leaf gauge trial has outgoing contact \(11/512\) and
total aligned contact \(267/512\). At identity retention, no source
and each fixed depth of at least three, the analytic full-Haar
outer variance of the raw score is asymptotically at least
\(439/1536\) times \(s\|A\|^2\), uniformly in volume. This exceeds
the previous separated allowance \(s\|A\|^2/6\). The exact
compensated comparison retains the source and exterior variance
under the same normalized law. Rotating the eight odd roots of each
active row together cancels its score at aligned older means and
preserves every normalizer. The block identity applies to simultaneous
leaf turns.
The analytic sourced estimate has good coefficient \(17s/40\)
before explicit exterior debits, and the source contact has a
pointwise volume- and depth-uniform bound. An exact rational staggered
trial defeats the smaller \(3s/8\) allowance under the actual sourced
law at depth three. The full-Haar comparison in the paper uses the
minimizing translation of all free roots. At any flat retention and
zero selected logs, for histories of up to 19 kernels, it proves
exponential covariance decay and an additive Schur comparison for the
actual sourced selected Hessian. The resulting signed lower coefficient
is \(\beta\,\texttt{currentRate}/2+2/3\) on selected current mass.
The rate, error constant and sufficient coupling floor are fixed before
volume and pins at each depth. General retained backgrounds and
normalized connected regional activities for iteration remain open.

[WilsonWeightedHistoryHessian.lean](WilsonWeightedHistoryHessian.lean)
majorizes the mixed log-history Hessian entries divided by \(\beta\)
with a range-four matrix in the projected root metric. Its row sum is
at most \(K=2\cdot67\cdot33F_4+64e^2\), including the diagonal Haar
term. For \(0<\alpha\leq8\) the curved regular gap localizes with
\(\eta=\min(1/16,\gamma_j/(32K))\). The centered source retains weighted
curvature \(\kappa=\beta\gamma_j/8\) for
\(0\leq t\leq\gamma_j/(8e^{r_*})\) at chart radius \(r_*\).
[WilsonWeightedHistoryCavity.lean](WilsonWeightedHistoryCavity.lean)
uses this bound for the exact tilted regional Haar law, with only its
interacting exterior collar required to be regular. The centered
one-root potential has mean at most \(3m_jV_4(2\eta)/\kappa\) plus
\(\sum_iw_i^2f_i^2/(2\kappa^2)\), where \(f_i\) bounds the force at the
comparison center.
[WilsonWeightedHistoryCenter.lean](WilsonWeightedHistoryCenter.lean)
constructs a pinned stationary center for the full log history.
Its distance from the aligned roots is bounded using only the
retained plaquette chords, pinned logs and fixed-depth constants.
The mixed Hessian majorant controls changes in the force from a
regular exterior collar. At radius \(4+\eta^{-1}\log\beta\) the
cavity moment about this common center is at most
\((C_{\rm th}+C_{\rm ext})/\beta\).

[WilsonHistoryCollarConcentration.lean](WilsonHistoryCollarConcentration.lean)
pays chart exits in the actual normalized integrals.
If \(\beta\phi(V_p)\leq u_V\) and \(\beta\phi(b_i)\leq u_P\) on the
retained plaquettes and pins, its full-Haar exponential moment
and tail have entropy per marked root \(2B+1\), with
\(B=\texttt{curvedShellBudget}(\alpha,j,u_V,u_P)\) and tilt
rate \(1/(4L_j)\). Constants precede volume, fields and pins.
The paper derives analytic full-law spatial covariance and a
positive signed selected curvature at those curved backgrounds
for sufficiently large \(\beta\), using paired sectors and the
color-coupled stationary correction. The depth dependence in
\(L_j\) remains an obligation for the running step.

[WilsonCenteredHistoryMoment.lean](WilsonCenteredHistoryMoment.lean)
combines the cavity estimate and the chart exit bound in the full
pinned first-generated law. It integrates the older roots over
all of Haar and uses one center for every allowed tilt and free
current root. The mean is bounded by
\((C_{\rm th}+C_{\rm ext})/\beta+2\beta V_*q_t\), where \(q_t\)
is the one-root exit bound under the actual normalized tilt.
When \(2\beta^2 V_*q_\tau\leq1\), the exponential moment of
\(\tau\beta\) times the centered potential summed over any free
root set \(T\) is at most
\(\exp(\tau(C_{\rm th}+C_{\rm ext}+1)|T|)\).
The constants precede volume at the first generated scale.
The signed response reserve in the frozen iteration remains open.

[WilsonCollarSpatial.lean](WilsonCollarSpatial.lean) keeps the Hessian
coefficients for the exact flat or curved log-history cost. At curved
retention they are \(\gamma_j/2\) and \(K\) after division by \(\beta\),
with the stated positive radius, chord bound and thermal threshold.
[WilsonReplicaChart.lean](WilsonReplicaChart.lean) gives the normalized
boundary response and shell bounds with the retained plaquette budget
\(u_V\) included. The flag bound uses a coefficient fixed before
volume once the cap and plaquette costs have fixed upper slopes in
\(\beta\).
[WilsonReplicaDisintegration.lean](WilsonReplicaDisintegration.lean)
retains the exterior law of each realized mask and proves their
total mass is one. Under the full pinned law the covariance minus
one half of the weighted exterior mean product is bounded by the
regular exponential estimate. The exterior product remains in the
exact sector law.

[WilsonReplicaExterior.lean](WilsonReplicaExterior.lean) bounds this
product by switching the actual shell weights under the exterior Haar
and Dirac reference. The flags are sampled conditionally on the original
pair. A single path event pays the sum over the realized sectors.
`abs_covariance_curved_pinnedLaw_le` gives exponential covariance decay
under the full pinned Haar law, for bounded continuous marks supported
within radius four. The condition on the retained plaquette chord, the
pin budget and the explicit coupling threshold precede spatial volume.
The constants depend on history depth.
`abs_covariance_curved_pinnedLaw_of_fourthMoment` clips marks under
that same law to obtain exponential decay with a coupling-independent
amplitude from local fourth moments.
`variance_weighted_sum_le_of_covariance_rows` combines a summable bulk
covariance row and exterior contributions given by products of boundary
weights. The manuscript applies it to the actual local Haar translation
with arbitrary data outside the guarded region. It keeps the square of
the sum of the boundary weights.
`variance_weighted_sum_le_of_coupled_covariance_rows` permits a
row- and column-bounded matrix between the exterior regions.
`sum_matrix_geom_row_le` controls the row of its finite path series.
The analytic Wilson application computes the step matrix from joint
witness bounds on the actual exterior ports.

[WilsonSelectedHistoryResponse.lean](WilsonSelectedHistoryResponse.lean)
uses two-sided Haar translations of the free roots to compute the
signed Hessian at arbitrary retained fields and selected logs of norm
less than \(\pi\). The full translated score variance and the selected
Haar contact both appear. At aligned free fields the raw contact
coefficient is at least \(\beta\gamma_j/2-64e^2\) in the curved chart.
`translatedScore_free_first` matches the mixed free derivative of the
actual translated score to the raw chart Hessian, for selected log
norms below \(\pi/2\) and free centers at the identity.
`exists_cancelled_aligned_score` solves for one complementary shift
with zero linear free score derivative and a volume-independent mass
bound at the certified depth. It retains the pointwise aligned contact.
`iteratedFDeriv_rayCost` decomposes every translated derivative into
the actual plaquette and normalized-kernel derivatives.
`WilsonCollarNormalization.pinnedLaw_chordMass_moment` bounds any
moment of the summed squared free chords under the full pinned law.
`WilsonReplicaExterior.variance_pinnedLaw_factor_sum_le` gives a
volume-uniform bound proportional to `√β` for weighted local marks
with bounded variances and suprema proportional to `β` at fixed depth.
`pinnedLaw_chordMass_scaled_moment` rescales the exponential source
to obtain polynomial dependence on the thermal budgets.

[WilsonSelectedFactorResponse.lean](WilsonSelectedFactorResponse.lean)
bounds the true translated Wilson score remainder quadratically in the
free chords and proves a second-contact estimate covering zero path
means. All ordered path products and kernel normalizers are retained.
[WilsonSelectedHistoryReserve.lean](WilsonSelectedHistoryReserve.lean)
combines the factor bounds under the actual pinned Haar law.
`selectedLogCost_second_ge` bounds the selected log density's cost
Hessian below by `β γ_j ‖A‖₂²/4` for thermally curved retained fields
and thermal selected logs. Its threshold precedes volume, selected
supports and frames at fixed `j`.
`selectedLogCost_second_additive_error` bounds the signed loss
independently of inverse coupling after retaining the mean affine
contact. At identity retention and identity pins this mean vanishes.
`selectedLogCost_identity_current_second_ge` then has leading
coefficient `β currentRate` for selected roots in the coarsest noise
layer. Its additive loss and both sufficient coupling thresholds
still depend on depth. [WilsonSelectedHistoryResponse.lean](WilsonSelectedHistoryResponse.lean)
checks the signed response with a complete smooth group cost, the
sourced Haar partition, and the stationary shift that cancels the
linear free score. The paper uses these for the first-generated
sourced law at thermally curved retention and thermal pins. It
compares the full selected Hessian to the actual Schur form in an
exponentially weighted row and keeps the leading `2 β uniformConditionalRate(4)` reserve for
arbitrary support size. The charged rough-retained interfaces and
the depth-uniform sourced reserve remain open.

[WilsonFlatPriorResponse.lean](WilsonFlatPriorResponse.lean)
computes the full-Haar retained score variance and signed curvature
asymptotics for the actual generated Wilson prior at any flat
retention, including nontrivial holonomy. Fix volume and depth and
write `Q` for the complete Gaussian Schur cost. The variance divided by
`β` tends to `α‖A‖₂² - 2Q(A)`, and the generated curvature divided
by `β` tends to `2Q(A)`. A constant non-gauge direction at the
identity saturates the leading contact at `α = 4`, so the raw score
variance can be of order `β`. The running sourced comparison requires
a separate volume- and depth-uniform error bound.

[WilsonCanonicalHistoryInstability.lean](WilsonCanonicalHistoryInstability.lean)
gives a thermal curved background in every coarsest volume at each
depth \(J\geq3\), with \(\beta=16^J\) and \(s=4\beta\). All its
reference lifts have plaquette cost at most \(512/\beta\).
The canonical rooted log Hamiltonian has a directional second
derivative at most \(-24\beta\) times the number of coarsest sites
along a direction fixing all current roots. The calculation includes
every normalized kernel and the Haar Jacobian. The depth-uniform
signed Hessian of the current marginal remains open.

[WilsonIncomingGaugeResponse.lean](WilsonIncomingGaugeResponse.lean)
integrates one older site gauge exactly for an arbitrary current field.
The eight oriented incoming means give one quaternion center; the
actual prior and every radial normalizer stay in the older integral.
The checked one-root turn keeps the full current complement, outgoing
kernel and mark. Its incoming curvature formula subtracts the angular
variance first and then the covariance of the relative score under the
same normalized older posterior. Near alignment the orbit has contact
at least \(s(7/8-2\epsilon)-4\), with the global exceptional debit
bounded by \(2s+s^2\). The flat Gaussian calibration shows that a
three-colour dispersion trace costs 24 times the directional variance.
Conditioning on the current field first separates this directional
variance from the covariance of the transported incoming score and
the outgoing score. The paper records the exact Gaussian Schur
calibration, finite numerical checks and the remaining nonlinear estimate.

[WilsonPinnedGaugeResponse.lean](WilsonPinnedGaugeResponse.lean)
transfers an arbitrary current cell gauge to the inverse gauge of
the retained field in the outgoing kernel. The relative chart stays
fixed and the current complement and older Wilson prefix retain
their Haar integrals. If the affected mean supports are among the
pins, the compensated older negative-log score is deterministic
and its covariance under the actual pinned posterior is zero.
At aligned pins the group-gauge Hessian is \(\beta/2\) times the
whole induced squared link velocity at width \(4\beta\).
For a common axis commuting with the retained links, the exact
selected logarithmic ray has reserve \(\beta/2+2/3\) per unit of
selected squared mass, including the Haar contact. The constants
precede volume and prefix depth. The incoming score has a nonzero
pure-gauge derivative even with every older plaquette and closed
winding holonomy equal to one. This identifies a necessary
boundary term in estimates of the unadjusted derivative.

[WilsonRelativeMeanResponse.lean](WilsonRelativeMeanResponse.lean)
uses the ordered base pair as a moving frame for each actual sixteen-path
mean, with the full Haar-normalized density unchanged. The relative paths
factor into ordered transported plaquettes. The local derivative bound
keeps the individual chords that multiply the transport velocities.
With a plaquette chord cap \(\theta\geq0\), the relative mean velocity has
counting \(L^2\) norm at most \(16K+64\theta M\), where \(K\) and \(M\) are
the plaquette and link speeds. The constants precede the torus,
background and tangent field. The mixed negative-log derivative for
fixed physical pins contains the additional base-pair contact.
Injectivity of the base pairs bounds its absolute contribution by
\(s\|\dot V\|_2\sqrt2 M\) at width \(s\geq0\). Paying the resulting
curvature and pin terms in the actual pinned covariance remains required.

[WilsonCrossingRotation.lean](WilsonCrossingRotation.lean)
absorbs the two half rotations of the within-cell links into each
crossing variable. Rotating the output and the eight fine crossings
then changes the incoming normalized log row by at most
\(8s\|g_\ell-1\|D_\ell\), with \(D_\ell\) the actual averaged
within-cell potential bounded by local plaquette actions. The same
bound for the directional score uses the rotation speed. Coefficients
depend only on the unchanged within-cell variables, so this is an
exact change of variables of full product Haar. The selected weight
formula keeps the full current complement, older Wilson prefix ratio
and outgoing likelihood. At unit input the incoming ratio is one and
a single row rotation can still create positive bare Wilson action.
The lift has squared chord cost eight times the coarse cost. The
remaining signed comparison must pay the older and outgoing responses.

[WilsonIncomingRelativeScore.lean](WilsonIncomingRelativeScore.lean)
replaces the incoming score by the directional polynomial of the actual
oriented path products. The first and third moments of the local
alignment deficit pay the score replacement and the exceptional contact
under the same normalized law, keeping the outgoing cross covariance.
The exact forward law pays the angular deficit for any positive prior.
At the original Wilson step the physical mean-defect source pays the
remaining length deficit and gives every local thermal moment. The
fixed-retained moments and the leading directional variance remain
obligations of the signed reserve.

[WilsonIncomingGaugeMoments.lean](WilsonIncomingGaugeMoments.lean)
integrates the eight older neighbor gauges while keeping the next retained
field and selected roots fixed. For \(s\geq0\) and \(0\leq t\leq2\), the
actual selected Laplace moment of the incoming star deficit is bounded
by \(e^{32t}\) times the \(2ts\)-exponential moment of a continuous
two-step alignment deficit. Both expectations use the exact selected
partition, and the Wilson wrapper allows any older history depth at
\(s=4\beta\). A pure gauge with unit path means gives zero excess at
all eight neighboring optima and central deficit two.
The paper proves analytically that a fixed nonzero cotree pin in the
actual full posterior can force a positive limiting alignment deficit.
The argument uses one pin at current side six with retained identity.
A thermal estimate throughout the fixed chart must account for the
pin-dependent minimum shift.

[WilsonIncomingSourceMinimum.lean](WilsonIncomingSourceMinimum.lean)
bounds the two-step deficit by incoming soft gaps and physical plaquettes
on the supports of at most 64 incoming links. At flat retention with
arbitrary selected roots, the exact source lowers the pinned minimum by
at most \(40tD\beta\sum_{i\in S}\psi(u_i)\), for \(0\leq8tD\leq1/2\).
The coefficient \(D=2304/\min(1,\texttt{localHistoryCoercivity}(4))\)
precedes volume and history depth. The logarithmic cost includes the
Wilson prior and every normalized kernel. The paper proves analytically
that subtracting this exact minimum shift bounds the remaining full-Haar
log ratio uniformly in volume and coupling at each fixed depth, with a
small bound on each pin and any number of pins. Depth-uniform entropy,
curved retention and the signed directional variance remain open for
the running step.

[WilsonIncomingAlignmentTangent.lean](WilsonIncomingAlignmentTangent.lean)
expands the two-step center as a weighted sum of 16,384 ordered unit
quaternion words. At aligned paths its deficit Hessian is the variance
of their first derivatives. For arbitrary fields the squared source
slope is at most twice the deficit times the weighted squared word
speed, with total word weight eight. Link jets bounded by \(b,b^2\) in
speed and acceleration give the estimate \(7744\Delta_x b^2\).
The paper uses the first two layers' kinetic bound to price this
source gradient against the complete flat reference uniformly in
depth. Its analytic low-temperature formula identifies the contribution
of the older determinant to full-history centering. A separate compact
normalized-kernel example shows why the local rank alone cannot pay
that term when the minimizing background moves.

[MatrixLogDetJets.lean](../../Analysis/MatrixLogDetJets.lean) proves
that a moving similarity leaves the signed second log-determinant
variation invariant. The separate contact and square traces coincide
for a pure gauge change. The paper exhibits a one-step Wilson link
pair making both traces strictly positive at zero retained curvature.
The curvature calculation on the actual moving classical minimum
certifies the sign of the side-three one-step value and computes the
two-step finer determinant and Schur contributions on sides three and
four. Control through a growing older history and its finite-temperature
errors remains open.
[Reproduction code](../../../../../tools/yang-mills/averaged_wilson_logdet_response.py)

The same module verifies the signed inverse variation with a trace
mark commuting with both frame generators. In the Wilson history
this gives the gauge cancellation at each root's color block.
The paper proves volume- and depth-uniform spatial localization of
the first classical two-layer pin jets at identity retention, then
bounds the primitive older determinant by local curvature and
explicit winding. The centered quadratic pin coefficient for one
older layer is bounded independently of volume and the number of
pins. The actual one-pin response to the two-star source is measured
separately with Rademacher probes.
[Pin diagnostic](../../../../../tools/yang-mills/averaged_wilson_pin_response.py)

[StationaryEliminationJets.lean](../../Analysis/StationaryEliminationJets.lean)
proves that the second and third derivatives of a stationary value are
the original derivatives on the first lifts. The fourth derivative of
an analytic cost on a \(C^4\) stationary branch subtracts all three
pairings of cubic forces by the inverse vertical Hessian. The paper
uses this formula to prove volume-uniform tree-weighted bounds at
identity for the first generated classical action and a signed
curvature and winding bound for its marked conditional determinant.
For two older layers this gives a volume-uniform bound on the
centered classical quadratic pin coefficient. An independent
analytic calculation identifies the all-depth leading homogeneous
commutator energy as the Wilson quartic. It keeps the commutator
term in the kinetic completion and accounts for the second-order
lift of the sixteen-path mean. The finite-temperature signed
comparison over a growing depth range remains open.

[WickMomentComparison.lean](../../ProbabilityTheory/WickMomentComparison.lean)
proves the moment error recursion with an order-dependent defect
and keeps even and odd error scales separate. The paper applies it
analytically to the complete pinned Haar measure at identity
retention and aligned pins, using local tails at fixed history
depth. The first, third and fifth scaled moments are
\(O_J(\beta^{-1/2})\), and the second and fourth agree with the
classical Gaussian moments up to \(O_J(\beta^{-1})\), before
volume and the selected set. The aligned source partition ratio
agrees with its active Schur determinant expression up to
\(O_J(t/\beta)\). The analytic signed marginal Hessian expansion
includes the stationary determinant, radial kernel normalizers
and the selected Haar contact, with a spatial row error tending
to zero. The radial part has an explicit linear bound in depth.
The diagnostic includes the radial correction and ball-encloses
the negative coefficient for one side-three transverse mode.

[MatrixLogWinding.lean](../../ProbabilityTheory/MatrixLogWinding.lean)
proves the marked logarithm bound from a winding estimate on powers
and spectral contraction, and identifies the series with the
positive matrix logarithm. In the paper, the actual charged shell
symbol at flat retention is an exact momentum shift up to a
diagonal phase. Summing over native shell sizes bounds the
classical winding coefficient by \(D e^{-\kappa L/2}\)
uniformly in depth and holonomy, including matching terminal pins.
A derivative of order \(k\) costs \(k!(2/\nu)^k\).
The analytic neutral determinant bound at alignment is linear
in depth relative to the exact stationary energy on Cartan directions.
The charged curvature term, growing-depth thermal errors and the
signed estimate away from matching retention remain open.

[SU2WilsonAveragedStationaryForce.lean](SU2WilsonAveragedStationaryForce.lean)
verifies
the exact connector split at the mean of the sixteen ordered paths,
the quaternion residual comparison on the \(1/128\) path cap, and
the force bounds from the two incidence arrays. In the paper these
give pointwise contraction by \(1/3\) and counting-\(\ell^2\)
contraction by \(5/6\) toward finer scales along a stationary
classical history inside the cap. The original coarse spatial
weight costs at most \(e^{3\eta}\) over the whole history. At flat
alignment the linear factors are \(1/8\) and \(1/2\).
The analytic finite-temperature identity uses the exact normalized
kernel and the full pinned Haar law. Its signed differentiated
version includes the coarse gauge variation of the pin values.
The centered covariance and uniform cap for the nonlinear branch
are still needed for the reserve.

[SU2WilsonAveragedConnectorVariance.lean](SU2WilsonAveragedConnectorVariance.lean)
gives an exact path dispersion \(16(1-\|M\|^2)\) and bounds the
centered connector direction by that dispersion times an incidence
budget. Two local mean-defect moments bound the reverse conditional
variance averaged under the actual generated retained law, with
coefficient \(864A+768B\) before volume and coupling. The original
Wilson and first generated densities both supply these moments.
The paper gives gauge-invariant priors with the same local moment
bounds whose ambient centered connector variance at identity retention is
at least \(L^8/2\) for a test of squared link mass \(L^4\).
A fixed-retained estimate for the actual Wilson prior must use its
spatial structure.

[SU2WilsonAveragedOddRows.lean](SU2WilsonAveragedOddRows.lean)
pairs the sixteen rooted paths by their eight crossing links, with
disjoint crossing rows and at most \(1/8\) per affine coefficient.
Under the same incoming and outgoing width, each crossing variable
whose incoming mean radius is at least \(3/4\) has a global inward
slope of at least \(s/2\). The outgoing log-normalizer has the
variance sign also at zero mean. The paper uses these inequalities
to prove a signed Hessian reserve after integrating any collection
of crossing links over full Haar at fixed older field. The
per-row comparison also gives a product probability bound for
departures from the incoming cubes when the incoming radii are
regular. The remaining covariance of the conditional means uses
the exact older and within-cell law.

[SU2WilsonAveragedLines.lean](SU2WilsonAveragedLines.lean)
identifies the actual normalized conditional factors on axial
nearest-neighbor cycles at fixed older and retained fields. It
checks the rank-one Gaussian crossing square and the rooted
crossing-link right inverse with squared mass factor eight.
The paper uses finite windows on the cycles to prove a signed
Hessian lower bound after full Haar integration of the entire
current complement, at fixed older field with regular incoming
radii. The same module bounds the sum of selected incoming
alignment defects by one quarter of the relative Wilson potential
on at most 32 older roots per selected link. The alignment,
radius and chord pattern bounds use the exact pinned Wilson
posterior at thermal retained curvature and thermal pins.
The analytic window comparison averages these joint defect
probabilities under the older marginal and controls the mixed
current and older response. It leaves a mean current curvature
of at least \(s/32\) relative to Haar once the specified
defect threshold holds. The verified source constants retain
their history-depth dependence. The stationary current extension
cancels the free-current linear score. The paper uses the
actual full-Haar current law to compare its pin and older
Hessian to the stationary quadratic, with explicit source and
contact costs. The comparison is averaged over the original
older posterior and covers arbitrary pinned sets at thermal
retention. It also gives a local \(L^2\) linearization of the
current likelihood score entering the older Haar translation.
The generated older action derivative and the spatial
covariance of the nonlinear older score remain to be estimated.

[SU2WilsonAveragedKernelStack.lean](SU2WilsonAveragedKernelStack.lean)
bounds the selected exact relative log kernels between
\((s/2)P-(s/4)Q\) and \(2sP+(s/2)Q\), where \(P\) and \(Q\)
are the relative potentials of the output rows and the union
of their rooted input supports. The bound covers zero path
means. Summing over the actual stack gives the intermediate
coefficients \(s/4\) and \(5s/2\), with separate top and
finest terms and the exact field-dependent normalizers.

`regional_conditional_source_le` gives
\(\mathbb E_D^\xi e^{(s/8)\Psi_D}
\le \exp(8\log(20)|D|+(11s/4)z)\) for \(s=\alpha\beta>0\)
on the actual full-Haar regional law. \(D\) is any set of
intermediate roots with the finest roots outside \(D\).
The relative potential \(z\) is on the exterior collar and
includes prescribed values incident to \(D\). All coefficients
precede volume and depth. The source is conditional on the
exterior. The paper identifies the remaining collar average
and covariance of conditional means under the finest-field
posterior.

[SU2WilsonAveragedKernelHessian.lean](SU2WilsonAveragedKernelHessian.lean)
retains the squared difference of output and path-mean velocities
in the exact normalized row Hessian. Its error is controlled by
the local alignment defect and the squared speeds, including at
zero path means. The sum of the path-speed budgets is at most a
quarter of the input squared speed mass. Across an arbitrary
finite history, `kernel_stack_second_lower` charges the errors
row by row with separate finest and top motions. With these
endpoint motions zero, `kernel_stack_mean_reserve` gives an
expected contact of at least \(s/8\) times intermediate squared
speed mass for \(s\ge128\), assuming integrability and mean
alignment defect at most \(1/4096\) on the touched rows of
the chosen law. The constants precede volume and depth.
The paper applies this comparison with an explicit regional
collar budget and derives the corresponding Haar score projection.
The covariance of the projected residual and the covariance
carried by the finest field remain open.

[WilsonHaarTraceMoments.lean](WilsonHaarTraceMoments.lean) removes colour
independence from the full-Haar correction-moment identity. With
`c_i=(C_k B)_i` and `m_ij=partial_(j,k)c_i`, it retains both
`2*sum_i a_i*(partial_i a_i)*c_i*m_ii` and the signed trace
`sum_ij a_i*a_j*m_ij*m_ji`. The latter has absolute bound
`sum_ij m_ij^2`. The full principal-domain moment is at most its signed
Hessian energy plus `208*exp(4*pi)*E sum_i c_i^2+2*sum_ij m_ij^2`.
No integration dimension multiplies these coefficient norms.
The origin value is `-sum_i m_ii`; the existing formula is recovered
when the whole same-colour input block vanishes.

`actual_history_fiber_second_moment` applies to the exact complete Wilson
history cost for arbitrary retained fields and selected coordinate values,
all real `beta,alpha`, and every finite volume and depth. Coefficients are
supplied, rather than solved for in that theorem. Curved/winding coefficient
estimates, their Hilbert--Schmidt budgets, rare output payments and the
signed reserve remain open.

Its `ColourProjection` section also proves an exact cancellation for the
quadratic score germ at the identity. If `q(B)=H(B,B)` and every
same-colour block of `H` vanishes, the identity rotation and three colour
half-turns satisfy `sum_g q(M+g Z)=4*q(M)`. The square decomposition retains
`sum_g (q(M+g Z)-q(M))^2` as the removed fluctuation. For a continuous,
colour-invariant full-Haar reference, `integral_bilinear_translate` gives
`E q(M+B)=q(M)`. `current_score_quadratic_mean` instantiates this with the
actual compensated score Hessian quadratic form; dividing it by two gives
the Taylor quadratic germ. It holds for every real `beta,alpha`, finite volume
and depth, arbitrary selected set and source/shift frames, identity
retained field and zero selected value. It does not identify the nonlinear
older conditional law at nonzero current fields, bound higher Taylor
remainders or establish a strict RG contraction.

[WilsonCurvedCorrectionMoments.lean](WilsonCurvedCorrectionMoments.lean)
pays the regular local Hessian error at arbitrary retained fields and
selected coordinate values. For `0<=alpha<=8`, `beta>=1`, `0<=r<=1/66`,
and arbitrary linear correction coefficients, the actual full
complementary Haar law satisfies

    E U_C^2 <= 3 sum_c [E Q_V(Y_c,Y_c)
      + (268*beta*F4*r + 208*exp(4*pi))*E mass(Y_c)
      + E Bad_c + 2*HS_c^2].

`Q_V` is the actual complete joint Hessian at zero noise and retained `V`;
no reference-form positivity is assumed. `Bad_c` is the signed sum of
the same errors over factors whose own support exceeds `r`. Integrability
is proved, all finer histories and normalizers remain, and no global
regular-field conditioning is imposed. The cubic contact is retained.
At `r=p/sqrt(b)`, `b>0`, `p>=0`, `b>=(66*p)^2`, `beta<=2*b`, its
regular coefficient is at most `536*F4*p*sqrt(beta)`.
`correction_second_moment` and `correction_thermal_moment` include the
coefficient derivative and trace contacts. `correction_mean_zero`
preserves the actual mean without asserting that the original score has
zero mean. These constants precede volume, finite depth and all data;
the coefficient norms themselves still require estimates.

Curved coefficient construction, spatial and trace norms, comparison of
the zero-noise form to the complete kinetic/winding reference, actual
coefficient and bad-factor expectations, fresh source ratios and connected
interfaces remain open. Root-coordinate bad factors are not identified
with physical bad plaquettes. The full signed reserve is still unproved.

[WilsonCurvedHistoryHessian.lean](WilsonCurvedHistoryHessian.lean)
identifies the complete zero-noise form at arbitrary retained `V`:

    Q_V(A,A) = beta*gram(A) + beta*contact(A) + normalizerContact(A).

The cost is relative to product Haar. The positive Gram term retains the
finest holonomy derivative and every parent-child mismatch. For
`alpha,beta>=0`, the actual normalizer response is nonnegative and at most
`2^22*mass(A)`. Retained plaquette chords bounded by `theta>=0` give
`abs(contact(A))<=216*theta*mass(top A)`, charging only the finest root
layer. `curvatureContact_local` keeps each individual chord;
`hessian_lower` and `hessian_upper` give both resulting comparisons.
At flat backgrounds, `gram_eq_rows` identifies the existing complete
kinetic form, including nontrivial holonomies. For `beta>0`, `p>=0` and
`theta=p/sqrt(beta)`,
`abs(beta*contact(A))<=216*p*sqrt(beta)*mass(top A)`.

These constants precede volume and depth. The full-history and finest-layer
mass terms are not proved uniformly small relative to the Gram form.
Actual curved coefficient moments, the generated kinetic/winding comparison
and the signed current-marginal reserve remain open.

[WilsonCoherentHistory.lean](WilsonCoherentHistory.lean) rules out
absorbing that signed contact into the full-history Gram form at the
canonical lift. With the entire current field fixed, an explicit coherent
finer history has exact straight-root-ray Hessian

    beta * L^4 * (16*alpha - 8*4^J*sin(a)^2),  J >= 2.

Every kernel normalization is retained and cancels exactly on this family.
`exists_quiet_negative_joint_hessian` works for every volume, `beta>0`,
retained chord threshold `theta>0` and real `alpha`, choosing a background
and finite depth. `exists_contact_exceeds_gram` gives `abs(contact)>gram`
for `alpha>=0`. These are Haar-relative joint-cost statements, with all
current roots fixed; the coordinate Jacobian is separate. They do not
refute the integrated current reserve or a centered adjacent-step estimate.

The [conditional-collar diagnostic](../../../../../tools/yang-mills/conditional_collar_diagnostic.py)
and [recorded results](../../../../../tools/yang-mills/conditional_collar_diagnostic_results.json)
condition the complete Gaussian tangent on the structural input collar.
For the checked side/depth pairs `(3,1)`, `(4,1)`, `(3,2)`, `(3,3)`,
the maximum scalar conditional-mean gain ranges from about 2.26 to 2.38.
A distinct periodic zero-mode cell calculation gives the exact rational
gain `6117/3116>1`. Thus an input/output argument must account for mean
amplification rather than use an unproved maximum principle. The finite
floating solves and exact rational computation supply neither a uniform
gain bound nor a nonlinear tail theorem; they are separate from the Lean
correction-moment identities.

The reproducible [Haar response diagnostic](../../../../../tools/yang-mills/averaged_haar_reserve.py)
and its [raw samples and estimates](../../../../../tools/yang-mills/averaged_haar_reserve_results.json)
keep three SU(2) colours, analytic ordered two-jets, field-dependent kernel
normalizers and full-chart Haar weights. Independent seeds, two depths,
a volume check and a U(1) control with its own Haar measure and normalizer
are recorded. The flat Cartan extension fixes every retained link to the
quaternion `-I` (not the central element `-1`), keeps separate neutral and
charged covariances, and tests one charged current root or a pair with
noncommuting color directions. Odd retained sides three and five have
noncentral holonomy. The finite data do not establish a uniform sign or
bound for the subleading correction. Finite sampling and observed importance-weight
ESS supply no uniform reserve, rare-field bound or physical mass gap.

The [coupled Haar source-flow diagnostic](../../../../../tools/yang-mills/averaged_haar_source_flow.py)
and [recorded cases](../../../../../tools/yang-mills/averaged_haar_source_flow_results.json)
move a physical current source together with its older Gaussian responses.
A smooth quaternion source map has analytic Haar Jacobian at most `125/64`;
all other changes are conditional Haar translations. Two volumes and two
seeds test the literal nonlinear cost residual, including every normalizer.
The tested source rate varies with the reference covariance.
[WilsonHaarSourceFlow.lean](WilsonHaarSourceFlow.lean) proves the weaker
Haar distortion factor `625/256`, independent of the number of complementary
groups, and applies it to the complete generated Wilson history cost.
The actual unsourced partition is `relativeDensity`; a regular defect
hypothesis and the transformed exceptional integral remain explicit. The
native antipode calculation fixes the source at `-1` and gives defect
`-2*t*beta`, so a global small-defect shortcut fails. The sharp analytic
Jacobian identity, common-rate nonlinear error and bad-field/reference
payment do not follow from these finite Gaussian proposals.

[WilsonHaarSourceCost.lean](WilsonHaarSourceCost.lean) bounds the difference
of actual Wilson action remainders by `36*theta^2*sum chord(U,W)`.
Only affected plaquettes need a flat reference and a small chart; untouched
fields are unrestricted. Movement `K*theta` gives the thermal action error
`72*K*p^3/sqrt(beta)`. The complete normalized history cost also has modulus
`78*betaStart` times the explicit free-variable movement sum, so a supplied
tail budget controls source-flow truncation. The distance includes all
history variables and uses the original full history, without identifying
generated priors with bare Wilson laws at a running coupling.

Its `Kernel` namespace retains the exact finite-width path loops and
subtracts the imaginary path-constraint quadratic from the normalized
kernel cost. The residual varies by at most `(3*s+848)*theta^3` times
average path plus retained-link movement. Arbitrary common reference links
are allowed. Charts are needed only at changed kernels; the actual ordered
path incidence gives `65/8` times fine-link movement. Movement `K*theta`
in the stated thermal window gives `872*K*p^4/beta`. The actual normalized
joint-cost theorem combines this with the local action remainder, keeping
all normalizers and retained path loops.

[WilsonHaarSourceQuadratic.lean](WilsonHaarSourceQuadratic.lean) compares the
ordered path remainder at two fields in a common reference. At flat
compatible references it uses the exact covariant curl and the derivative
of the implementing averaged block. For changed kernels the modulus is
`160*s*theta^2 + (3*s+848)*(10*theta)^3` times occurrence and retained-link
movement. The full normalized history comparison counts the original
Wilson action once and retains every finite-width path loop. The kinetic
part in the canonical flat reference family is exactly the native real
row energy in relative imaginary coordinates. In the thermal window a
supplied movement bound `K*p/sqrt(beta)` gives remainder error at most
`11752*K*p^3/sqrt(beta) + 7957000*K*p^4/beta`. The chart premises apply only
at changed plaquettes and kernels. The completed winding reference
comparison and actual exceptional integrals remain open.

[WilsonGaussianHistoryResponse.lean](WilsonGaussianHistoryResponse.lean)
computes the axial response of the actual stationary quadratic history.
On the identity background, with current side six, parent side three
and soft coefficient four at every step, some elementary Wilson reserve
curvature column at each depth `J` has oldest-layer absolute curvature
at least `c * 4^J` with fixed `c > 0`. The column and its full response
lie in the real neutral color. The matched inverse cost and the full
oldest Maxwell energy of each such shift are at most one.
`no_uniform_elementary_response_linkMass` rules out a depth-uniform
absolute link-motion budget for this Gaussian transport. The nonlinear
source comparison still needs a kinetic-relative estimate on the actual
generated measure and the exceptional integrals with their matched
denominator.

The [curved-background diagnostic](../../../../../tools/yang-mills/curved_current_reserve.py)
retains noncommuting thermal profiles, selected rooted-coordinate contacts,
all finer Haar variables and the full centered score variance. Its
[checks and samples](../../../../../tools/yang-mills/curved_current_reserve_results.json)
include independent seeds and a direct partition finite-difference check.
The sampled large-beta Hessians are positive; a zero-mean shortcut would
produce a false negative. The depth-two smaller-beta sample has ESS near
one and is inconclusive. Curvature-linear contacts, unsampled tails and the
uniform actual generated-law comparison remain explicit obligations.

[WilsonCurrentKernelResponse.lean](WilsonCurrentKernelResponse.lean)
pays the flat current normalizer contact by physical curvature:
`0 <= N_s'' <= 16384*curvatureJet` for every `s >= 0`. For
`alpha >= 4`, `delta >= 0` and a minimizing current lift of
the complete finer Gaussian prior and next soft mismatch,
`N_s'' <= 294912*currentGeneratedQuadratic(A)`, before volume,
finer depth and nonnegative kernel width. Thus `N_s''/beta` is at most
`epsilon*currentGeneratedQuadratic(A)` once `beta >= 294912/epsilon`.
The existing current Gaussian module provides the exact attained cost
and curvature comparison; no inverse counting-gap price is used here.

The actual extracted nonlinear kernel contact is split separately at each
coarse link. For `s >= 0` and `0 <= epsilon <= 1/4096`, a path-mean
defect at most `2048*epsilon` contributes at most
`4210688*(s+424)*epsilon` times fine tangent mass after summing all links.
A larger defect has a curvature witness among at most 256 nearby fine
plaquettes. The good and bad pieces are integrable under the full current
conditional law. In the frozen-width window, for `alpha >= 4`,
`4 <= delta <= 8`, flat retained background and a current minimizing shift,
the beta-normalized good expectation is at most
`(3638034432/gamma)*(p^2/beta)*mass(A)`. The same bound, plus the explicit
bad expectation, controls the full extracted-kernel contact for the actual
Wilson-generated finer prior, with every normalizer unchanged.

The last estimate uses boundary counting mass. It does not turn into a
kinetic-relative nonlinear reserve, control the generated-prior contact or
score variance, pay bad-region probabilities and interfaces, or establish
the fixed spatial norm. The flat normalizer theorem is one kinetic-relative
component; the current-law source and signed-reserve obligations remain.

[SU2WilsonAveragedStiffness.lean](SU2WilsonAveragedStiffness.lean)
constructs stationary histories in the actual free coordinates and applies
that estimate to the exact generated Schur forms. The generated link form
retains the same fraction of the coarse phased Maxwell energy. The next
conditional precision has the explicit rate
`gamma(alpha)=alpha/((alpha+32)*(65536+32/alpha)*pi^2)>0`, before every
volume, number of finer eliminations and compatible Cartan root family.
Its inverse quadratic is at most counting-sum squared mass divided by
`gamma(alpha)`. The reusable algebra is in
`ProbabilityTheory/GaussianQuadraticElimination.lean`. These matrix bounds
do not choose a Gaussian color convention, order background determinants,
or prove nonlinear spatial covariance decay. The complete joint-history
coordinate bound retains its earlier explicit depth dependence.

[SU2WilsonAveragedResolvent.lean](SU2WilsonAveragedResolvent.lean) proves
spatial inverse decay for the full coupled charged tangent. The actual
upper quadratic rate is `C(alpha)=24+5*alpha/2`, independent of volume,
depth and compatible Cartan roots. Every mismatch is retained and paid by
a telescoping mass bound. The lower rate is
`gamma(alpha,j)=4*fixedNoiseRate(alpha,j)/pi^2`, with depth dependence.
Independent coordinates are placed in their ancestor cells using the
existing coarse torus circle sup pseudometric. Actual row supports have
radius two, so the joint Gram matrix has range four. Put
`q=C/(C+gamma)` and `eta=-log(q)/4`. Before every volume and compatible
Cartan family, `gamma>0`, `0<q<1`, and
`norm(M^-1[i,k]) <= exp(-eta*dist(origin(i),origin(k)))/(gamma*q)`.
The bound includes coincident coordinates. It is an inverse-matrix
estimate for the exact joint Haar tangent; its spatial rate depends on
depth. It does not assert nonlinear conditional covariance decay,
determinant ordering or curvature-relative finite-temperature entropy.
The generic argument is `ProbabilityTheory/FiniteRangeResolvent.lean`.

[SU2WilsonAveragedEntropyLocality.lean](SU2WilsonAveragedEntropyLocality.lean)
proves locality of the actual complete charged Gaussian entropy. With the
preceding `U=24+5*alpha/2`, lower rate `gamma`, factor `q` and spatial rate
`eta`, the matrix logarithm has entry prefactor
`L=q^(-1)*(abs(log(U+gamma))+(1-q)^(-1))` and decay `exp(-eta*distance)`.
The degree-`N` log polynomial has operator-norm error
`q^(N+1)/(1-q)` and depends on actual matrix rows only within radius `4N`.
Its trace difference approximates the complete charged Haar entropy
coefficient to error `2*m_j*q^(N+1)/(1-q)` per coarse site. The polynomial
length precedes volume and compatible Cartan roots. The actual Haar limit
still fixes each finite volume before sending beta to infinity.

The exact spatial distribution of all independent coordinates has
multiplicity `m_j=49*(16^(j+1)-1)/15` per coarse site. Weighted inverse and
matrix-logarithm row sums at weight rate `eta/2` are therefore bounded by
`m_j*C*exponentialVolumeBound(4,eta/2)`, with `C=(gamma*q)^(-1)` or `C=L`.
All near and diagonal terms are retained. Constants precede volume and
compatible constant Cartan roots; their depth dependence remains explicit.
The reusable probability module is `FiniteRangeLogDet.lean`. Its generic
local diagonal-gauge trace lemma is instantiated for the actual flat-phase
operators by the seam result below. No determinant sign or nonlinear
finite-temperature error follows from these Gaussian estimates.

[SU2WilsonAveragedSeams.lean](SU2WilsonAveragedSeams.lean) constructs explicit
movable coordinate seams gauge equivalent to constant Cartan fields. The
length-`L` winding Wilson paths retain exactly the original global
holonomies. Compatible frames at every scale preserve the complete
normalized history cost, and the corresponding actual Haar maps preserve
measure. The generated free energy is unchanged by moving the cuts, for
all finite volumes and depths and all real `beta,alpha`. If all global
holonomies are central, the free energy is exactly zero, also on the gauge
orbit; individual links need not be central. This particular seam result does not
classify all flat connections; `SU2FlatGauge` supplies a separate SU(2) classification.

[SU2WilsonAveragedSeamLocality.lean](SU2WilsonAveragedSeamLocality.lean)
proves exact diagonal-unitary equivalence away from the cuts for every
actual curl and intermediate mismatch row. Consequently the traces of
`(I-M/A)^k` agree with the identity background for `k<=N` whenever
`8*N+8<=L`. The cut is chosen separately for each closed-path base point;
no winding holonomy or generated determinant is removed. For fixed
`alpha>0` and depth `j`, the complete flat entropy coefficient satisfies
`abs(D)<=C_j*L^4*exp(-eta_j*L)` for `L>=8`, with
`eta_j=-log(q)/8` and `C_j=2*m_j/(q*(1-q))`, both positive before volume
and compatible roots. Thus `D` tends to zero with volume, even for roots
varying with volume. The exact Haar free-energy limit fixes each finite
volume first. The constants retain depth dependence. The comparison below
adds a nonnegative sign on an explicit small-alpha interval. Uniform
nonlinear finite-beta errors remain open, and the magnitude bound does not
permit exchanging the beta and volume limits.

[SU2WilsonAveragedGaugeCoordinates.lean](SU2WilsonAveragedGaugeCoordinates.lean)
constructs the exact Gaussian cell gauge coordinates. All 49 free link
coordinates and all 16 scalar gauge coordinates are retained. The augmented
65-dimensional change of variables has determinant modulus one, and the
raw complete path average has the exact compensated gauge transport.
This is a Gaussian coordinate choice; the nonlinear block remains the
normalized full-cell SU(2) kernel.

[SU2WilsonAveragedGaugePropagator.lean](SU2WilsonAveragedGaugePropagator.lean)
proves the complete unitary alias transform, including its coefficient
`1/4`. The smoothed diagonal propagator has
`Dnext_mu=1/alpha+(1/16)*sum_alias |qraw_mu|^2*Dfine_mu`. Its weighted
gauge projection is exactly the actual generated precision. The actual
49-direction conditional determinant retains every fine and coarse gauge
factor. Matrix invertibility and transport identities are discharged from
positive fine weights, unit phases and a nonzero coarse covariant gradient.
The reusable algebra is
[GaussianGaugeElimination.lean](../../ProbabilityTheory/GaussianGaugeElimination.lean).
These are precision identities; a complex Gaussian with density
`exp(-(z^* H z)/2)` has covariance `2*H^-1`.

[SU2WilsonAveragedPropagatorChain.lean](SU2WilsonAveragedPropagatorChain.lean)
proves exact finite-depth recursion and determinant telescoping, with every
fine character counted once. Put `F(D,d)=product(D)*sum_mu |d_mu|^2/D_mu`.
At a single conditional cell, `det(H)*product_alias(Ffine)=alpha^4*Fnext`.
Starting from the actual Maxwell symbol gives the complete determinant
`alpha^(4*N)*product_finest(lambda^2)*product_coarse(Ffinal)`, where
`N=sum_{k=0}^j card(Site(4,scaleIndex(n,k)))` and `lambda=sum_mu |d_mu|^2`.
The theorem assumes every coarse covariant mode is nonzero. A nontrivial
global charged holonomy suffices and the existing side-three calibration
satisfies it. The actual normalized Haar free energy has the corresponding
Gaussian limit at fixed finite volume and depth.

[SU2WilsonAveragedHarmonicReference.lean](SU2WilsonAveragedHarmonicReference.lean)
settles the identity reference separately. The full raw average has amplitude
`1/2` on four harmonic modes and vanishes on all other zero-coarse-momentum
aliases. Packing the exact soft penalty as precision `alpha/4` on these four
modes gives a positive complete matrix. The fifteen actual tree gauge
directions have Fourier-minor Gram determinant `1/16`. The actual conditional
factor satisfies `det(H)*product_nonzero_alias(Ffine)=alpha^4/16`, and its
source covariance is `alpha^-1*I`; the generated harmonic precision is zero.
The four physical harmonic directions remain present.

The complete finite-depth reference is therefore
`alpha^(4*N)*16^(-J)*product_finest_nonzero(lambda^2)*product_coarse_nonzero(Ffinal)`,
where `J=j+1` is the actual number of integration steps. The reference physical
symbol is zero at the trivial character. Its auxiliary positive diagonal
value is unused in the physical precision and determinant factors; no zero
Maxwell eigenvalue is inverted. The reference determinant is proved positive.
Both sides of the actual fixed-volume Haar limit now have exact closed
finite diagonal formulas. A strict reversed determinant ordering implies
arbitrarily large beta with negative generated free energy, but the strict
numerical inequality remains an explicit premise. No determinant sign,
uniform nonlinear finite-beta error, or exchange of limits is asserted.
The packet is `currentYangMillsAveragedNonzeroDiagonal_packet`.

[SU2WilsonAveragedGaussianNoise.lean](SU2WilsonAveragedGaussianNoise.lean)
resolves the added noise in this actual diagonal recursion. At `J` steps,
`Dfinal=N_J+transported(Dfine)`, where
`N_J(mu)=(A_J+B_J*cos(k_mu))/alpha`,
`A_J=(8/9)*(1-4^(-J))+(16/45)*(1-16^(-J))` and
`B_J=(4/9)*(1-4^(-J))-(16/45)*(1-16^(-J))`.
The exact coefficient update is
`(A,B) -> (1+3*A/16+B/8,A/16+B/8)`.
For every `alpha>0`, before volume, positive depth and unit background phases,
`1/alpha<=N_J<=4/(3*alpha)`. Its spatial matrix is exactly diagonal plus
forward and backward translations along the link direction, with coefficients
`A_J/alpha` and `B_J/(2*alpha)` carrying the unit background phases.
It vanishes beyond distance one in the existing torus pseudometric.
For every `eta>=0`, fixed before volume and depth, its weighted row sum is
at most `4*exp(eta)/(3*alpha)`, including diagonal and neighbor terms.
This controls the added propagator parameter; the transported fine term is
explicit and no complete conditional-covariance or determinant-ordering
bound follows. The packet is `currentYangMillsAveragedGaussianNoise_packet`.

The same module bounds the transported actual Maxwell data by the coarse
bare propagator. At nonzero coarse covariant modes, the complete actual
parameter satisfies `1/alpha<=D_J<=4/(3*alpha)+1/lambda_coarse`, with alpha
chosen before volume, depth and every compatible unit background.
The complete per-mode scalar gauge factor obeys
`lambda/alpha^3<=F(D_J,d)<=lambda*(4/(3*alpha)+1/lambda)^3`.
The algebraic bare inverse is zero at a zero covariant mode; the physical
harmonic reference retains its separate exact factor. No harmonic Gaussian
inverse or twisted-versus-reference product ordering is inferred. The
long-range coarse Maxwell term stays explicit rather than being estimated
by a volume-dependent supremum.

[SU2WilsonAveragedGaussianRemainder.lean](SU2WilsonAveragedGaussianRemainder.lean)
isolates the actual principal alias at every step. All other aliases have
Maxwell symbol at least two. The complete bare contribution is the one
retained branch plus a nonnegative remainder at most `(1-4^(-J))/6`,
hence `1/6`. Including the exact noise gives a remainder between
`1/alpha` and `4/(3*alpha)+1/6`; for `alpha=4` this is `[1/4,1/2]`.
A separate comparison proves
`0<=1/lambda_coarse-Dfine_J<=1/2`, uniformly in positive finite depth,
volume and compatible unit Cartan roots. Thus at `alpha=4`,
`norm(D_J-1/lambda_coarse)<=1/3` and, at every nonzero covariant mode,
`norm(lambda_coarse*D_J-1)<=lambda_coarse/3`.
The constants precede volume and depth; module index `j` counts `J=j+1`
steps. Zero-mode inverse values remain algebraic conventions, with the
physical harmonic reference separate. The chosen branch can change at
phase boundaries. These pointwise bounds do not establish analyticity,
spatial decay of the conditional inverse, or nonlinear Haar estimates.

[SU2WilsonAveragedGaussianPrecision.lean](SU2WilsonAveragedGaussianPrecision.lean)
retains the actual principal-root path filter `f`, with
`1/4<=norm(f)^2<=1` and exact gradient identity
`d_coarse=f*(2^J*d_fine)`. Put `r=sum(norm(2^J*d_fine)^2)`,
`c=product(norm(f)^2)` and let `B` be the complete regular part at `alpha=4`.
The actual parameter is `D_mu=c*norm(f_mu)^2/r+B_mu`.
Its physical precision has the exact form
`K=diagonal(r/h)-(d/h)*a^-1*(star(d)/h)`, where
`h_mu=c*norm(f_mu)^2+r*B_mu` and
`a=(1-sum(norm(e_mu)^2*B_mu/h_mu))/c`.
The bounds `1/1024<=h_mu<=33` and `1/132<=a<=256` precede volume,
finite depth and compatible unit Cartan roots. No inverse of `r` occurs
in this precision formula. The full repeated Schur matrix is identified
with its Fourier multiplier at nonresonant charged backgrounds and at the
identity background, including the physical harmonic zero symbol.
Other resonant backgrounds retain a separate operator-identification
obligation. The reusable root-chain estimate is in
[DyadicRootAveraging.lean](../../Analysis/DyadicRootAveraging.lean).
These real-momentum identities do not establish a complex strip, spatial
conditional covariance decay or nonlinear Haar reserve.

[SU2WilsonAveragedGaussianAnalytic.lean](SU2WilsonAveragedGaussianAnalytic.lean)
continues the actual regular parameter locally while holding the retained
alias fixed. Opposite phases replace conjugation of the complex momentum.
The complete raw weights have norm sum at most `4^(-J)*exp(5*delta)`.
Every excluded alias has rescaled real Maxwell symbol at least `8`; on
the polydisc `norm(t_mu)<=1/4` its continued real part is at least
`4*4^(-J)`. The complete remainder includes the exact noise at `alpha=4`
and has the bound `M=exp(5/4)/4+exp(1/4)/3`, before volume, depth and
compatible unit roots. At zero perturbation it is exactly `fullRemainder`.
It is holomorphic in each momentum coordinate on the same disc, with
order-k derivative bound `k!*M*8^k`. On the inner disc `norm(z)<=1/8`
its derivative and variation from the actual real parameter are bounded
by `16*M` and `16*M*norm(z)`, respectively. The generic dispersion
perturbation estimate is in
[ComplexLatticeDispersion.lean](../../Analysis/ComplexLatticeDispersion.lean).
The same module now continues the full pole-cleared precision. Define
`nz(R,M,a)=min(R/2,a*R/(8*M))`,
`H=exp(1/4)^10+81*M`,
`r0=min(nz(1/4,exp(1/4),1/2),nz(1/4,H,1/1024))` and
`A=65536*(1+663552*M)`. Then `rho=nz(r0,A,1/132)>0` is fixed before
volume, finite depth, compatible unit roots, character and coordinate.
On each coordinate disc `norm(z)<=rho`, the diagonal denominators have
norm at least `1/2048`, the cleared gauge factor has norm at least `1/264`,
and every precision entry has norm at most `10^10`. The entries are
holomorphic inside the disc, with order-k response bounded by
`k!*10^10/(rho/2)^k` and half-disc variation bounded by
`(4*10^10/rho)*norm(z)`.

`continuedParameter_actual` identifies the complete continued parameter
with the actual diagonal flow at all unit perturbations.
`continuedPrecision_actual` identifies the matrix on nearby unit phases
whenever the perturbed coarse covariant gradient is nonzero; it does not
merely compare values at the base point. The generic Cauchy and
nonvanishing estimates are in
[HolomorphicDiskBounds.lean](../../Analysis/HolomorphicDiskBounds.lean).
The complete diagonal flow and pole-cleared matrix now depend only on
coarse covariant phases, across compatible root choices and torus sizes.
The real matrix has a global `2*pi`-periodic momentum representative.
`continuedPrecision_eq_perturbed_cleared` includes a perturbed harmonic
point via the physical zero symbol, without identifying it with the naive
finite inverse `precisionFamily` at that point.

Let `eta=rho/(2*pi)>0`. The exact finite-torus multiplier satisfies
`norm(K_J(e,f))<=2*10^10*exp(-eta*dist(e,f))`, and its row sum weighted by
`exp((eta/2)*dist)` is at most
`2*10^10*exponentialVolumeBound 4 (eta/2)`. These constants precede volume,
all positive finite elimination depths and compatible unit Cartan roots.
Near and diagonal entries are included. `generatedPrecision_entry_exp_decay`
and `generatedPrecision_weighted_row_le` prove these inequalities for the
actual repeated Schur operator at every compatible Cartan background,
including resonance. `continuous_generatedPrecision_tilt` proves continuity
of the actual finite changing-volume Schur recursion. `bound_of_nonresonant`
extends scalar inequalities along compatible unit-circle phase tilts, with
unchanged constants. This uses no global principal branch or inverse of a
physical harmonic covariance. The closed-form Fourier operator dictionary
at other resonant backgrounds remains separate from these inequalities.
`generatedPrecision_identity_weighted_row_le` is also available for the
physical identity reference including harmonic zeros.

The reusable finite-grid proof is in
[FiniteDifferenceBounds.lean](../../Analysis/FiniteDifferenceBounds.lean) and
[FiniteFourierLocalization.lean](../../Analysis/FiniteFourierLocalization.lean).
It derives uniform real derivatives from the local holomorphic germs and
uses every finite Fourier coefficient exactly. It assumes no infinite-grid
limit or continuous principal branch. The remaining resonant operator
identifications and nonlinear Haar reserve are separate obligations. The
full massless covariance is not asserted to decay exponentially.

[SU2WilsonAveragedConditionalLocality.lean](SU2WilsonAveragedConditionalLocality.lean)
proves the actual next conditional upper quadratic rate `5*alpha/4`, before
volume, depth and compatible Cartan background. At `alpha=4` combine its
upper bound `5` with `gamma=4/(36*65544*pi^2)>0`. Put
`eta0=precisionDecayRate/2`,
`C=2*10^10*exponentialVolumeBound 4 eta0 +
49*exp(4*(eta0+1))*exponentialVolumeBound 4 1` and `q=1-gamma/6`.
The rate
`lambda=eta0*(-log q)/(2*(log(1+C/6)-log q))` is positive and fixed before
volume and elimination depth. Actual inverse entries are bounded by
`(2/gamma)*exp(-lambda*dist)`, and the half-rate weighted row constant is
`(98/gamma)*exponentialVolumeBound 4 (lambda/2)`. The coordinate origins
are their actual ancestor cells on the current coarse circle torus.
Coincident and nearby coordinates are included. Arbitrary separated linear
sources obey the corresponding inverse-form bound with their counting-sum
norms. These spatial theorems now cover every compatible Cartan background,
including resonance, with the same constants. Identity-background corollaries
cover the physical harmonic zero of the generated finer precision.
Other resonant closed-form operator identifications remain open.

[WilsonGaussianRegions.lean](WilsonGaussianRegions.lean) extends the charged
conditional reference estimate to bounded nonlinear regional marks. For a
left patch of size `m`, bounded by `M`, and a right mark with coordinate
Lipschitz coefficients `sqrt(beta)*L_k`, it proves covariance at most
`C_m*M*exp(-lambda*D)*sum L`, where
`C_m=4*sqrt(10*(m+1))/gamma`. Constants precede positive beta, volume, depth
and every compatible Cartan background. The support of `L` is separated
from the left patch by `D`; nonpositive `D` is allowed. Patch-size and mark
bounds must be uniform when the theorem is applied to a volume family.
`conditionalGaussian_region_second` proves the actual second parameter
derivative bound under the fixed reference, with terms
`C_m*exp(-lambda*D)*(M_2*sum L_0+2*M_1*sum L_1+M_0*sum L_2)`.
The first derivatives exist in the uniform norm along the family, the
second derivatives at the evaluation point; the three right jets have
separately assumed thermal Lipschitz bounds.

The reusable proof in
[GaussianLocalizedCovariance.lean](../../ProbabilityTheory/GaussianLocalizedCovariance.lean)
uses exact Schur innovation coupling and the full inverse cross block.
Its normalized pair identity retains both regional partition factors;
positive lower bounds `a,b` divide the covariance estimate by `a*b`.
Uniform-norm differentiation retains all three second-response terms.
Coordinate relabeling reuses the existing exact normalized-law transport
in `GaussianNonlinearSources`. These are charged Gaussian statements:
constructing actual Haar activities and their normalizers, differentiating
a changing measure, connected reconstruction and the full signed reserve
remain open. Finite response bounds do not imply all-order localization.

The `Boundary` namespace in `WilsonGaussianRegions` extends this reference
to every principal region. It uses
[RegionalResolvent.lean](../../ProbabilityTheory/RegionalResolvent.lean)
for inherited inverse rows, exact mean `-H_SS^{-1} H_SSc xi`, and the complete
square/partition shift. `response_bound` gives `C*B*exp(-eta*R)` for exterior
data bounded by `B`, with constants before region, volume, finite depth and
every compatible Cartan background. `thermal_response_bound` reduces this
to `delta/beta` with a logarithmic collar; `thermal_halo_card` reuses the
existing fourth-power lattice count. Neither estimates an actual Haar
conditional mean nor pays the generated regional normalization.

[WilsonFlatKineticBounds.lean](WilsonFlatKineticBounds.lean) calibrates the full
three-color real row map with the complete finer Schur prior. Its zero-noise
trial gives `generatedQuadratic <= (alpha/2)*mass(A)`. The actual path-mean
Jacobian at any rooted reference is the canonical average and contracts squared
counting mass by `1/4`, even at curved retained fields. Consequently the current
row-model precision has upper rate `alpha+delta/4`. At every flat retained field,
`4 <= alpha,delta <= 8` gives `4*gamma I <= H_G <= 10 I`, before volume and finer
depth, and `norm((beta*H_G)^-1) <= 1/(4*beta*gamma)` for `beta > 0`. These are
counting bounds; the separate exact color-law dictionary below supplies its
stated all-flat Gaussian spatial consequence at penalty four. A curved
generated Haar Hessian is not identified with this row model.
`flat_packed_regional_source_gain` reads disjoint sets of physical
plaquettes from the common flat reference. The projection bounds in
[AffineQuadraticElimination.lean](../../Analysis/AffineQuadraticElimination.lean)
control the separately computed minimum shifts for orthogonal free
masks by one reference energy. The manuscript uses the masked rows
and the primitive rooted source estimate to control those shifts in
the actual full-Haar flat posterior. The single-pin calculation shows
why some of this boundary cost comes from mixed rows.

[WilsonFlatGauge.lean](WilsonFlatGauge.lean) gives an exact based gauge normal
form for flat fields of any group and dimension on these tori. The result
retains commuting seam holonomies, each proved equal to the actual ordered
product around its coordinate circle. It also proves the converse flatness.
[SU2FlatGauge.lean](SU2FlatGauge.lean) puts every commuting SU(2) family in one
common Cartan frame, including central and degenerate families. Consequently,
for each zero-action retained field there are a genuine gauge transformation
and constant Cartan angles `abs(theta_mu) <= pi/(n+3)`. The same choices precede
all depths and real couplings in the exact equalities of actual generated
relative densities and free energies; finite-parameter normalizers remain.
The selector is pointwise. Equality of generated values alone is not used to
transfer derivatives. [SU2FlatGaugeTransport.lean](SU2FlatGaugeTransport.lean)
proves the independent exact history, moving-retained joint-Hessian and full
Schur transport under fixed local frames, retaining every kernel normalizer.
[SU2FlatGaussianSchur.lean](SU2FlatGaussianSchur.lean) identifies the complete
real Schur minimum and next current row form with neutral and charged
conditional matrices. The full minimum retains every real color and every
finer mismatch; conditional square completion allows finest Maxwell gauge
zero modes. For every flat retained field, one local color equivalence precedes
all depths and positive couplings in the normalized current Gaussian law and
its transported quadratic-curvature covariance at penalties both equal to
four. Each linkwise squared norm, hence any spatially weighted squared mass,
is preserved. The covariance bound is `(3/2)*((32/gamma)*exp(-lambda*(d-4)))^2`
with the existing volume- and depth-independent positive constants. The current
normalizer is finite and positive for `beta>0`, `alpha,delta>=4` and flat fields.
No smooth selector, spatial theorem throughout the full penalty interval
`[4,8]`, curved nonlinear Haar comparison, fresh source partition bound or
signed bad-region reserve is asserted.

[WilsonKineticWinding.lean](WilsonKineticWinding.lean) reconstructs the actual
penalty-four continuous curvature factor from absolutely summable integer
Fourier coefficients, with exact finite-grid aliasing. Its ordered integer
connectors retain winding and define a continuous gauge-invariant positive
nonlinear reference. The exact signed correction to the frozen short-connector
reference includes both row cross terms and winding-square terms. Each
nonzero integer-minus-short term has a nonzero coordinate winding witness.
[WilsonKineticWindingResponse.lean](WilsonKineticWindingResponse.lean) proves
all finite-order response bounds. With `eta=factorDecayRate>0`,
`B=80000*((1+exp(-eta/8))/(1-exp(-eta/8)))^4` and `rho=eta/128`, its order-r
ambient Frechet derivative is at most
`32*B^2*exp(5*eta/32)*(r+1)!/rho^r * exp(-eta*(n+3)/32)` per plaquette.
The constants precede volume, depth, field and rotation frames. The proof
also bounds the path-length-weighted derivative sum. The correction and its
first derivative vanish at every flat field, including nontrivial global
holonomies. [WilsonKineticWindingFlat.lean](WilsonKineticWindingFlat.lean)
proves the complete generated flat-Hessian identity at penalty four: for every
side `n+3`, depth `j`, flat field `B` and full real link tangent `A`, the genuine
second variation of the integer-path energy along `exp(t*A)*B` is exactly
`2*generatedQuadratic n j 4 B A`. Equivalently, this is the Hessian of the
unchanged short-path reference plus its signed winding correction. Real-even
Fourier coefficients, counting Parseval, all resonances and the full
neutral/charged real Schur decomposition retain all colors and zero modes.
The gauge is fixed before differentiation.
[WilsonKineticWindingOperators.lean](WilsonKineticWindingOperators.lean)
identifies the actual integer-path curl filter and its exact counting adjoint.
The adjoint reverses the original ordered word, retaining winding and link
orientations. The Gram operator is the full integer-displacement principal
operator plus a curvature error. If plaquette chords are at most `theta`,
its exponentially weighted L2 norm is bounded by
`2*theta*(M2*M0+M1^2)`, with `Mr=sum |a_k|*exp(zeta*|k|_1)*|k|_1^r`.
For the actual Wilson coefficients, `rho=factorDecayRate/16>0` and
`0<=zeta<=rho` give `Mr<=r!*coefficientBudget/rho^r` at every finite order.
The operator error is therefore at most `6*theta*coefficientBudget^2/rho^2`.
Summing the two components on all plaquette planes gives
`abs(integerQuadratic-integerPrincipalQuadratic)
 <=12*theta*coefficientBudget^2/rho^2*fieldEnergy`.
The Wilson reserve is unchanged. Constants precede volume, depth, background,
spatial center and input tangent. This curl-relative error does not yet
identify the principal form with the curved eliminated quadratic form or
supply the nonlinear derivative contacts and current-law reserve.
[WilsonKineticWindingProducts.lean](WilsonKineticWindingProducts.lean)
extends the unreduced integer path product to matrix coefficients and the
actual 49 rooted channels. Physical/channel norm comparison costs seven;
entry first moments A,B give inverse error `33614*theta*A*B`, assuming the
coefficient convolution identity. [WilsonConditionalCellFrame.lean](WilsonConditionalCellFrame.lean)
removes the fine cell phases with exact seam and action identities.
[WilsonConditionalSymbol.lean](WilsonConditionalSymbol.lean) retains all 16
aliases, proves exact finite-torus sampling and unitary Cartan-cell matching,
and gives a continuous periodic matrix H_j(p) with `Gamma*I<=H_j(p)<=5*I`.
Here `Gamma=uniformConditionalRate 4>0`; at penalty four the inverse
polynomial of scale six has tail `(1-Gamma/6)^N/Gamma`. Accuracy determines
N before depth, momentum and volume. [WilsonConditionalPolynomial.lean](WilsonConditionalPolynomial.lean)
also treats the complete real current precision for alpha,delta in [4,8],
with lower rate `4*Gamma` and polynomial scale `10+4*Gamma`. These two
normalizations remain explicit.
[WilsonReferenceTangentLift.lean](WilsonReferenceTangentLift.lean) gives an
exact right inverse of the actual block derivative at every retained field;
its fine curl energy is four times coarse curl energy. Translation by this
lift rewrites the current Schur minimum with zero soft mismatch and the
complete generated prior. At flat retained fields and prior penalty four,
that source has squared norm at most `4*(wilsonReserve+2*coefficientBudget^2)`
times coarse curl energy, uniformly in volume and prior depth, and vanishes
on zero-curl tangents.
[WilsonConditionalInverse.lean](WilsonConditionalInverse.lean) identifies
finite-grid coefficients with entries of the complete Gaussian conditional
and its inverse. Their real integer Fourier coefficients have exponential
decay, all weighted moments and exact two-sided matrix convolution identities.
For `eta<=lambda/16`, inverse moments of order r are bounded by
`r!*B_I/(lambda/16)^r`, with `B_I=(2/Gamma)*Z(lambda/8)` and
`Z(t)=((1+exp(-t))/(1-exp(-t)))^4`; forward moments use
`B_H=conditionalRowConstant*Z(a/8)` and `a/16`, where a is precisionRowRate.
Constants precede volume and elimination depth. The covariant path filters
have inverse-product error at most
`33614*(B_H/(a/16))*(B_I/(lambda/16))*theta` in the weighted root norm,
for retained plaquette chords at most theta. The permitted rate includes
the fixed kinetic comparison rate.
[WilsonConditionalParametrix.lean](WilsonConditionalParametrix.lean) constructs
an actual inverse on `C_inv*theta<1`, with bound `343*B_I/(1-C_inv*theta)`;
its bilinear approximation error retains both source norms.
[WilsonReferenceIntegerPaths.lean](WilsonReferenceIntegerPaths.lean) identifies
all reference-lift integer paths, including negative steps and windings.
[WilsonConditionalPrincipal.lean](WilsonConditionalPrincipal.lean) identifies
the full alias prior with restricted fine precision and the soft block term
with exactly four times the actual averaging Gram.
[WilsonKineticWindingConvolution.lean](WilsonKineticWindingConvolution.lean)
provides rectangular filters and weighted convolution moments.
[WilsonKineticCurlGram.lean](WilsonKineticCurlGram.lean) compares the positive
full integer curl/factor Gram with the complete precision filter, with error
`C_G*theta`, where `rho=factorDecayRate/16`,
`W=wilsonReserve+(B+B/rho)^2`, and
`C_G=(960*W+576*B^2/rho^2)*exp(2*rho)`.
Its counting form equals `integerQuadratic` on imaginary tangents exactly.
[WilsonConditionalReferenceGram.lean](WilsonConditionalReferenceGram.lean)
restricts this result to the physical free roots. Coarse rate eta uses fine
rate eta/2; the conditional error constant is `C_R=2*exp(2*rho)*C_G`.
For `L=C_inv+343*B_I*C_R`, `theta<=1/(2*(1+L))` and
`0<=eta<=min(2*rho,lambda/16)`, the actual positive conditional reference
satisfies `rootNorm(f)<=686*B_I*rootNorm(H*f)`.
Its counting bilinear form is symmetric and nonnegative at every background.
Constants precede volume and Gaussian elimination depth. Nonlinear
contacts, fresh normalized sources and the full current-Haar reserve
remain open.
[WilsonReferenceInverse.lean](WilsonReferenceInverse.lean) constructs the
actual positive conditional inverse with weighted bound `686*B_I`, and
proves the quadratic coercivity bound with the same constant. Writing
`C_W=wilsonReserve+B^2`, the exact translated source has squared norm at
most `1536*C_W^2*fieldEnergy`. Its inverse replacement error is at most
`L*(686*B_I)*1536*C_W^2*theta*fieldEnergy`.
[WilsonReferenceSchur.lean](WilsonReferenceSchur.lean) identifies the
attained minimum of the full fine integer quadratic plus four times the
actual block mismatch with lifted energy minus the source paired with the
conditional inverse. The minimizer lies in the three physical SU(2) tangent
directions when the coarse field does. The cost is twice the quadratic
Wilson action. These exact reference identities do not pay the complete
nonlinear current comparison or the contact-minus-variance reserve.
[WilsonReferenceCurvature.lean](WilsonReferenceCurvature.lean) proves the
adjacent-cell curl reconstruction for the actual reference block. Its
commutator error is at most `3*theta` in counting L2. On the fixed positive
window `min(theta_star,1/(2*(1+82320*B_I*C_W)))`, the complete reference
Schur minimum is at least `fieldEnergy/4460594`, before volume and Gaussian
depth. The three-color Wilson-normalized quadratic cost is at least
`fieldEnergy/8921188`. This fixed reference comparison is not an iterative
coupling loss; the nonlinear signed reserve and normalized sources remain
open.
[WilsonOrderedLie.lean](WilsonOrderedLie.lean) provides true ordered unit
left-link derivatives of quaternion words. Its exact insertion rule keeps
inverse factors, repeated links and every noncommutative contact.
[WilsonKineticWindingLocality.lean](WilsonKineticWindingLocality.lean)
reconstructs the signed winding correction from gauge-invariant interactions
with actual path supports and linear Steiner network bounds. For every
`r`, `0 <= epsilon <= eta/1024` and root link, the spatially weighted sum of
sup norms over every supported rotation word is at most
`96*B^2*(2*r+1)!/rho^(2*r+1)*exp(7*eta/32)*exp(-eta*(n+3)/32)`.
The weight is `exp(2*epsilon*(card S + treeLength S))`. Constants precede
volume, depth, fields and arbitrary unit frames, including word-dependent
frames. Absolute convergence and actual derivative witnesses identify the
sum with the true ordered responses of the correction. This establishes
its reference response bounds; an all-order generated remainder estimate
and the curved current-Haar comparison remain open.
The frozen source is unchanged; beta times this correction is leading data.
No current nonlinear Haar comparison or normalized source-partition ratio is
claimed. Generic quadrature, absolute Fourier localization, integer-lattice
tails and local smooth-series differentiation live in the Analysis modules;
the free-Maxwell consumer retains its public quadrature names and statements.

[GaussianQuadraticMoments.lean](../../ProbabilityTheory/GaussianQuadraticMoments.lean)
normalizes the actual positive Hermitian density against product complex
Lebesgue measure. Completing the square proves the normalized source MGF
and every scalar moment, including empty coordinate sets. Real source
covariance is `re(v*H^-1*w)/beta`; complex conjugated covariance is
`2*(v*H^-1*w)/beta`, and the unconjugated complex second moment vanishes.
Square covariances follow by fourth-moment polarization. Retained means
are explicit in the shifted-square formula. For a real-entry precision it
also normalizes the actual real-coordinate density, proves independent real
and imaginary factorization, and gives real source-square covariances.
The exact Schur innovation map preserves Lebesgue measure and transports
the full normalized Gaussian law to the product of its Schur marginal and
conditional innovation. All normalizers and positive-beta scalings are explicit.

The conditional locality module applies these identities to its actual
centered charged reference `conditionalGaussianLaw`. Ordered plaquette curl
sources have coefficient sum at most four and radius at most two.
`conditionalGaussian_curvature_decay` bounds a real charged curvature
covariance by `(32/(beta*gamma))*exp(-lambda*(d-4))`.
`conditionalGaussian_curvature_energy_decay` bounds the centered
`beta/2` times charged curl-square covariance by
`((32/gamma)*exp(-lambda*(d-4)))^2`, independent of beta. Here `d` is the
distance between the projected plaquette bases in the current coarse metric.
All positive beta, every spatial volume and elimination depth, and every
compatible constant Cartan background are included, with diagonal and nearby
contacts. The identity-background conditional matrix is real at every
depth. `conditionalNeutralGaussianLaw` is its actual normalized real law,
and `conditionalColorGaussianLaw` is its product with the charged law:
one neutral real component and one charged complex component.
`conditionalColorGaussian_curvature_energy_covariance` is exactly one half
the squared real neutral inverse form plus the squared norm of the charged
inverse form. `conditionalColorGaussian_curvature_energy_decay` bounds it
by `(3/2)*((32/gamma)*exp(-lambda*(d-4)))^2`, with the same quantifier order
and all contacts included. `chargedHistoryGaussian_eliminate` transports
the complete normalized charged history to its generated Schur marginal.
These are exact centered quadratic reference expectations on the current
free coordinates and the next-finer curl rows. They do not identify the
full nonlinear Haar covariance or original finest marks after arbitrary
depth, and do not prove a positive nonlinear reserve.

The reusable finite matrix argument is in
[LocalizedResolvent.lean](../../ProbabilityTheory/LocalizedResolvent.lean).
Powers of `I-H/M` have both operator bound `q^k` and a spatial weighted row
bound `A^k`; interpolation and an exact finite geometric identity give the
inverse decay. Its constants contain no matrix-size factor or finite-range
premise. Applications separately supply coercivity, the upper rate and the
spatial row bound.

The exact temporal alias formulas are in
[SU2WilsonAveragedTemporal.lean](SU2WilsonAveragedTemporal.lean).
Every finest character occurs once among the `16^J` aliases. The cell and
ordered-path averaging filters retain the exact normalization. The time sum
includes both the ordinary and squared weights, with all contact terms.
The complete temporal matrix is a constant plus a center pole and massive
residues. Each massive residue has an explicit two-row Gram factor; its
scale is positive. The determinant identity retains the existing complete
four-component scalar gauge factor and the exact accumulated noise.

[SU2WilsonAveragedTemporalBounds.lean](SU2WilsonAveragedTemporalBounds.lean)
proves that the bare continuation satisfies `Mbare(-R) >= -26*R*I`.
For every `R>0` and `0<alpha<=1/(104*R)`, chosen before volume, depth and
compatible unit background phases, the complete actual continuation satisfies
`Mtotal(-R) >= I/(4*alpha)` and is positive definite throughout `[-R,1)`.
These statements require every coarse phase component to be nontrivial.
The actual Wilson noise coefficients meet the required inequalities at every
positive depth. The packet is `currentYangMillsAveragedTemporal_packet`.
Negative conditional zeros farther left remain possible.

[SU2WilsonAveragedTemporalSpectrum.lean](SU2WilsonAveragedTemporalSpectrum.lean)
derives a finite Hermitian representation of the cleared temporal determinant
polynomial at nonsingular constants, then removes that restriction from the
cyclic comparison by continuity. It retains every fine Maxwell factor and
the full coarse gauge factor. Four distinct actual spatial aliases supply nine pole
coordinates below `exp(32)`; a rank-three dimension argument gives enough
positive partners for every negative root. For
`0<alpha<=1/(104*exp(32))`, chosen before cell size, phases, depth and temporal
extent, the complete cyclic polynomial has norm at least its periodic
reference norm. Repeated roots, zero reference products and singular constant
matrices are included. The generic determinant and signed-count proofs are in
[GaussianStieltjesDeterminant.lean](../../ProbabilityTheory/GaussianStieltjesDeterminant.lean).
The actual Wilson noise coefficients discharge all coefficient conditions at
every positive dyadic depth. The packet is
`currentYangMillsAveragedTemporalSpectrum_packet`. Residue coordinates require
nontrivial coarse phase components.

[SU2WilsonAveragedGaussianOrdering.lean](SU2WilsonAveragedGaussianOrdering.lean)
extends the comparison to the complete physical charged Wilson determinant.
The finite geometric mean identifies `diagonalFlow` at every temporal phase;
fine root choices and coordinate permutations preserve the full character
product. Compatible circle-root perturbations and continuity of the actual
finite Gram matrix remove every genericity restriction. No harmonic Maxwell
mode is inverted. For `0<alpha<=1/(104*exp(32))`, fixed before volume, depth
and every compatible constant Cartan family, the identity determinant is at
most the background determinant. The actual logarithmic Gaussian correction
is nonnegative, and the exact normalized SU(2) Haar free energy has that
nonnegative limit at fixed volume and depth. The packet is
`currentYangMillsAveragedGaussianOrdering_packet`. A volume-uniform
finite-temperature relative error and even an eventual finite-temperature
sign when this limit vanishes remain separate obligations.

[SU2WilsonAveragedEvenEntropy.lean](SU2WilsonAveragedEvenEntropy.lean)
removes that small-alpha restriction on even-sided tori. For every
`alpha>0`, before every even side `n+3`, finite depth and compatible
constant Cartan family, the complete physical charged determinant is at
least its identity value. The actual temporal continuation is positive on
`[-1,1)`; even extent compares each real root outside this interval
separately. The generic proof is
[GaussianCyclicEven.lean](../../ProbabilityTheory/GaussianCyclicEven.lean).
Positive regularization and compatible phase continuity retain singular
constants, degenerate phases and harmonic reference modes. The exact
normalized Haar free energy has a nonnegative Gaussian limit at fixed
finite volume and depth. The packet is
`currentYangMillsAveragedEvenEntropy_packet`. This gives no eventual
finite-temperature sign, volume-uniform limit exchange or nonlinear
curvature-relative entropy bound. Odd sides retain the preceding
small-alpha result.

[SU2WilsonAveragedRelativeEntropy.lean](SU2WilsonAveragedRelativeEntropy.lean)
isolates the signed finite-temperature comparison under the actual full
history Haar posterior. Let `s=alpha*beta` and `M_l(h)` be the actual
averaged path mean of the coarsest eliminated field. The source
`X(V,W)=s*sum_l(pairing(V_l,M_l)-pairing(W_l,M_l))` has exponential
moment exactly equal to the generated-density ratio. Thus
`G(V)>=c` is equivalent to `E_1 exp(X(V,1))<=exp(-c)`.
All normalizers and older generated interactions remain in the law.

For retained Cartan profiles `V_t(l)=exp(i*t*a_l)`, the genuine
finite-temperature Hessian at identity is
`chi(a)=s*E(sum_l a_l^2*Re(M_l))-s^2*Cov(B_a,B_a)`, where
`B_a=sum_l a_l*Im_i(M_l)` and the expectation uses that same posterior.
Pure gauge profiles obey exact contact--covariance cancellation;
`chi(a+gradient(phi))=chi(a)`. The Wilson action has second derivative
`sum_p curl(a,p)^2`, so any local bound `G>=kappa*beta*S` requires
`chi(a)>=kappa*beta*sum_p curl(a,p)^2`. Constant profiles remain flat,
including winding sectors. A negative chi would give negative free
energies arbitrarily near identity; no such sign is proved here.
The packet is `currentYangMillsAveragedRelativeEntropy_packet`.
These exact identities supply neither the required positive susceptibility
bound nor a nonlinear barrier or a uniform coupling threshold.

[SU2WilsonAveragedResponseBounds.lean](SU2WilsonAveragedResponseBounds.lean)
proves upper bounds under that same full physical-history law. For every
`s=alpha*beta>=0`, every volume and finite depth, real retained-link
profile `a` and angle `t`,
`G(exp(i*t*a))<=s*sum_l(1-cos(t*a_l))` and
`d²G(exp(i*t*a))/dt²<=s*sum_l a_l²`. Internal colour conjugation pays
the odd source before estimation; the score covariance retains its
negative sign. The fields integrated out remain unrestricted SU(2).
The exact gauge identity permits replacing `a` by `a+gradient(phi)` in
the first upper envelope. This link-mass bound is not a proved spatial
curvature norm or a positive lower reserve.

For arbitrary retained SU(2) backgrounds `V,B`, the same module proves
`P_V=(P_B).tilted(X(V,B))` and finite genuine relative entropy, with
`G(V)-G(B)=-E_B X(V,B)-KL(P_B||P_V)`. A finite gauge transformation
gives exact cancellation between this source mean and entropy. Thus a
proposed lower barrier `G(V)>=c` is equivalent to
`KL(P_1||P_V)<=-E_1 X(V,1)-c`; this equivalence does not estimate the
remaining entropy gap. The reusable measure-theoretic identity is in
[ExponentialTiltEntropy.lean](../../ProbabilityTheory/ExponentialTiltEntropy.lean).
It requires integrability of the source and its exponential, proved here
by compactness and continuity of the actual finite-volume histories.

The same relative-response module now supplies independent compatible
flat-reference coordinates at arbitrary actual retained fields.
`relativeDensity_eq_freeReferenceIntegral` and
`integral_freeMarginalWeight` keep the original partition after every
complementary field is integrated with full Haar measure.
`freeMarginalCost_hessian` gives the expected contact minus score
covariance under that exact complementary conditional law. The current
selected Haar Jacobian remains separate from the logarithmic action.

[WilsonHaarColor.lean](WilsonHaarColor.lean) proves exact color cancellations
under this full complementary Haar law, for every finite volume and depth
and every real beta and alpha. The fiber partition is strictly positive,
and `free_fiber_expectation_eq_logLaw` identifies its normalized group
expectations with `freeMarginalFiberLaw` at zero selected coordinates.
At identity retained fields and identity flat-reference fields,
`fiber_first_color_zero`, `fiber_linear_color_zero` and
`fiber_mixed_color_covariance_zero` cancel first color-coordinate means,
their finite linear combinations and covariances between distinct colors.
For constant Cartan fields with arbitrary holonomy,
`cartan_fiber_charged_color_zero` and
`cartan_fiber_neutral_charged_covariance_zero` retain the charged first-mean
and neutral-charged covariance cancellations. Compatible dyadic Cartan
families give the original chain's flat-reference coordinates. Neither
the neutral mean nor three-color scalar triple products are forced to
vanish. These exact symmetries do not bound the remaining moments,
general nonlinear scores, bad regions or the nonlinear Hessian reserve.

`freeMarginalSteinResidual_eq` retains that Jacobian contact without
dividing by a vanishing density. `freeMarginalStein_fourth` and
`freeMarginalStein_shift_square_covariance` keep actual means, affine
shifts and every lower-moment correction. The square-covariance error is
bounded by three explicit actual residual moments. Their specified
inverse-coupling scales imply an inverse-coupling normalized error in
`freeMarginalStein_square_error_scaled`; the required residual estimates
are hypotheses, not proved bounds. A running reference coupling and
holonomy interaction must still be retained. These coordinates differ
from the parent-relative history chart, and identifying the original
physical marks requires further transport and nonlinear remainder bounds.

`historyPlaquette_signed_remainder_L2` also compares the original finest
Wilson plaquette under the actual full normalized history law. It retains
the signed non-Abelian cubic from `WilsonActionTaylor`. For beta positive,
the squared beta-normalized error is at most `5184/beta^2` times the sum
of actual normalized relative eighth moments. The reference plaquette is
flat and may depend continuously on the history, allowing gauge choices.
No moment bound, Gaussian replacement, chart conditioning or vanishing
actual cubic expectation is imposed. Raw link distances from identity
need not concentrate under a gauge-invariant law; a suitable reference
and its actual moment estimates remain required.

[SU2WilsonAveragedStein.lean](SU2WilsonAveragedStein.lean) proves smoothness
of the actual Haar normalizer in all quaternion coordinates and global C²
regularity of the complete history coordinate weight, including vanishing
path means. The density integrates on the original product of radius-pi
balls to the actual `relativeDensity`. The Haar Jacobian and its first
derivative vanish at the boundary, so zero extension preserves C¹
regularity. The general extension and compact integration lemmas are in
[CompactIntegrationByParts.lean](../../Analysis/CompactIntegrationByParts.lean).

`history_coordinate_ibp` gives integration by parts for every C¹ mark
under the full original coordinate law. `history_gaussian_residual`
expresses the normalized correction to a linear second moment through the
actual weighted derivative residual. The retained field and rooting
reference can be chosen independently. The original source moment equals
the coordinate moment exactly, and `freeEnergy_lower_iff_coordinate`
states the genuine nonlinear free-energy inequality in that same law.
All kernel normalizers remain explicit. Second-order slice identities
are retained. Quantitative spatial bounds on the residual and a positive
susceptibility reserve remain open.

The numerical [Haar importance diagnostic](../../../../../tools/yang-mills/averaged_haar_importance.py)
uses the complete coupled Gaussian proposal, the actual nonlinear ordered
paths and all kernel normalizers, with the variable exponential-chart Haar
Jacobian retained. It checks direct versus staged Gaussian energy,
quadratic scaling, non-Abelian gauge covariance and the exact center
sector. Its finite-volume estimates and standard errors remain statistical;
observed effective sample sizes do not control unsampled rare tails.
The [recorded runs](../../../../../tools/yang-mills/averaged_haar_importance_results.json)
include two independent seeds per geometry, source hashes, residuals and
raw paired log weights.

[SU2WilsonAveragedThermalHistory.lean](SU2WilsonAveragedThermalHistory.lean)
gives an unconditional thermal estimate for the same actual normalized
Haar history. Choose `alpha>0` and finite depth `j+1` before volume and
every flat retained field. Put `C_alpha=512+9*alpha/2`,
`c_j=fixedNoiseRate(alpha,j)>0`, `N=card(NoiseIndex n j)` and
`B_j=normalizerThreshold(alpha,1,j)`. At `beta>=B_j`, the rooted
posterior satisfies `E exp(beta*H/2)<=(4*C_alpha/c_j)^(8*N)` and
`beta*E(H)<=16*N*log(4*C_alpha/c_j)`.

Every gauge-invariant continuous finest-field mark transports exactly
to the original physical-history Haar posterior. Its finest Wilson action
therefore has the same mean bound and the extensive tail
`P(beta*S>=16*N*log(4*C_alpha/c_j)+2*r)<=exp(-r)`.
Since `N<=(49/15)*card(finest sites)`, the action density satisfies
`beta*E(S)<=card(finest sites)*(784/15)*log(4*C_alpha/c_j)`.
The logarithm is at most
`log(16*C_alpha*(65536+32/alpha))`
`+j*log(17*(2+1/localHistoryCoercivity(alpha)))`.
The constant is thus at most affine in depth and precedes volume and
every flat retained background. All Haar variables, ordered paths and
kernel denominators are retained. No chart or quiet exterior is required.
The packet is `currentYangMillsAveragedThermalHistory_packet`.
This extensive bound does not give joint activities for arbitrary selected
bad sets, spatial covariance decay, a depth-independent estimate, or the
signed curvature-relative free-energy comparison.

[SU2WilsonAveragedMarginalCurvature.lean](SU2WilsonAveragedMarginalCurvature.lean)
and [SU2WilsonAveragedRegionalResponse.lean](SU2WilsonAveragedRegionalResponse.lean)
prove a signed estimate for an actual regional Haar integral. The retained
Cartan profile changes the coarse link at the origin in direction zero;
independent rooted variables outside the selected region are fixed at
identity. All original Wilson weights, normalized kernels and generated
priors remain. For `alpha>0`, put
`kappa=localHistoryCoercivity(alpha)>0` before depth and volume.
The explicit positive `regionalResponseRadius(alpha,j)` and
`regionalResponseBeta(alpha,j)` precede volume and every nonempty region
of at most 34 variables. Above that threshold, and within that retained
interval, the actual logarithmic marginal has second derivative at least
`beta*kappa/8`. Exact conjugation symmetry removes the linear response,
so its identity-normalized free energy is at least `beta*kappa*t^2/16`
and at least `beta*(kappa/192)` times the actual coarse Wilson action.

The canonical `sourceRegion` contains every variable used by the changed
link's path average and has at most 33 variables. A nonflat retained profile
and strictly positive response exist before quantifying over volume.
Removing the selected chart restriction pays the actual Haar bad-region
probability, with response error `(4*s+24*s^2)*P(bad)`, `s=alpha*beta`.
The packet is `currentYangMillsAveragedRegionalResponse_packet`.

The explicit joint-chart threshold is at least `17^j`.
`depth_le_log_of_regionalResponseBeta_le` consequently bounds every
regionally certified depth by `log(beta)/log(17)`. For any `c>0`,
`not_regionalResponseBeta_le_of_linear_depth` rules out satisfying this
threshold at `j>=c*beta` once `beta>1/c^2`. This limits the existing
whole-history chart certificate; it does not prove an instability of the
averaged kernel or of its depth-uniform generated conditional Gaussian gap.

The identity restriction can be localized to the interaction collar.
`frozenFreeEnergy_collar` identifies the full relative partition ratios
for two exteriors matching on that collar whenever the region contains
all source variables. For the canonical region its collar has at most
72,996 coordinates, before depth and volume. Remote exterior fields are
arbitrary, including large fields. The packet uses this stronger version,
with the same constants and nonvacuity statement.
Averaging over the fluctuating collar still adds the covariance of
conditional scores. The radius and threshold retain depth dependence.
Arbitrary small-plaquette coarse
backgrounds, full generated free-energy coercivity and spatial covariance
decay remain open.

[SU2WilsonAveragedPressure.lean](SU2WilsonAveragedPressure.lean) proves a
finite-temperature lower bound for the actual normalized generated free
energy. At the identity reference, the complete classical history costs at
most `(512+9*alpha/2)` times the sum of independent Haar noise potentials,
uniformly in volume and depth. Every mismatch is paid by a telescoping
bound. There are `m_j=49*(16^(j+1)-1)/15` free group variables per coarse
site. For any `epsilon>0`, the existing one-link thermal estimate gives
`vacuumThreshold(alpha,epsilon,j)=max(normalizerThreshold(alpha,1,j),
1,[m_j*(2+16*sqrt(2*(512+9*alpha/2)))/epsilon]^2)` before volume and retained
field. `vacuumThreshold_eq` proves this formula. Above it,
`G/beta >= kappa(alpha)*S_coarse - epsilon*card(Site)`.
A fixed curvature density `theta>0` therefore yields
`G/beta >= kappa(alpha)*S_coarse/2` at the threshold with
`epsilon=kappa(alpha)*theta/2`. The threshold depends on depth and density;
the rate does not. The positive-density packet is instantiated with the
existing nonzero homogeneous family of density at least `19/49152` at
every volume. This additive error per site does not establish the
curvature-relative entropy estimate for flat fields or isolated defects.

[SU2WilsonAveragedCenter.lean](SU2WilsonAveragedCenter.lean) proves exact
symmetry under flat center-valued coarse fields for the actual normalized
kernel and every finite Haar chain. Ordered paths transform by the same
coarse center factor, including the common-endpoint connectors. The
field-dependent normalizer is preserved even at zero means. Compatible
center backgrounds are constructed by the existing reference lift, and
Haar translations preserve the full history measure. For every volume,
depth and real `beta,alpha`, `G(V*B)=G(V)` and `G(B)=0`, also on gauge
transforms of such `B`. The actual normalized generated probability law
is invariant. A minus-identity field is flat and nontrivial on every
torus; on the side-three torus its length-three winding Wilson path is
closed and has nonidentity holonomy. This covers center-valued fields and
their gauge orbits. It does not bound noncentral flat holonomies or imply
an infinite-volume phase statement.

The identity-normalized generated free energy still needs a relative
Haar-entropy estimate with a coupling threshold before volume. The
classical theorem, absolute cost and fixed-volume variational limit do
not supply that estimate. Nonlinear spatial covariance under the new
conditional laws, entrance and continuum construction remain separate.

The earlier [SU2WilsonAveragedCoercivity.lean](SU2WilsonAveragedCoercivity.lean)
polynomial bound and its two packets remain checked. Their classical
`c(alpha,theta)/J^3` lower bound is strengthened by the uniform barrier
above; both normalized free-energy statements retain volume-dependent
thresholds.

[SU2WilsonAveragedJets.lean](SU2WilsonAveragedJets.lean) identifies actual
rescaled polar-path tangents and the leading classical cost of every fixed
finite soft history, with the Gaussian rate alpha/(alpha+32). An exact
pure-gradient gauge recentering retains its commutator tangent; actual
Wilson action has the stated quartic limit and an explicit nonzero fine
witness. Every fixed finite polar iteration preserves the leading energy
comparison. These limits follow the fixed volume, depth and tangent data;
they give no uniform finite-radius remainder or all-order cumulant bound.

The critical reserve now closes the small-total-cost history iteration
and the deep near-zero-center barrier. The extensive classical theorem
discharges local-field coercivity; relative integrated Haar entropy remains open. The pointwise
variational-limit packet is `currentYangMillsAveragedVariationalLimit_packet`.

### The Gaussian normalization diagnostic

The [interval program](../../../../../tools/yang-mills/averaged_gaussian_diagnostic.py)
and [results](../../../../../tools/yang-mills/averaged_gaussian_results.json)
retain every generated Gaussian Schur complement and all forty-nine free
directions per cell. At depth two and coarse side three, the flat toron
with direction-zero link exp(i*pi/6) has charged log-determinant difference
`-11/250<D<-1/25` from the identity at alpha=64/3. Arb/Acb reproduces this
bracket at 192 and 256 bits from exact rational multiples of pi. The same
example at alpha=4 has `2/25<D<9/100`, certified at 192 bits.

The hard-constraint one-step calculation retains its linear coarea Jacobian
and gives `-4/5<D<-3/5` at 160 and 224 bits. These are finite Gaussian
coefficients. For the soft kernel, equality with the actual normalized
nonlinear Haar limit is proved at each fixed finite volume and depth. The
hard-constraint coefficient remains a separate Gaussian calculation. The
interval sign tests remain separate program-checked facts. Uniform nonlinear finite-beta relative
entropy and a nonlinear cheap-history family are not supplied. The negative
calibration does not reject every alpha, and the positive alpha=4 example
does not prove nonlinear stability.

The [local-source interval program](../../../../../tools/yang-mills/averaged_gaussian_source.py)
and [results](../../../../../tools/yang-mills/averaged_gaussian_source_results.json)
check a different normalization at alpha=4, side three and one step. For
the specified 21-plaquette Wilson source of strength `1/144`, changing the
flat direction-zero link from identity to `exp(i*pi/6)` changes the
conditional Gaussian source log-factor by a number strictly between
`11/1000000` and `12/1000000`. Both 192-bit and 256-bit runs retain all
49 free directions and certify positivity of every conditional Gram
matrix and the source tilt. The neutral colour cancels; the two charged
real colours contribute one complex log-determinant. This is a Gaussian
interval calculation outside Lean, not a new nonlinear Haar source-limit
theorem. Identity-only source normalization would leave a nonzero term
independent of beta; holonomy-dependent source/reference data must remain
explicit before asserting a residual of order `1/beta`.

The [signed-mode interval program](../../../../../tools/yang-mills/averaged_gaussian_signed_modes.py)
and [evidence](../../../../../tools/yang-mills/averaged_gaussian_signed_modes_results.json)
retain all 512 spatial aliases at depth three and alpha=4. At exact rational
transverse angles they verify three negative-cosine sign brackets at 128 and
192 bits. The analytic time-alias continuation identity and the endpoint
inequalities remain outside Lean; a unit-circle floating cross-check is
reported separately. These brackets obstruct the simple all-positive-mode
argument, not complete entropy ordering or nonlinear stability.
