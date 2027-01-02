# Navier–Stokes upstream integration

The shared Lean 4.36 project imports the OpenAI and Alpöge–Buckmaster
fluid-analysis libraries directly. This target checks the local interfaces
to those results. It makes no claim of unconditional regularity.

The `MettapediaNS` library is declared in the shared project at
[`lean/mettapedia`](../mettapedia/lakefile.lean), with
`srcDir = ../navier-stokes`. Build it from that project; this directory no
longer has a separate Lake configuration, manifest or toolchain. The NS
library shares dependencies and build outputs with the existing MeTTapedia
sources. Compatibility of a previously unchecked module still requires a
successful build. The shared sources include the Markov-category kernel interface
imported by the Navier–Stokes semigroup module, and the GSLT linear boundary
reduction and compatibility theorems in `Mettapedia.GSLT.Dynamics`. Its costed
history interface uses the existing `GSLT.Core.LooseRelationEquipment`.

The [stochastic-geometry overview](../../papers/benxiv/goertzel_ns.pdf)
([source](../../papers/benxiv/goertzel_ns.tex)) gives the current mathematical
trajectory: actual compatible histories, signed continuation contracts,
stochastic viscosity and a finite original reserve paying renewed geometry.
The intended arbitrary-data global regularity proof on both R3 and T3
remains open. The document separates Lean-certified continuation implications
from analytic physical payments, exact calculations and enclosed individual
histories; its appendices retain the earlier SG and microlocal derivations.
The [upstream correspondence audit](#paper-and-formal-statement-correspondence)
records the October manuscript/formalization comparison and the retained
formal hypotheses.

## Using the independent results

Each row is a separate pair of source files under `lean/mettapedia`.
Each pair needs only Mathlib and its standard dependencies. Importing
one leaves out the other pair, the NS audit and both external PDE libraries.

| Import | Direct local dependency | Main result |
| --- | --- | --- |
| [`Mettapedia.Analysis.SparseDisk`](../mettapedia/Mettapedia/Analysis/SparseDisk.lean) | [`DiskHarnack`](../mettapedia/Mettapedia/Analysis/DiskHarnack.lean) | Center estimate from a superlevel length fraction |
| [`Mettapedia.FluidDynamics.NavierStokes.ShearTransportDefect`](../mettapedia/Mettapedia/FluidDynamics/NavierStokes/ShearTransportDefect.lean) | [`SignedFrequencyOrbit`](../mettapedia/Mettapedia/FluidDynamics/NavierStokes/SignedFrequencyOrbit.lean) | Exact orbit counts, multiplier ratio and divergence of the larger signed error |

Three further modules can each be used alone. They share the import prefix
`Mettapedia.FluidDynamics.NavierStokes` and depend only on Mathlib.

- [`HelicalPhaseSelection`](../mettapedia/Mettapedia/FluidDynamics/NavierStokes/HelicalPhaseSelection.lean)
  gives the exact minimum number of factors for adjacent even angular
  indices. Its witness works at every order of the form `2k+1`.
- [`HelicalParentMomentum`](../mettapedia/Mettapedia/FluidDynamics/NavierStokes/HelicalParentMomentum.lean)
  proves conservation of the squared momentum for the pair of scalar
  equations with common pressure and time-dependent angular velocity.
- [`HelicalHighModeFeedback`](../mettapedia/Mettapedia/FluidDynamics/NavierStokes/HelicalHighModeFeedback.lean)
  checks signs of two explicit scalar coefficients.

Here is a complete example for the shear test with either sign of the unit shift.

```lean
import Mettapedia.FluidDynamics.NavierStokes.ShearTransportDefect

open Mettapedia.FluidDynamics.NavierStokes.ShearTransportDefect

example (m n : ℕ) (hn : 2 ≤ n) (b : ℤ) (hb : |b| = 1) :
    multiplier m ![n, b, 0] / multiplier m ![n, 0, 0] ≤ 1 / 4 :=
  (multiplier_div_axis m hn hb).trans_le (ratio_le_quarter m n)
```

The restriction on `n` matters. At `n = 1` the shifted mode has two equal
magnitudes and only 12 distinct signed permutations.

## What the shear test establishes

The [opening calculation](../../papers/benxiv/goertzel_ns.pdf#page=3)
compares two laws on the same smooth mean-zero data on the period-2π torus.
A unit shear moves a transverse wave from frequency (n,0,0) to (n,±1,0).
In the audited reconstruction the signed-permutation orbit size jumps from
6 to 24. The multiplier on convection is at most 1/4. The actual convection
is already divergence-free, so pressure cannot supply the missing part.

The [original import](MettapediaNS/ShearTransportDefect.lean) re-exports
the same declarations. For convection of norm at least `n/2`, a bounded
even chart remainder and an arbitrary odd term, the larger error on the
two signs is at least `3n/8` minus the norm of the even remainder.
`tendsto_signed_error` gives divergence along the full frequency sequence.
The sign attaining the larger error may depend on the frequency.
Identifying the Fourier modes with the fluid, estimating convection and
bounding the chart remainder remain analytic steps.

For the actual triangular solutions (U(y,t),0,V(x,y,t)), heat controls U
and scalar advection-diffusion controls the x derivative of V. The heat
kernel estimate on page 5 gives an initial-data bound on the all-time
integral of the vorticity supremum and a pathwise bound on the noisy flow
Jacobian at any amplitude. The vertical field cannot regenerate U.
The missing general estimate must handle that feedback. Neither the shear
calculation nor the separate similarity test establishes a singularity.

## History estimates and their scope

The [generated-curl calculation](labs/README.md#generated-curl-has-a-paid-mixed-parent-history)
tracks `eta=curl(u-exp(nu t Delta)u0)` along actual histories, in the
original-mean frame on the torus. An analytic original-data allowance
pays every interaction with the original heat reference on both domains.
The remaining physical self-stretching price is open; its free-payment
version fails on an actual generated periodic prefix. The continuum
estimates and local interval arguments are not new Lean certificates.

The [original-scale audit](labs/README.md#original-strain-scale-separates-paid-bursts-from-the-open-fine-history)
separates this self work into an already paid coarse-strain part and an
open signed fine-strain history. The delayed positive examples lie in the
coarse regime relative to their original data. They test retained memory,
not the missing fine-scale price; the arbitrary-data bound remains open.

The [Gaussian renewal audit](labs/README.md#low-record-gaussian-work-is-paid-finite-amplification-can-have-a-tiny-fine-bill)
pays all low-vorticity positive episodes from one original energy bank,
retaining their negative work and all diffusion in the open high-history
bill. An analytic import of finite smooth Euler amplification also gives
actual unforced whole-space prefixes with large finite vorticity gain
and arbitrarily small Gaussian fine cost at prescribed viscosity. Initial
energy grows across that family; no arbitrary-data payment or singularity
is established. The PDE arguments are not new Lean certificates.

The [transverse concentration bound](labs/README.md#concentrated-transverse-curl-forces-a-logarithmic-renewal-bill)
gives the complementary stress test: a critical shrinking curl core
would force a logarithmically divergent signed Gaussian bill despite
finite energy expenditure. Its check of the localized-profile scenario
retains the exact conditional hypotheses and uses only local `H1`
velocity convergence. It validates neither a singular profile nor the
still-open original-data upper payment.

The [elliptic material square](labs/README.md#an-elliptic-material-square-cancels-strain-work-and-retains-a-joint-defect)
uses the actual velocity and an inherited material second moment to cancel
strain work through a nonlocal cross term. Completing the square preserves
nonnegativity and enstrophy coercivity; an original energy bank pays its
isotropic-seed term. Its remaining joint source has both signs on actual
unforced solution starts; its complete history has no proved upper payment.
The identities are analytic, with exact finite controls, rather than new
Lean certificates.

The [prepared-frame stress test](labs/README.md#an-actual-heat-history-can-have-an-exponential-material-frame-bill)
finds exponentially large complete material bills on exact unforced heat
histories whose generated curl is zero. Actual vorticity-seeded second
moments can also grow exponentially while the physical mean decays.
This excludes polynomial original-norm prices for that observer, including
all its negative credits. Finite exponential allowances are not excluded;
the required arbitrary-data renewal estimate remains open.

The [low-slot payment](labs/README.md#one-original-allowance-pays-every-low-slot-in-generated-critical-work)
also pays every mixed coarse-curl contribution and the critical weight
correction, uniformly over actual unforced prefixes. The remaining
three-high self history keeps the full-fluid diffusion and generated
parents. Its first complete raw return can be positive; the signed
original-data allowance for that history remains open.

The [natural diffusion transfer](labs/README.md#natural-high-curl-diffusion-has-a-finite-original-transfer-fee)
compares the high curl's own geometric diffusion with the full-fluid
diffusion, with an explicit original-data fee and viscosity fraction.
This permits geometric estimates on that observation to feed the full
continuation argument. Its arbitrary signed history price remains open.

The [direction-source test](labs/README.md#high-curl-direction-sources-cannot-be-priced-by-pointwise-radial-work)
retains the complete parent source in the generated high curl's direction
equation. An actual unforced flow turns that observation with zero pointwise
radial source work, while its high self-stretching is zero. Scalar payment
cannot simply be renamed as an angular price; signed relative geometry and
transport must remain together. The arbitrary-data history estimate is open.

The [weak internal-force payment](labs/README.md#a-weak-internal-force-payment-for-the-generated-observation)
bounds the actual source of the full generated observation and a Gaussian
remainder in `L1` time and `L^(3/2)` space from original energy. Combining
the force terms transfers their derivatives to an explicit current test
field. Its critical norm and the complete renewal price remain unpaid;
the earlier sharp-filter results and their stated scope are preserved.

The [covering test](labs/README.md#periodic-copying-rules-out-a-proposed-linear-source-gain)
shows that a proposed universal linear conversion from the paid source
norm to critical self work undercounts repeated actual fluid cells.
The quadratic source clock has the required copying law; its coupling
to the complete critical return remains unproved.

The [normalized strain test](labs/README.md#viscosity-can-increase-a-normalized-strain-ratio-at-a-local-peak)
shows that viscosity can increase one proposed pointwise depletion
observer even at a local spatial peak. Its unweighted spacetime mass
has an original energy payment; the signed correlation with intense
vorticity required by the complete renewal bound remains open.

The [joint critical replay](labs/README.md#joint-critical-work-on-a-developed-unforced-history)
measures signed stretching and diffusion on completed developed-flow
snapshots, retaining the original heat. It tests a quantitative source
price and records the distinction between a published anti-twist mechanism
and the still-missing arbitrary-history payment.

The [complete critical recorder](labs/README.md#critical-work-recorded-from-the-original-start)
integrates stretching, diffusion and source spending from the original
start, retaining projection and quadrature defects. A completed finite
probe has a positive current burst while its accumulated excess remains
negative. This tests signed history; the arbitrary-data payment is open.

The [velocity--curl completion](labs/README.md#a-signed-velocity--curl-completion-retains-essential-compensation)
connects critical self work to velocity--vorticity alignment. Actual
short-time prefixes reject one unsigned conversion through the spent
energy clock: it loses essential cancellation as viscosity decreases.
The original signed coupling and full-datum allowance remain open.

The [angular history transfer](labs/README.md#angular-distance-gives-a-linear-core-history-source)
uses geodesic distance to retain a linear tangential-strain cost in a
conditional core estimate. It saves one logarithmic source power while
keeping the profile, inflow, boundary-cap and temporal-history inputs.
Those inputs are not derived from arbitrary data; regularity stays open.

The [cone regularity route](labs/README.md#an-existing-cone-theorem-closes-the-fixed-cap-branch)
uses Lei--Ren--Tian to close the angular barrier's fixed-cap branch
without an inner temporal modulus. The external PDE theorem is not
newly Lean-certified. The missing arbitrary-data task is cone supply
or a payment for renewed high-vorticity directions escaping every cone.

The [off-cone flux audit](labs/README.md#off-cone-flux-requires-a-source-price-and-transverse-reconstruction)
retains the exact transport--stretch cancellation outside a fixed cone.
It identifies separate source-cost and transverse-reconstruction obligations;
actual unforced flows show why neither can be omitted. The source estimate,
small-scale control and arbitrary-data renewal payment remain open.

The [joint reconstruction tests](labs/README.md#joint-directional-reconstruction-preserves-the-original-critical-bill)
show why combining directions preserves the original unpaid critical bill.
A [global curl constraint](labs/README.md#curl-reconstruction-forces-a-positive-completed-square-cost)
gives a valid compensation lower bound, but a developed-history check
shows that it accounts for too little of the actual cancellation alone.

The [geometric strain payment](labs/README.md#original-geometric-strain-payment-and-the-remaining-3d-feedback)
pays the coarse normal-curl contribution from original data on both domains.
The same critical clock holds at every amplitude in the invariant periodic
2D3C class. An actual unforced example shows why its normal maximum principle
does not extend to general 3D; the remaining signed feedback is open.

The [feedback-history test](labs/README.md#positive-geometric-feedback-can-remain-coarse-at-the-original-scale)
separates positive geometric feedback from actual unpaid fine work on the
same NS history. A [compatible Gaussian high-field split](labs/README.md#a-compatible-high-field-repair-retains-the-remaining-fine-3d-bill)
combines the existing mixed-slot payments with the geometric payment.
Its original-data fine three-dimensional history allowance remains open.

The [compatible high-field observation](labs/README.md#compatible-fine-feedback-and-its-actual-transport-source)
checks the repaired geometric bill on one preserved field and derives its
actual transport commutator. That source has a finite original-energy
payment in `L1`; the critical geometric history estimate remains open.

The [direct high-curl payment](labs/README.md#fixed-filter-sources-are-paid-in-the-required-critical-test)
strengthens the fixed-filter source bound to `L2` and pays its actual
entropy test with one quarter of natural high-curl diffusion. Parent work
has an original-data price. The remaining signed fine renewal is open;
full-curl reconstruction retains explicit original-data costs.

The [transverse history target](labs/README.md#two-vorticity-components-give-a-smaller-sufficient-history-bill)
uses Chae--Choe's two-component criterion to connect a transverse reserve to
full continuation. Its exact bill has one tilting term and no separate
axial-compression term. The original-data transverse history price remains
open; the analytic bridge does not establish arbitrary-data regularity.

The [meridional renewal test](labs/README.md#generated-meridional-self-work-can-be-positive-before-normal-overflow)
pays bounded-normal tilting and isolates meridional self-work from normal
overflow. An actual whole-space Gaussian birth has a positive residual
before overflow. This tests a free-payment shortcut, not the still-open
original-data clock or the preferred viscosity-dependent cutoff.

The [uniform tilting price](labs/README.md#uniform-tilting-price-and-the-unpaid-critical-geometric-factor)
removes a regularizer-dependent loss from bounded-normal tilting and
retains the joint meridional--overflow strain before taking its norm.
An existing developed snapshot at the original cutoff is diffusion-paid;
this is an endpoint diagnostic, not a complete-history payment.

The [joint strain equation](labs/README.md#joint-strain-evolution-keeps-pressure-and-threshold-crossings)
keeps full pressure, deformation, clipping and transport commutators.
An original account pays its normal-threshold source measure. Exact
unforced birth coefficients reject automatic damping of a proposed
geometric norm; the signed critical history payment remains open.

The [instantaneous depletion test](labs/README.md#large-instantaneous-directed-strain-can-have-a-small-actual-history)
uses published smooth Euler norm inflation and an analytic viscous transfer
to rule out a uniform pointwise directional-strain helper in actual
unforced periodic flows. Their vorticity time integral can stay small:
a large instantaneous rate does not establish an unaffordable history.
The original-data signed payment remains open. The same record archives
the completed original 384-grid full-critical history, with numerical
balances and frozen-field quadrature distinguished from PDE certification.

The [azimuthal geometry calculation](labs/README.md#a-complete-meridional-payment-in-the-classical-no-swirl-geometry)
pays the complete current meridional history from original data in the
classical no-swirl whole-space family. Its general-flow quotient keeps
symmetry and direction defects; one kinetic account pays its estimated
viscous defect. Joint nonlinear production and full-component coverage
remain open. Smooth actual-flow tests reject an automatic favorable sign
and universal removal of the fixed-axis regularizer. These are analytic
estimates with exact algebra checks, not new Lean regularity theorems.

## Whole-space continuation from a velocity L4 cap

[`WholeSpaceL4Continuation`](MettapediaNS/WholeSpaceL4Continuation.lean)
certifies the receiving implication needed by a uniform velocity `L4`
estimate on `R3`. For the actual smooth solenoidal NS evolution, with
its actual pressure and positive viscosity, integration by parts and
the existing Sobolev interpolation bound give

```text
E1' + nu E2 <= C nu^(-7) ||u||4^8 E1,
E1 = sum_i ||partial_i u||2^2,
E2 = sum_ij ||partial_i partial_j u||2^2.
```

The fixed constant is explicit in terms of the imported Sobolev constant.
A uniform velocity cap `||u(t)||4 <= M` therefore implies
`E1(t) <= E1(0) exp(C nu^(-7) M^8 t)`. The proof retains the
solenoidal transport cancellation and absorbs the remaining derivative
production into viscosity; it assumes no additional differential inequality.

`hasNSEvolution_of_l4_bound` chooses `M` for the original datum, viscosity
and prescribed horizon **before all actual solution prefixes** from that
datum. Such caps feed the existing gradient-energy continuation theorem.
`wholeSpaceStatementA_of_l4_bound` gives the conditional official
whole-space statement. Neither theorem constructs the velocity cap;
the arbitrary-data signed pressure payment remains open. This module
does not certify the corresponding periodic `L4` adapter or the more
general time-integrated Serrin criterion.

## Sparse vorticity components and renewed amplification

For a real harmonic function `f` on a disk of radius `r > 0` centered
at `c`, continuous up to the boundary and bounded above there by `M`,
take any slice `γ` with `‖γ(x) − c‖ ≤ |x|` for `|x| < r`. Suppose the
set of these parameters with `f(γ(x)) > a` has length at most `2rδ`,
where `0 ≤ δ < 1`. Then `Mettapedia.Analysis.harmonic_center_deficit_of_sparse`
gives

```text
(1 − δ)(M − a) ≤ (1 + δ)(M − f(c)).
```

[`SparsenessAnalyticContraction`](MettapediaNS/SparsenessAnalyticContraction.lean)
applies this to the real part of an analytic component. With `M = 65A/64`,
`a = A/2` and `δ ≤ 15/16`, the inequality gives `f(c) ≤ 991A/992`.
The periodic theorem uses the strict condition `δ < 15/16`.

[`PeriodicSparsenessContinuation`](MettapediaNS/PeriodicSparsenessContinuation.lean)
applies it to the actual periodic NS vorticity. Compatible signed component
slices at running maxima above one original threshold `B` give a component
bound `B`, a Euclidean BKM allowance `3BH`, continuation past `H`, and the
conditional official periodic statement. The slice's physical line,
holomorphic extension, complex amplitude bound and sparseness are all
explicit hypotheses referring to the same observation.

This is a third continuation consumer in **sparse analytic peak form**.
It does not yet certify the complete published escape-time PDE criterion:
the periodic critical-radius analyticity bridge and the dynamic supply of
sparse slices remain to be proved. The rational constants are retuned;
the sharp harmonic-measure theorem is not assumed.

[Bradshaw--Farhat--Grujic](https://arxiv.org/abs/1704.05546) give a whole-space
a priori signed-component sparseness radius `C(E₀)Ω^(-2/5)` when that radius
is at most one. Their regularity scale has exponent `Ω^(-1/2)`; with
viscosity restored it is proportional to `sqrt(ν/Ω)`. The remaining gain
is a factor `Ω^(-1/10)` in length, including its constants. The a priori
curl/negative-Sobolev estimate alone is kinematic; it supplies no arbitrary
history estimate.

The [scale and actual-history tests](labs/sparseness_scale_audit.py) retain
prepared concentration and show why positive amplification alone cannot
supply this gain. Actual unforced histories starting from
`A(sin y,sin z,sin x)` initially amplify beyond their initial maximum while
remaining nonsparse on every smaller critical ball, for a sufficiently
large finite amplitude. This leaves a larger threshold fixed from the full
original datum available. The
[Moffatt--Kimura scenario analysis](https://arxiv.org/abs/2511.00725)
provides a conditional geometric test: direction oscillation and the
length of the intense core must be controlled, in addition to its volume.
The new local PDE tests are analytic with exact algebraic checks; their
short-time transfer is not newly Lean-certified. Details and limitations
are in the [lab catalogue](labs/README.md#sparse-analytic-components-critical-scales-and-prepared-amplification).

The [curl-consistent core test](labs/pinched_core_flux.py) builds smooth
periodic velocity data with pinched closed cores, bounded energy and
bounded fixed logarithmic vorticity moments. Their intense segment can
shorten while the macroscopic loop stays fixed, so volume bounds alone
do not supply a smaller local width. Direction oscillation detects the
sharp pinch inside the intense region. A separate divergence-free flux
bound excludes a fully isotropic critical core staying in an acute cone,
under explicit profile and core-flux bounds. These are analytic geometric
tests, not a uniform unforced-history payment. The initial NS identities
retain viscosity, actual pressure and generated motion; later renewal
remains open. The [detailed construction](labs/README.md#curl-consistent-pinched-cores-and-the-flux-they-must-carry)
also distinguishes transport of initial curl observations from transport
of the nonlinear NS evolution.

The [signed stretching cancellation](MettapediaNS/PeriodicStretchingCancellation.lean)
now identifies the full physical source and proves its mean-subtracted
periodic test identity in Lean. The [Hardy renewal calculation](labs/README.md#signed-hardy-stretching-and-renewal-above-an-original-threshold)
uses a convex entropy that charges only vorticity above a fixed original
threshold, retaining magnitude and direction diffusion. The full periodic
real-Hardy CLMS estimate is not yet certified. Its analytic bound needs a
controlled BMO observer and a separate geometric passage to critical
sparseness; the arbitrary-data history estimate remains open.

[`PeriodicStretchingEnergy`](MettapediaNS/PeriodicStretchingEnergy.lean)
certifies the coarser L1 source payment directly from original energy.
The proposed logarithmic observer price already follows at this level;
it does not need the planned gradient estimate and gains no positive
power of the running vorticity maximum. The [mass-history analysis](labs/README.md#actual-vorticity-mass-source-tails-and-persistent-record-peaks)
gives an explicit conditional bound for record peaks retaining a fixed
positive intense vorticity mass. Shrinking-mass peaks remain outside that
condition. A coupled unforced packet family shows why a source-tail rate
uniform from energy alone is unavailable; full-datum rates remain open.

The [pressure-parent test](labs/README.md#canonical-pressure-parents-at-the-missing-power-scale)
retains the actual creation of strain by surrounding fluid. Two smooth
unit-energy data have identical coherent vortex cores and zero initial
stretching, but opposite second-order vorticity changes at their centers.
Their canonical exterior pressure Hessians attain the energy-based
`R^(-5)` bound, with either sign. At parent distance `R~Ω^(-2/5)` they can
create strain at order `Ω²`. The construction gives actual short-time
unforced histories; its PDE argument remains analytic. It excludes no
larger full-datum threshold and provides no arbitrary-data history bound.

The [joint directional pressure defect](labs/README.md#joint-directional-pressure-defect-and-its-original-reference-bank)
compares the actual gradient and canonical pressure Hessian with their
original heat references, using the same current vorticity direction in
both differences. Its nonnegative stock vanishes on planar histories and
exact heat-decaying flows. The complete evolution retains a pressure
square and has an explicit original-data payment for its reference terms.
On the actual periodic cyclic family, the remaining local signed density
is initially negative near the vortex center at every finite amplitude,
while the stock itself initially grows. This is a local analytic result
with exact symbolic checks, not a bound on the whole spatial integral or
later returns. The complete signed history payment remains open; no new
Lean declarations or positive critical power gain are claimed.

The [unequal-parent first-return calculation](labs/README.md#complete-first-return-price-for-unequal-cyclic-parents)
extends that test to arbitrary strengths of all three original parents.
An exact spatial identity pays their leading joint pressure return at a
uniform fraction `20/33` of its observed pressure square. A finite actual
positive-viscosity example has a complete spatial bill between `503/1000`
and `511/1000` of the retained dissipation at first activation. Thus a
free half-price estimate fails there, while a two-thirds price survives
on a short actual interval. This leaves the finite original allowance in
the full history target available. The three-mode family is not invariant:
new velocity and pressure modes must be priced at subsequent returns.
These are analytic results with exact algebraic enclosures, not new Lean
proofs or an arbitrary-data payment.

The [unequal-scale pressure test](labs/README.md#unequal-scales-and-failure-of-a-free-pressure-price)
shows that the fraction does not extend uniformly to different parent
frequencies. The family `(sin y,k^(-1)sin(kz),(127/16)sin x)` has uniformly
bounded energy and first derivatives, yet its leading pressure ratio
exceeds one for every integer `k>=4`. For `k=4`, positive viscosity and
the default original regularizer `delta=T0^(-2)`, exact rational bounds
put the **complete** initial bill between `4.23` and `4.24` times the
retained dissipation. Actual local NS and Taylor continuity transfer this
to a short unforced interval. Thus every free fraction below one fails
for some admissible data. A nonzero allowance from the full original
datum remains possible; higher initial derivatives grow across this
family. Neither unbounded renewal nor a reached state of the preceding
equal-frequency history is established.

The [prepared-parent payment](labs/README.md#original-data-payment-for-the-prepared-pressure-response)
now pays a specified part of the pressure and direction response on every
actual prefix, at arbitrary amplitude. Its bank uses original Fourier
moments and the remaining actual kinetic energy; its discount is fixed
from the original data. The estimate includes transport of the linear
pressure response by the original heat flow. In the preceding finite
counterexample it pays the entire viscosity-independent first bill,
leaving a strictly negative initial remainder. This is an analytic
component payment, not a payment of complete renewal: nonlinear pressure
feedback, active transport and mixed diffusion remain explicit and
unpaid. No new Lean declarations or critical power gain are claimed.

An [actual nonlinear-transport test](labs/README.md#nonlinear-transport-and-the-remaining-original-allowance)
rules out paying that remainder from retained dissipation alone. With
viscosity and horizon both one, genuinely three-dimensional data
`(A sin y,A sin z,sin x)` have a positive limiting integrated bill on
short actual prefixes while the retained dissipation tends to zero.
The known bank release, a finite original allowance and a different
regularizer remain available. The defect originates in relative-direction
compression in a pressure-free limit. A comparison transported by the
actual fluid has no pressure-generated component in that limit, using
the existing covector machinery; its pressure and mixed-diffusion history
remain unpaid. An analytic continuation reduction below needs only a
critical time integral of
projected gradient energy. No such arbitrary-data bound is asserted.

A [bounded passive multiplier](labs/README.md#a-bounded-passive-multiplier-and-the-sign-of-generated-pressure)
now removes an unknown passive-gradient constant from an all-prefix joint
estimate. Its weight is bounded in ordinary coordinates by the original
velocity amplitude. A fifth-power cost of the pressure-generated gradient
remains unpaid, with no new critical power gain. An actual fully
three-dimensional phase pair gives opposite self-return signs even though
its initial gradient size is identical. The positive phase also amplifies
the physical stochastic pressure reward after diffusion is included.
Thus automatic depletion of that channel cannot replace a signed history
estimate. A fixed original-pressure comparison pays its prepared first
activation on every prefix with an explicit original allowance; the
remaining signed stochastic pressure history is still open.

An [actual record-maximum adversary](labs/README.md#generated-pressure-at-an-actual-running-maximum)
now reaches reinforcing pressure after an exactly zero original pressure.
The observation is a running global vorticity maximum, rather than a
selected smaller peak. The logarithm of its physical stochastic pressure
multiplier starts negative from diffusion and later becomes positive on
the same unforced viscosity-one history. A signed nonlocal parent phase explains the
reversal. This defeats automatic local depletion at a new record; it
leaves a larger full-datum threshold and finite original history payment
available. The PDE and stochastic transfer are analytic, not new Lean
certification or an infinite-renewal construction.

A positive joint law survives this scalar counter: for every smooth odd
cyclic-shear profile, the first generated pressure depletes the full
stretching-vector energy over the entire torus. Pressure-induced turning
compensates the adverse parallel curvature. Its extension through changing
profiles and later pressure returns remains open.

The [complete first-return calculation](labs/README.md#complete-first-directional-return-and-a-replenished-complementary-stock)
also controls the first curvature of the entire directional energy.
Actual viscosity-one histories can lower that energy while increasing
enstrophy and its nonnegative complementary gradient stock. The complement
initially decreases, then refills beyond its original value. Pressure
redistributes energy between these observations; its full later recharge
still needs an original-data estimate.

The [coercive vorticity forecast](labs/README.md#coercive-vorticity-forecast-and-eliminated-gradient-feedback)
retains both `omega+(H-t)Bomega` and `(H-t)Bomega`. Their joint square
controls enstrophy directly and supplies an additional nonnegative
stretching cost. The original heat contributions have a finite payment
on every prefix. For arbitrary smooth cyclic profiles, including mixed
phases, the complete initial rate and first generated pressure contribution
are depleting. An actual viscosity-one example shows why projecting away
the gradient part of stretching must retain its internal feedback. These
analytic results and exact checks leave the full generated-history
allowance open; they are not new Lean certification or an all-time sign law.

The [mixed-diffusion test](labs/README.md#diffusion-can-increase-the-physical-stretching-observation)
reuses the existing curl--strain cancellation to remove one global term.
The remaining viscous correlation can increase squared stretching even
while energy and enstrophy decrease. A uniform family rules out absorbing
that correlation into a universal multiple of the proposed stretching
gradient cost. A fixed viscosity-one, horizon-one datum also increases
the raw forecast above its initial value. Its prepared burst is covered
by the original-heat payment; the full generated-history bound remains open.

The [released-parent test](labs/README.md#generated-forecast-work-after-the-original-parents-cool)
then follows an actual high-frequency release to a three-dimensional
descendant. After the original heat field has cooled, pressure drives
positive forecast expenditure and enstrophy growth. This refutes a
pointwise nonpositive-expenditure rule with the heat credits retained.
It does not refute an integrated original allowance. Retaining the older
original-energy credit pays this particular late test. A separate
[long-horizon test](labs/README.md#long-horizon-forecasts-can-overcharge-a-decaying-descendant)
refutes that pointwise price on reached weak descendants, with the full
original credit retained. The physical enstrophy decreases there: the
growth comes from overlap in the nonlinear forecast, magnified by its
long prediction time. No integrated original allowance is refuted.

A fixed original prediction age removes this particular artifact. Its
complete physical equation includes a continuous renewal fee `R/theta`;
that fee cannot be omitted when replacing the remaining-horizon clock.
The resulting original-data continuation cap was conditional on a
pointwise pressure and mixed-diffusion price. The
[concentration test](labs/README.md#concentrated-descendants-defeat-a-fixed-prediction-age)
refutes that price on actual whole-space prefixes, even with viscosity,
horizon, original enstrophy and age all fixed to one. The kinetic energy
and enstrophy decrease; the nonlinear forecast grows through diffusion.
The integrated allowance remains open. The next target charges actual
signed enstrophy production, with the original resources retained, rather
than requiring monotonicity of these forecasts. Its dynamic payment and
the arbitrary-data continuation bound remain open.

The [critical pressure-noise test](labs/README.md#critical-window-noise-can-preserve-a-coherent-pressure-input)
uses actual unforced whole-space histories with increasing enstrophy and
unit original kinetic energy. On a critical interval, stochastic sampling
preserves a signed pressure input of order the initial vorticity maximum.
The Brownian correction has the smaller nine-tenths power; it does not
suppress the leading input. Full pressure, transported directions and
the fixed endpoint are retained. This prepared pulse remains paid by
the original enstrophy credit and does not refute a full-data or renewed-only
allowance. A gain for repeated renewal needs additional history information.

The [sparse-shell absorption audit](labs/README.md#sparse-shell-discounts-must-retain-cutoff-multiplicity)
tests an external proposed arbitrary-data bound before importing it.
Its scale sum loses cutoff multiplicities; an exact unbounded lower bound
and smooth solenoidal data contradict the stated uniform estimate.
Retaining the missing price cancels the proposed norm discount. The local
PDE transfer is analytic; no new continuation theorem or physical renewal
payment follows from this audit.

The [symmetric record test](labs/README.md#actual-growing-records-can-have-zero-local-angular-cost)
gives actual unforced periodic histories with both increasing total
enstrophy and a growing global vorticity record. At every maximizing
material point, turning, the direction-gradient loss and tangential
pressure vanish throughout a positive interval. The stretching rate
falls on the same interval, retaining actual scalar self-depletion.
Thus a peak-local
angular clock alone cannot pay the record gain above the initial maximum.
The retained original enstrophy credit pays this finite burst; a larger
full-datum threshold and nonlocal history control remain open.

The [pressure-reactivation construction](labs/README.md#pressure-can-reactivate-stretching-at-the-same-global-record)
follows one actual unforced whole-space history beyond an initial decline:
its scalar stretching rate turns upward and exceeds its original value,
while the same global vorticity maximum grows and keeps its direction.
An opposite hidden circulation has the same entire initial pressure,
local velocity and quadratic resource totals, but the opposite scalar
curvature. Thus initial depletion need not persist without local turning.
The analytic construction retains internally generated pressure; it
supplies one finite event, not an arbitrary-history payment or an
unbounded renewal sequence.

The [nonlinear-reference audit](labs/README.md#a-regular-nonlinear-reference-leaves-a-growing-self-stretching-remainder)
tests [Miller's globally regular strain--vorticity model](https://arxiv.org/html/2407.02691v2)
as an original-data reference. The mixed terms have finite original
payments, as in the existing reference calculation. However, the actual
NS difference from this model generates positive self-stretching that
diffusion alone need not pay. The absolute estimate still needs a critical
time norm beyond the kinetic-energy allowance. Changing to this regular
reference supplies no new critical gain; its regularity is not transferred
to the full fluid.

The [strain-shape source payment](labs/README.md#complete-strain-shape-source-payment-from-the-original-data)
gives a positive all-prefix component result on both domains. Classical
pressure cancellation and a convex strain entropy pay the complete
absolute source of a smooth tensor-shape observable, including its
nonconvex diffusion term, from one finite original-data account. An
actual unforced periodic family increases this shape defect while both
energy and enstrophy fall. The account pays the change; it does not
control concentrated critical maxima. Its scaling explicitly excludes
a universal linear BKM price from this bulk account alone. These are
analytic estimates with exact source checks, not new Lean certification
or an arbitrary-data continuation bound.

The [critical-pressure observer audit](labs/README.md#critical-pressure-observers-do-not-automatically-gain-a-frequency-power)
then tests whether strain compatibility supplies the missing power.
An unbounded frequency family retains a nonzero response after the
critical weight is applied: that weight carries the same rapid geometry.
Two actual planar NS data with identical quadratic Sobolev resources
have opposite initial rates of critical strain entropy at sufficiently
large finite amplitude, including viscosity. Vorticity stretching is
zero and its full history has an original maximum-principle payment.
This rejects automatic smoothing of that observer and distinguishes
its geometric bill from dangerous renewal. It supplies no arbitrary-data
critical estimate; all new physical arguments remain analytic.

The [critical heat-direction action](labs/README.md#a-critical-heat-direction-action-and-its-unpaid-nonlinear-return)
is a more direct candidate. It has a finite original-data value and a
zero-safe, critically scaled directional cost whose time integral
controls enstrophy. Its exact physical balance retains an explicit
signed nonlinear recharge. The coupled cyclic
datum consumes this reserve while enstrophy grows; a triangular datum
can increase both quantities, with its entire history independently
paid by the decaying parent. This rules out automatic monotonicity.
The general original-data recharge bound remains open, and no new
Lean continuation theorem or arbitrary-data regularity is claimed.

The [joint heat-return calculation](labs/README.md#the-critical-heat-return-retains-joint-geometric-and-covariance-work)
pays the complete nonlinear return at heat ages above any fixed positive
cutoff from the original energy, on arbitrary smooth unforced flows in
both domains. The fine return remains unpaid. A raw angular amplification
term cancels, but resolved strain gradients and the exact Gaussian
covariance remain. An actual coupled datum has positive covariance
production of the directional cost at one heat age while its enstrophy
grows with positive viscosity; covariance positivity gives no free sign.
The estimates are analytic, with exact source and scalar checks.

The [first-feedback test](labs/README.md#an-actual-coupled-history-can-drain-and-then-recharge-the-fine-reserve)
constructs an actual coupled periodic history whose complete and fine
stocks first drain and then recharge. Its vorticity passes its original
maximum while turning, and its enstrophy exceeds its original value.
Canonical pressure removes a raw feedback branch, but the remaining
parents still activate the fine return. The result rejects an invariant
depletion shortcut; it does not pay repeated renewal. The interval
argument is analytic, with exact finite-threshold feedback bounds.

The [two heat-moment estimate](labs/README.md#two-heat-moments-pay-the-coarse-signed-return)
strengthens the original action bound to `V0^3<=E0 Z0/(2nu^3)` and pays
the complete coarse signed return from original energy on both domains.
It retains cancellations and improves the cutoff dependence of the earlier
absolute price. The fine limit still diverges. An exact triangular
counterexample rejects one universal conversion of paid angular entropy
into fine return; a threshold above the initial vorticity maximum and a
full-datum allowance remain possible. These new estimates are analytic,
with exact algebraic checks, rather than new Lean certification.

The [compatible-geometry calculation](labs/README.md#compatible-geometry-and-a-cubic-vorticity-observer)
gives a favorable viscous law for a cubic vorticity--strain observer under
explicit constraints on the true velocity gradient and its first spatial
derivatives. The full physical law retains pressure and shape defects.
An actual coupled periodic example exceeds both its original vorticity
maximum and original cubic maximum as internal pressure leaves that
geometry. This refutes automatic invariance, while preserving the open
task of paying complete signed histories. The new identities and interval
arguments are analytic, with exact source and compatibility checks.

The [symmetry-preserved observation](labs/README.md#pressure-amplification-at-a-symmetry-preserved-observation)
shows that internal pressure can amplify even while the core's direction,
strain shape and first spatial derivatives remain exactly preserved.
One actual periodic example raises its current global cubic maximum;
another has increasing stretching and reinforcing pressure feedback.
The complete quadratic parent interaction reverses the latter feedback's
sign compared with omitting it. These are finite analytic NS episodes,
with exact source checks; no indefinite renewal or full history price is
proved. Payment solely from local geometric change is insufficient.

The [global reserve balance](labs/README.md#a-global-reserve-and-the-fine-source-that-remains-unpaid)
combines the heat-direction action with the paid vorticity entropy and
kinetic energy. Its nonnegative initial reserve is finite from original
data. The remaining candidate inequality must pay the complete signed
fine return at a threshold fixed from those data; that inequality is
open. An exact periodic example shows why the covariance cannot be
dropped: smoothing an actual NS history and evolving the smoothed datum
give opposite initial changes of the same geometric cost, with positive
viscosity and a threshold above all original vorticity. This is an
analytic operator comparison with exact spatial enclosures, not a new
Lean theorem or a payment of the complete fine history.

The [complete heat-source estimate](labs/README.md#complete-heat-source-price-at-a-supplied-field)
now bounds the full absolute return over every heat age, including zero,
by `C_D E^(1/3) Omega Pal/(nu b^(4/3))`. It retains material transport and
the actual covariance on both domains. The
[saturated-metric refinement](labs/README.md#a-saturated-price-for-the-complete-geometric-source)
improves the bound, when `Omega>=b`, to
`C_D E^(1/3)Omega^(2/3)Pal/(nu b)`. Its paid-entropy conversion grows like
`r^(11/3)`, with `r=Omega/b`, instead of the earlier `r^4` upper loss.
The remaining factor is uncontrolled along arbitrary histories and is
not a proved necessary price. These current-field estimates are analytic
with exact scalar checks; they do not close the original-data history bound.

The [score-based source estimate](labs/README.md#sharp-threshold-power-for-the-complete-absolute-source)
gives a complementary periodic bound
`C_D[U^(7/3)+b^(-1/3)U^(8/3)]/nu`, with the current `U=||u||H4`.
The threshold power `1/3` is sharp for this all-field absolute estimate:
actual high-frequency parents generate a slow source that survives their
heat decay. A compact smooth-data family attains that power even inside
the fine window. Its thresholds lie below its original vorticity maxima,
so this test does not refute an original-threshold history allowance.
The analytic estimate retains full pressure and every source mode; it
neither pays the current H4 norm nor establishes a signed history bound.

The [fixed-output estimate](labs/README.md#fixed-output-return-and-an-original-coefficient-horizon-reserve)
controls the entire low-band source component on both R3 and T3 by
`C_D[E0^(7/6)+b^(-1/3)E0^(4/3)(1+log(1+(log2)Z/E0))]/nu`.
Its constants use original energy and threshold; current enstrophy enters
only logarithmically. A weighted score identity avoids an extra whole-space
L1-vorticity assumption. An original-coefficient horizon discount absorbs
this component into the existing geometric reserve, including all regenerated
parents. The high-output signed return remains unpaid and retains the full
NS source on invariant high-frequency subspaces. These estimates are analytic,
with exact source and scalar checks; they supply no general critical gain.

The [small-stock renewal test](labs/README.md#small-geometric-stock-and-linear-parent-renewal)
rejects a free vanishing relative source price. A compact family of actual
3D periodic flows has the same original energy, enstrophy, viscosity and
valid threshold, with geometric stock tending to zero. Its complete signed
high-output return exceeds the geometric expenditure on a common local
interval. The stock grows while total enstrophy decreases, entirely below
the original threshold. This does not refute small-stock regularity by
another argument or any finite full-datum history allowance; it identifies
prepared linear parent response that this stock still charges. The source,
finite-threshold estimates and local PDE transfer are analytic, with exact
checks and no new Lean declarations.

The [active angular action](labs/README.md#above-original-threshold-angular-action-and-actual-birth-work)
now charges geometry only above the fixed original vorticity threshold,
while retaining an enstrophy continuation estimate on both domains. Its
initial heat stock is zero. One original entropy allowance pays every
visit to the range below twice that threshold, including repeated visits
with coupled parents; fixed-output logarithmic absorption also survives.
The large-record high-output signed history remains unpaid. An actual
coupled periodic flow shows why the threshold-birth derivative cannot be
discarded: the active stock grows immediately above its original maximum,
with signed return divided by expenditure tending to a positive constant.
This refutes a vanishing relative source gain even for one fixed datum,
while its finite first burst is covered by the original allowance. The
new estimates and PDE limits are analytic with exact checks, not new Lean
declarations or a proof of arbitrary-data regularity.

The [material-return test](labs/README.md#opposing-material-returns-after-large-amplification)
now reaches arbitrarily large finite amplification ratios in actual
periodic unforced3D histories with valid original thresholds. Over one
heat subinterval, the nonlinear material-birth contribution is negative
while the complete joint return is positive. A Gaussian thin-layer
calculation gives strict sign margins, transferred to positive viscosity
and reciprocal3D perturbations by finite-time stability. The argument
is analytic with exact coefficient and pressure checks, not Lean-certified.
The perturbation may be very small and the original resources grow across
the family. No whole-fine or arbitrary-history payment follows; favorable
birth work alone cannot replace control of the remaining angular response.

The [complete-return test](labs/README.md#complete-large-record-return-after-integrating-all-heat-ages)
now retains the whole active heat integral. Validated endpoint bounds show
its stock increases while the reference flow stays above twice its original
vorticity maximum. Finite-prefix stability and a covering transfer this to
a positive complete remaining return in actual periodic unforced viscous
histories, with the growing source boundaries retained. Every free universal
fraction of angular expenditure fails on original prefixes in this family.
A finite allowance
from the full initial datum remains possible and is already known for the
triangular class. The endpoint enclosure and PDE transfer are not new Lean
proofs; arbitrary interacting-parent payment remains open.

The [label-entropy test](labs/README.md#clebsch-entropy-and-the-cost-of-joint-reconstruction)
examines an explicit alternative reserve. Six exact Clebsch pairs can
represent the same fluid while their scalar entropy tends to zero, even
with positive unit-mass labels. The previous actual positive-renewal
history therefore defeats a representation-independent scalar-entropy
price. Half a derivative per label prevents this collapse in a weak
reconstruction norm. Its joint stochastic evolution still has an unpaid
transport commutator and charges harmless heat-shear distortion. These
analytic results have exact Fourier checks, no new Lean declarations and
no arbitrary-data continuation estimate.

The [material-information calculation](labs/README.md#material-information-and-the-signed-cost-of-a-moving-metric)
reuses the inverse-frame law with one original isotropic variance. Its
nonnegative information reserve pays a complete metric-dependent derivative
on every smooth prefix. The physical angular derivative also contains a
moving-metric connection. At an observed patch of amplified histories,
the two squared components have sixth-order leading terms in the reference
parameter, while their signed sum is only quadratic. Separate absolute prices
lose this cancellation. A scalar bound on the whole moment tensor would
already imply BKM; neither that bound nor a general signed connection
payment is established. The new calculations remain analytic with exact checks.

The [nearly parallel source payment](labs/README.md#paying-nearly-parallel-input-interactions-at-every-visit)
removes a geometric family from the remaining source on both domains.
For same-band input frequencies of size `N`, directions within a fixed
small multiple of `N^(-6/7)` have a complete absolute return paid by one
original-energy bank. Incompressibility supplies an angular null factor;
anisotropic Fourier localization supplies the remaining power gain.
The observer stays the full actual vorticity, so no invariant cone or
small flow is assumed. Wider angles, opposite directions and cross-band
interactions remain. This is an analytic component estimate with exact
checks, not an arbitrary-data continuation bound or new Lean theorem.

The [signed curl-frequency payment](labs/README.md#paying-nearby-signed-curl-frequencies-at-nonparallel-angles)
adds a source family at arbitrary input angles. Same-helicity parents in
a fixed-width squared-frequency bin have a complete high-output return
paid by one original energy/horizon bank. The cancellation uses both
input orders and survives the complete value and birth terms. An exact
three-dimensional viscous initial jet also generates the opposite
helicity and feedback into its original parents. Neither the sign nor
the bin is assumed invariant. Mixed signs, separated frequencies and
the remaining output branches retain their full physical source; their
arbitrary-data history price remains open. No new Lean result is claimed.

The [complete quintic estimate](labs/README.md#the-complete-quintic-return-without-a-second-derivative-norm)
sharpens the separate critical heat-resolvent route across all frequencies.
Its full fifth-order return is bounded by `C sqrt(M) Z^2`, with critical
mass `M=||Lambda^(1/2)u||2^2` and enstrophy `Z=||curlu||2^2`.
No additional second-derivative norm or frequency sector is needed for
that bound. The complete coercive reserve still requires an original-data
price for `integral Z^2`, or a smaller signed history estimate. The bound
also survives the standard averaging filter, so it is not the missing
geometric gain. It is analytic with exact checks; the angular reserve
and its unpaid complement remain distinct and unchanged.

The [threshold-sensitivity payment](labs/README.md#uniform-threshold-sensitivity-and-original-reference-induction)
bounds `-b partial_b Vact` by `480(E Z)^(1/3)/nu`, uniformly in the
fixed positive threshold on both domains. Its nonnegative Bellman value
uses actual squared-energy loss. On the fully coupled cyclic flow, the
first return after subtracting the original reference induction is strictly
depleting over a short actual interval at every finite amplitude above
the activation threshold. All generated pressure and modes are retained;
the sign is not asserted invariant.

The [complete mixed-parent estimate](labs/README.md#complete-mixed-parent-payment-for-angular-action)
now pays both orientations of interaction with a parent whose first two
spatial derivatives have original bounds, including their complete heat
commutator. Its remaining source price has powers `Z^(2/3)` and `Z^(5/6)`,
so one original energy/horizon bank pays every visit. A fixed input band
supplies those derivative bounds even for repeatedly generated parents.
All source outputs and the common full-vorticity observer are retained.
The input-boundary constant grows as `K^(7/2)`; it gives no uniform
all-scale limit.

The [growing-input payment](labs/README.md#paying-a-growing-input-band-from-the-original-energy)
now extends the paid source to an unbounded frequency range. At heat age
`rho`, use the complete current input ball of radius
`k0((log2)/rho)^(1/26)`. Summing actual dyadic masses gives a price
`cg sqrt(E) Z^(2/3)/nu + cv E^(1/3)Z/(nu b^(1/3))`, paid by one
nonnegative remaining-energy bank. It covers every coupled-parent history
in that range on both domains, with changing geometry and all shared
phases retained. The cutoff changes only the source decomposition; the
full-vorticity observer is unchanged. These are analytic estimates with
exact source, exponent and bank checks, not new Lean certification.

The [growing-output payment](labs/README.md#paying-growing-output-returns-of-the-high-input-source)
extends the earlier fixed-output logarithmic allowance. The remaining
high inputs are projections of the same current fluid. Retaining their
nested spectral tail pays all returns into the smooth output band with
scale `((log2)/rho)^(5/52)`, using one additional remaining-energy bank.
Replacing those related tails by independent energy caps would give a
divergent heat integral.

Together with the original moderate-amplification bank, this leaves an
**undiscounted signed return with both inputs above the growing input
boundary and output above the growing output boundary, at large
amplification**. That history bound is still open. The stated energy
estimates do not reach the natural heat-frequency scale; a covering test
retains full nonlinear NS over the main rescaled window. No arbitrary-data
critical gain or proof of regularity follows. The new component payments
are analytic with exact checks, not new Lean certification.

The [curved-record calibration](labs/README.md#actual-record-doublings-and-a-curved-direction-reserve)
uses a smooth Euler growth theorem from a preprint and full viscous stability
to obtain any prescribed finite number of genuine vorticity record
doublings in actual unforced R3 histories. Initial energy, physical
viscosity and horizon can be fixed while the kinetic energy spent tends
to zero across the concentrated data. Their sufficient angular cost on
large-amplification visits can nevertheless diverge. A classical
relative-vorticity resource pays that cost in the no-swirl class; its
initial value grows across the family. Swirl reintroduces an explicit
internal source and additional angular components. This analytic
calibration rules out a uniform energy toll per record, not the full-datum
signed-history target or regularity. It asserts no infinite sequence for
one datum, and adds no Lean certificate.

The [viscous-loop test](labs/README.md#viscous-loop-compatibility-and-stochastic-circulation)
identifies a limitation of deterministic transport repairs. Smooth compact
unforced NS data have a closed vortex line with nonzero viscous period,
obstructing a single smooth flux-preserving velocity over its spanning
disk. A matched pair has equal initial energy and canonical pressure and
the same loop velocity and first derivatives, but opposite circulation
changes. A second pair agrees on an entire initial neighborhood yet has
opposite later circulation from viscous transport of hidden swirl.
The stochastic Kelvin representation retains the required loop history;
its identification alone supplies no arbitrary-data geometric payment.
The constructions are analytic with exact core checks, not new Lean
certificates or a refutation of the signed angular-history target.

The [stochastic action index](labs/README.md#fixed-noise-action-descent-and-the-limits-of-minimizing-bridge-identification)
gives an actual positive-viscosity test of the stronger optimizer claim.
A label relabelling preserves the Brownian covariance, incompressibility,
random endpoints and endpoint drifts, yet lowers the associated sampling
action. A small three-dimensional perturbation preserves the strict gap.
Each of five shorter windows can satisfy the published pressure-controlled
minimum theorem while the whole history is not minimizing: the global
competitor changes the intermediate seam configurations. The competitors
are auxiliary sampling controls, not alternative NS solutions. This rejects
automatic global minimizing-bridge identification; Bellman bounds on actual
compatible NS histories remain possible. The argument is analytic with
exact matrix checks, not a new Lean proof or arbitrary-data reserve.

The [second-return calculation](labs/README.md#second-return-branching-and-cancellation-by-shared-parents)
gives a sharp, phase-uniform branching law for three orthogonal Fourier
parents, at every frequency and amplitude. Their first nonlinear source
forces additional outputs on the next return. Equal-strength cyclic
parents attain the bound. Adding shared third harmonics cancels those
specific outputs exactly in a fully coupled 3D datum, while other outputs
remain. Thus independent branch counts cannot supply the missing payment.
The full pressure and actual local viscous equation are retained; this
is an analytic source law and counterexample, not an arbitrary-history
bound or new Lean certification.

The [profile-parent calculation](labs/README.md#shared-profiles-force-transverse-acceleration-unequal-scales-defeat-a-universal-price)
extends the source mechanism to every shared smooth cyclic profile, using
a published double-well interpolation inequality. It retains complete
pressure and an actual viscous second-jet observation rather than selecting
one output shell. Different parent profiles and widely separated scales
defeat any universal extension, despite comparable parent energies.
This distinguishes transport of a fast pattern from a quantitative price
for dangerous stretching. No arbitrary-history payment is obtained.

The [generated-covariance test](labs/README.md#actual-parent-creation-can-reinforce-the-complete-fine-return)
rules out a free signed cancellation at the first parent return. A single
initial heat shell has zero covariance force at every heat age, but actual
NS evolution generates a positive covariance contribution over the entire
fine window. The same history passes its original vorticity maximum and
recharges its geometric stock while kinetic energy decreases. Initial and
generated pressure are retained. The result is an analytic finite episode
with exact rational enclosures; it refutes no finite full-datum allowance
and does not supply the missing arbitrary-history estimate.

The [stochastic shear payment](labs/README.md#uniform-complete-fine-payment-for-a-stochastic-shear)
pays that same signed fine-history price on the actual periodic family
`u0=A(sin y,0,sin x)`, for every finite amplitude, positive viscosity and
solution prefix. The original threshold is `b=||curl u0||_infinity`, and
one domain constant works even as the relative vorticity amplification
becomes arbitrarily large across the family. The stochastic formula and
the retained spatial oscillation fund an entropy account without resetting
credit. Its later-tail bound relies on the autonomous shear; reciprocal
parent feedback is outside the proof. The result is analytic with exact
scalar checks, not new Lean certification or arbitrary-data regularity.

The [opposed-layer test](labs/README.md#opposite-intense-layers-and-coherent-vortex-axes)
uses that actual viscous history to distinguish signed direction from
axis alignment. Clipped signed-direction logarithmic mean oscillation can
grow without a Reynolds-independent cap from the normalized initial geometry,
while the intense vorticity axes become increasingly aligned. A spatial
Lipschitz bound for their cross product holds on a specified strong set at
one time. This neither establishes a time-uniform continuation hypothesis
nor controls the complete fine return. The calculation retains true curl,
original thresholds and generated modes; its PDE analysis remains analytic.

The [critical direction-defect construction](labs/README.md#zero-flux-critical-direction-defects-in-actual-unforced-flow)
gives smooth finite-energy data whose vorticity directions cover the whole
sphere on every retained critical annulus. Zero flux and incompressibility
are compatible with this geometry. It persists on an actual unforced NS
interval fixed by original norms, with reciprocal meridional/swirl work,
axis rotation and local amplification. The structure is prepared in the
datum; its higher norms grow as the inner cutoff shrinks. A payment for
its subsequent renewal remains open. The construction and PDE transfer
are analytic, with exact checks and no new Lean declarations.

The [joint triad history test](labs/README.md#shared-triad-phase-and-an-infinite-absolute-history-sum)
shows why a stronger positive-history bound is unavailable. For one smooth
periodic datum, the sum of magnitudes of all frequency-resolved Duhamel
trees diverges at a finite time, even after local Leray projection and
sibling symmetrization. The actual unforced planar solution stays regular
and has zero directional cost. A small genuinely three-dimensional
perturbation preserves the absolute-tree obstruction while remaining
regular through that time. The triad's three transfers share one phase;
independent magnitude bounds allow incompatible simultaneous gains.
This rejects the specified ungrouped majorant, while the signed JF3
estimate and a reserve for actual compatible fluid histories remain open.
The PDE and infinite-history arguments are analytic with exact scalar and
Fourier checks; no new Lean theorem is claimed.

The [geometric heat-stock rigidity test](labs/README.md#zero-heat-direction-stock-and-the-limits-of-approximate-rigidity)
identifies its exact zero set. On the mean-free torus it consists of flows
with globally collinear vorticity; on R3 finite energy leaves only the zero
field. Actual unforced NS preserves this zero set. Small stock has a more
limited meaning: explicit data with identical energy, enstrophy and original
threshold have stock tending to zero while their vorticity stays a fixed
L2 distance from every globally collinear field. Their fine structure has
a short diffusive lifetime. Thus exact rigidity does not supply a uniform
instantaneous L2 coherence estimate. The analysis retains true curl and
the pressure of genuinely 3D perturbations; it does not pay the general
signed fine-history return. These arguments remain analytic, with exact
algebraic checks and no new Lean declarations.

The [critical-velocity test](labs/README.md#small-heat-stock-and-a-large-critical-velocity-norm)
further separates small stock from instantaneous norm control. Actual
unforced heat shears have fixed energy, stock tending to zero and unbounded
global H1/2 velocity norm, while their complete BKM and stochastic-deformation
histories remain uniformly bounded. They stay a fixed absolute H1/2 distance
from the exact collinear zero set but approach a planar reference in L3.
A localized variant also prevents uniform global L3 closeness, while its
noncollinear part has a small bounded vector potential. The original
threshold and higher norms grow across both families; these tests do not
refute datum-dependent moduli or the signed-history target.

The [energy-clock Bellman calculation](labs/README.md#an-energy-clock-reserve-and-a-logarithmic-fine-price)
turns the coarse heat-boundary payment into a nonnegative reserve on actual
remaining energy and time. Its only unpaid defect is the complete signed
fine return. A fine price growing logarithmically with enstrophy would
still yield an original-data cap through Gronwall; a uniform entropy price
is stronger than necessary. The logarithmic physical inequality remains
open, and the concentrated-event deficit is still a power up to a logarithm.
This is an analytic budget improvement with exact scalar checks, not an
arbitrary-data estimate or a new Lean continuation theorem.

## Caloric forecast, latent feedback and the open history estimate

The current forecast retains the full current velocity as both initial
receiver and heat-evolved parent:
`a_s=exp(νsΔ)u`, `∂_s f=νΔf−Π(a_s·∇f)`, `f_0=u`.
Its reserve is `R_c=2ν∫₀∞||Λ^(3/2)f_s||₂² ds`.
This is a linear, time-dependent auxiliary evolution. It has the
all-amplitude coercivity `M≤2R_c+S_D⁶R_c²/ν²`, with
`M=||Λ^(1/2)u||₂²`, on both R3 and the mean-zero torus.
The [caloric-parent calculation](labs/caloric_parent_forecast.py) retains
the actual nonlinear source and pressure in its physical evolution.

The [initial-resource and feedback estimate](labs/caloric_feedback_price.py)
gives `R_c(u₀)²≤E₀Z₀+κ₀E₀²/ν`, where `E₀=||u₀||₂²`,
`Z₀=||∇u₀||₂²` and `S(u₀)≥−κ₀I`. This supplies a finite bound from the
full initial datum. The heat coefficient preserves that matrix bound;
the later physical NS strain is not assumed to preserve it.
For the complete active action `G_s=Π[(exp(νsΔ)N(u))·∇f_s]`,
`N(u)=−Π(u·∇u)`, its finite cost `A=∫||G_s||Ḣ⁻¹² ds` bounds the two
receiver-return terms by `2√2||u||∞√(EA)/ν^(3/2)`.
The direct signed term `−2∫⟨Λf_s,G_s⟩ ds` remains separate.
Regeneration of this cost along the physical future is still unpaid.

The [latent-feedback construction](labs/latent_feedback_regeneration.py)
shows why a zero initial active cost cannot be propagated homogeneously.
An actual unforced periodic flow starts with zero nonlinear source and
all its initial time derivatives zero, yet later develops positive active
cost. The proof includes the entire heat-spectrum remainder and an
explicit error bound transferring the calculation to actual NS.
An analytic amplitude argument gives arbitrarily large examples outside
a discrete exceptional set. These flows are planar and regular: their
vorticity stretching remains identically zero. Positive active cost alone
therefore does not identify dangerous stretching.

For the entire planar class, the complete **signed** renewal is paid at
every amplitude by one original allowance using energy, enstrophy and
the initial maximum vorticity. This reuses classical planar control,
whose global continuation is already in
[`FourierPlanarRegularity`](../mettapedia/Mettapedia/FluidDynamics/NavierStokes/StochasticLagrangian/FourierPlanarRegularity.lean).
The new forecast estimates, regeneration construction and planar payment
are analytic arguments with exact symbolic checks, not new Lean proofs.

The arbitrary-data target remains one finite original-data payment for
`J=R_c+M`. Its exact signed law is
`J′+3νL=I_c+(Y−ζ)/ν`, with `L=||Λ^(3/2)u||₂²`,
`Y=||Λ^(−1/2)N(u)||₂²` and `ζ=||Λ^(−1/2)u_t||₂²`.
All terms belong to the same actual unforced history. The negative
temporal action is retained. A bound uniform over every same-datum prefix
would supply the existing continuation consumers on both domains.
This payment is **open** for general reciprocal three-dimensional
interactions. The conditional geometric theorem below remains separate.

The [critical source-storage test](labs/smoothed_source_correction.py)
checks one proposed correction using `V=||Λ^(−3/2)N(u)||₂²`.
It cancels the positive `Y` term, but creates a nonlinear source-production
bill. At the same actual finite-amplitude three-dimensional datum where
`R_c+M` decreases, the corrected stock increases strongly. Its finite
allowance contract differs by a terminal source term; that term must
remain in the account. This correction has no automatic payment theorem.

The [scalar-correction obstruction](labs/caloric_scalar_correction_obstruction.py)
excludes universal monotonicity of `R_c+φ(M)` for every fixed differentiable
scalar function `φ`, including the smooth square-root correction. Two
actual unforced periodic initial states have the same critical moment
but require incompatible correction slopes. The argument retains full
pressure and uses exact parabolic replication of the existing complete
forecast certificate. It does not exclude datum-dependent or geometric
history allowances, and is not a new Lean-certified theorem.

A weaker **analytic** target is a uniform original-data bound on the
critical storage itself. Coercivity then bounds the strong spatial
`L³` norm. In the whole space, original local Sobolev control and
[Tao's quantitative endpoint theorem](https://arxiv.org/abs/1908.04958)
give a finite BKM bound from these constants. This route can use the
entire viscous allowance instead of proving a strict unused margin.
The periodic case requires its own local endpoint transfer; the
whole-space theorem cannot be applied to a periodic lift of infinite
`L³(R³)` norm. These endpoint adapters are not part of the current Lean
audit. The required original-data critical storage bound remains open.

The [geometric pressure reserve](labs/critical_geometric_pressure.py)
provides a direct alternative. For originally fixed positive `ε,δ`, set
`q=sqrt(ε²+|ω|²)−ε+|u|²/(2ν)` and integrate
`(q+δ)^(3/2)−δ^(3/2)`. This is finite from smooth initial data on both
domains and controls strong spatial `L³`. Its actual evolution retains
nonnegative strain and angular-diffusion costs, with one signed pressure
transfer left to pay. The construction builds on
[Qian's vorticity–energy estimate](https://doi.org/10.1016/j.crma.2008.11.007).

At any fixed original length, the entire heat-smoothed **full pressure**
work has an explicit finite-horizon allowance from original energy and
geometric mass. This includes contributions from fine velocity inputs.
The signed pressure remainder at smaller scales remains open; the
proved allowance is not uniform as the length tends to zero. An exact
actual unforced three-dimensional example also shows that pressure can
increase the critical reserve despite its full geometric costs. These
are analytic estimates and exact checks, not new Lean-certified results.

The [coarse-parent pressure estimate](labs/coarse_parent_pressure.py)
pays another entire class of interactions. With the original heat filter
`H_ell=exp(ell²Δ)`, write `U=H_ell u` and `v=u−U`. Incompressibility gives
`∇P(U,v)=−(I−Π)((v·∇)U)` for the full bilinear pressure: only the smoothed
parent is differentiated. The classical `L³` projection bound and original
energy therefore bound the mixed pressure work by `C₁R`, uniformly over
all fine frequencies and all actual solution prefixes. Together with the
coarse pressure and full smooth output, this gives
`R′+D≤C₀+C₁R+W[(I−H_ell)P(v,v)]`, where `C₀,C₁` depend only on the
original data, viscosity and fixed filter. No geometric dissipation has
been spent on these bounds.

The original fine-pressure heat forecast also has a finite allowance
from the full initial datum. After subtracting that forecast, the remaining
pressure memory starts at zero but has the actual source
`(I−H_ell)[P(v,N_v)+P(N_v,v)−2ν∑ⱼP(∂ⱼv,∂ⱼv)]`,
where `N_v=(I−H_ell)N(u)`, **not** `N(v)`. Its exact heat/adjoint pairing
retains shared phases and inherited memory. A finite original-data bound
on its signed work minus the available dissipation remains open; the
future-dependent adjoint is not itself such a bound.

The additive smooth part of the fine equation has uniform original-data
spatial analyticity bounds, but its other interaction terms still depend
on `v`. This does not automatically transfer a forced-fluid exclusion.
Parabolic concentration leaves the full original pressure-renewal problem
in the fine remainder and makes the coarse discount ineffective. Thus the
completed coarse-parent payment is a component, not an easier replacement
for the missing arbitrary-data estimate. The new results are analytic
estimates with exact Fourier checks, not newly Lean-certified theorems.

The [exact decaying-flow test](labs/beltrami_pressure_seed_price.py)
refutes one proposed price for that isolated pressure memory:
`∫exp(−C₁t)W[p_ren]≤R₀+∫exp(−C₁t)D`, with the stated parent coefficient.
The counterexamples are exact, globally regular, unforced periodic Beltrami
flows with three independent spatial directions. Viscosity, both original
regularizers and the filter length are all fixed at one. The full pressure
work is zero and the geometric reserve decreases, yet the isolated memory
can exceed this critical-size allowance. The argument retains the finite
cutoff and discount, and encloses the complete square-root integral by exact
algebraic Fourier arithmetic. It does not exclude a larger justified
full-datum allowance or regularity; the result is not newly Lean-certified.

The defect is concrete: heat evolution of the original pressure differs
from pressure formed after heat-evolving its two velocity parents. This
can count the viscous product commutator as fresh activity even when the
projected nonlinear velocity source is identically zero. A joint-parent
forecast removes that contribution:
`k=exp(νtΔ)v₀`, `g=v−k`,
`p_cal=(I−H_ell)P(k,k)`,
`p_N=(I−H_ell)[P(g,v)+P(k,g)]`.
These reconstruct the actual fine pressure exactly. Original `H³` data
pay the entire forecast, while `g_t=νΔg+(I−H_ell)N(u)` retains the actual
nonlinear history and both shared pressure positions. On the complete
Beltrami family, `g=p_N=0`. An arbitrary-data signed price for `p_N` remains
open. Periodic tests use the conserved original-mean frame, and composition
must carry both parent fields and inherited resources forward.

The [internal-transport test](labs/advected_parent_pressure_price.py)
shows that the analogous critical-size price for this joint heat forecast
also fails. A smooth mean-zero surrounding shear locally carries a
Beltrami pattern in opposite directions. The resulting actual unforced NS
prefix generates new modes, while its principal effect is transport.
Removing the global mean does not remove these local phase changes.

The construction uses one fluid with the same initial datum throughout.
An exact Fourier enclosure gives the signed transport coefficient; a full
shear residual, a box-independent Fourier error estimate and BKM continuation
transfer the reference to an actual NS prefix. The reference is not treated
as a forced physical solution or a mixture of independently chosen patches.
Finite cutoff, discount and positive original regularizers are retained.
These are analytic PDE arguments with exact supporting checks, not new Lean
proofs or numerical NS trajectories.

The joint-pressure reconstruction and its original-data forecast allowance
remain valid. What fails is the standalone `R₀` price for the untransported
memory. Larger justified full-datum allowances and datum-selected cutoffs
remain possible. A renewal cost must retain material phase information or
price the additional resource explicitly; nonlinear mode generation alone
does not identify dangerous amplification. The arbitrary-data signed
history estimate remains open.

A transport-aware linear reference has a positive original-data estimate.
It follows the actual coarse drift and strain, retaining the actual smooth
source. Its `H³` energy cancels pure transport and has an envelope fixed by
the original datum, viscosity, filter and horizon. That envelope pays its
whole reference-pressure contribution with a nonnegative remaining bank.
The exact remaining source is `N(v)`, retaining all fine parents. Its signed
history payment and the control of changing relative scales remain open;
no replacement `R₀` price is assumed.

The material reference also pays all mixed pressure terms, using only
its original gradient and spatial `L³` bounds. The [fine-pressure
calculation](labs/material_fine_pressure.py) leaves the single sector
`(I−H_ell)P(g,g)`, where `g=u−H_ell u−k` starts at zero. Its exact source
under the actual combined background `H_ell u+k` is `N(k)+N(g)`.
The first term can generate memory; zero initial memory does not remove it.

For the fixed Beltrami base at any finite amplitude and any bounded
finite trigonometric slow shear of mean zero, sufficient original scale
separation `L` gives an actual unforced history with Fourier `W₁` norm
`||g||≤C/L` and total fine pressure work at most `C/L²` over the
prescribed finite intrinsic horizon.
The filter genuinely separates the parent and micro scales and depends
on the original datum. This calibrates the transport mechanism in a
controlled class; strongly interacting parents remain unpaid.

A separate ten-mode phase test retains the full actual NS source.
Two initial fields have identical per-mode polarization covariance,
energy and Fourier Sobolev norms, yet produce opposite signs of the
regenerated-pressure work on actual short solution intervals. The signs
include the complete square-root remainder and positive regularizers.
Inter-mode phases matter. These are analytic results with exact checks,
not new Lean proofs. The full signed history bound, including both
source tensors and their future response, remains open.

The [first nonlinear return](labs/regenerated_parent_return.py) follows
those generated modes back into eight originally occupied modes. A
single phase change, preserving every per-mode polarization covariance,
turns a depleting return into a reinforcing one; initial fine-pressure
creation is positive in both flows. Their return channels have the same
negative kinetic work on the original modal component.

The calculation retains the full third NS/reference derivatives and both
pressure responses. Original norm bounds and a complete time remainder
give an explicitly bounded actual solution interval. This is an internal
feedback channel, rather than a periodic state or a closed mode evolution.
The whole physical critical reserve decreases throughout that same
interval in both examples. Positive work in one return channel therefore
does not establish net amplification. A global history estimate must
retain the compensating pressure and diffusion contributions. These are
analytic arguments with exact checks; the arbitrary-data payment remains
open and no new Lean theorem is claimed.

The [critical pressure-control calculation](labs/critical_pressure_control.py)
identifies an auxiliary killed density from the actual fluid and removes
only divergence-free pressure flux invisible to that density. Its intrinsic
critical action is gauge invariant and uses nonlinear mobility `sqrt(r)`.
The exact moment balance retains the geometric sink and the compensating
diffusion square. At every finite amplitude, the entire fixed coarse-pressure
action has an original-data allowance on every actual solution prefix.
The fine-pressure net history remains unpaid.

An exact decaying three-dimensional curl-eigenflow has positive intrinsic
pressure action but zero total pressure work. The complete action is paid
for this whole periodic class over all time; this does not cover general
interacting parents. A separate positive-viscosity control example is a
genuine finite-entropy Schrödinger bridge starting from uniform density,
yet has an unbounded critical moment. It is **not an NS history**. Ordinary
entropy control and instantaneous flux minimization therefore cannot
replace the missing physical critical-cost estimate or its temporal Bellman
obligations. These are analytic arguments and exact checks, not new Lean
proofs or an arbitrary-data regularity theorem.

The [directional pressure payment](labs/directional_pressure_payment.py)
retains a joint geometric observation `L=b·u−a`, with its reference chosen
from original data. The absolute value of its **signed pressure history**
has an allowance from original kinetic energy and a linear critical-reserve
cost on every actual prefix, on both domains. It includes the complete
pressure, including fine/fine input pairs. A bounded directional-energy
correction preserves nonnegativity and critical coercivity throughout
all compatible continuations.

An exact finite-amplitude three-dimensional test distinguishes this
correction from adding pressure action: the uncorrected reserve and
intrinsic pressure action both initially increase, while the joint
correction decreases. Uniform bounds retain the entire elliptic and
square-root remainders. The leading cancellation holds across the stated
coherent family, including a transverse mode invisible to the leading
pressure observations. Persistence of that geometry and payment of the
remaining pressure-receiver defect are **open**. These are analytic
arguments with exact checks, not a new Lean or arbitrary-data theorem.

The [moving vorticity-frame estimate](labs/moving_vorticity_frame.py)
identifies the directional observation with a regularized helicity component.
Its full nonlinear strain-turning work is bounded by a chosen fraction of
strain dissipation, a linear critical-reserve cost and original reference
terms, on every actual prefix without a smallness assumption. All director
normalization and diffusion terms remain.

An exact unforced two-frequency heat shear shows why the rest needs a
signed history account: its direction turns rapidly and the corrected
stock initially increases, while vorticity decays and stretching is zero.
The entire actual history has an original stock allowance and an explicit
BKM bound. This refutes automatic instantaneous diffusion absorption;
it does not refute finite history payment or construct a singularity.
The arbitrary-data critical pressure history remains **open**. These
analytic bounds and exact integral enclosures add no Lean certification
or arbitrary-data regularity theorem.

The [full component-pressure estimate](labs/component_pressure_payment.py)
now accounts for the moving frame's pressure and signed diffusion history
on every actual prefix, at every amplitude. With `L=b·u−a` and
`P_b=−∫L b·∇p`, weighted Hölder and the classical gradient projection give
`|2σP_b|≤ηD_S+(32σ²C_Q,D²ν²/η)R+(8σ²C_Q,D²√(2ν)/η)||a||₃³`.
All coefficients are fixed from the original reference and domain; no
director derivative or future strain bound is assumed. Together with the
strain estimate, this bounds the signed normalization/diffusion expenditure.
The entire correction also retains its exact endpoint account
`∫[−2σP_b+B_S+B_diff+B_a]=σ[E_L(0)−E_L(S)]≤σE_L(0)`.
These statements preserve shared stock at segment seams. They do not bound
positive variation or permit spending a dissipation fraction twice.

The continuation pressure has a quadratic receiver, so the same component
estimate cannot pay it. Keeping both positive regularizers, its whole-space
absolute bound instead contains
`C_*R^(1/3)(D_g+D_S)`, with
`C_*=3√6 C_Q,D S_D/(4√ν)`. The periodic mean has an additional original-data
lower-order allowance. The coefficient of dissipation is uncontrolled for
arbitrary data. The remaining task is the signed critical pressure history,
including the already isolated generated-parent fine/fine sector. A bounded
directional correction alone does not establish that payment. These are
analytic estimates with exact algebraic and full Fourier checks, not new
Lean-certified results.

The [geometric pressure-moderation test](labs/pressure_moderation_history.py)
reuses [Tran–Yu's pressure-moderator method](https://doi.org/10.1088/0951-7715/29/10/2990)
for the actual reserve density. Subtracting a function of `q` leaves its
integrated pressure work unchanged. An explicit moderator gives an
auxiliary reference drift bounded by `2ν|k|+√(νδ/2)` on every actual prefix,
with the nonlinear reference flux retained in the density equation.
Its residual pressure action vanishes on the entire periodic curl-eigenflow
class. Bounded reference drift alone does not pay the remaining control;
the representation retains the full unresolved NS pressure history.

The complete physical envelope includes both pressure parents and the
geometric derivative `K_k′(q)q_t`. At one fixed finite unforced datum, even
the best scalar interpolation of the moderator has increasing action
alongside an increasing critical reserve. Full elliptic and regularization
remainders certify this assertion. It refutes automatic monotonicity from
adding a nondecreasing action potential; positive bursts and finite signed
history allowances remain possible. Spatially varying moderators also
require a signed interface cost: dropping it predicts positive work on an
exact regular ABC flow whose physical pressure work is zero. The residual
action must be paid jointly with its compensating geometric square and
sinks. That original-data history estimate remains **open**. These are
analytic arguments with exact checks, not new Lean-certified results.

The [residual-pressure history analysis](labs/pressure_renewal_evolution.py)
derives the complete evolution of that control, including nonlinear
pressure production, its viscous product commutator and the moderator's
curvature. Slowing the density drift does not bound this remaining source.
For the entire known class of Euler-stationary Laplace eigenflows, the
gross residual action nevertheless has the all-time original price
`(3/(16ν))∫A_1≤25R₀/4`, uniformly across amplitudes, shells, viscosity
and positive regularizers. The class includes mixed-helicity cellular
examples with nonzero action; it has no projected nonlinear generation.

That universal gross price fails on genuinely interacting NS histories.
A finite positive-viscosity example has optimized gross action exceeding
`2^100 R₀`, while the signed net charge is at most `255R₀` over the same
explicitly proved interval. One common elliptic dual test covers every
scalar moderator choice; original Sobolev estimates control the entire
actual evolution on that interval. The negative square contains the same
control, so its cancellation is not independent physical energy. This
refutes a universal critical-size gross bank, including the optimized
version. A larger full-datum allowance remains possible. The interval
cannot be restarted to pay an arbitrary horizon from the original stock.
The general signed history estimate remains **open**. These are analytic
PDE arguments with exact checks, not new Lean certification or simulations.

The [flat-core pressure-history test](labs/flat_core_pressure_history.py)
constructs actual unforced periodic three-dimensional flows whose initially
flat core acquires a straining frame through its nonlocal parent pressure.
The two initial phases have identical entire geometric-density and pressure
fields and vanishing local velocity jets through order six. Their actual
pressure-history Hessians have opposite signs. Complete NS time jets at
two positive viscosities give opposite first local stretching signs, while
total kinetic energy decreases. An analytic family allows arbitrarily
many initially vanishing local derivatives.

This rules out a unique pressure-source evolution from just those scalar
observations, or homogeneous local finite-jet absorption of its Hessian.
The full velocity still identifies the source; a relational summary may
retain all compatible parent responses. The phases are translated actual
histories, so their global integrated critical reserves agree. This is a
local reconstruction obstruction and a concrete regeneration mechanism,
not a disproof of a full-original-datum allowance, an infinite renewal
construction or a singularity. The signed nonlocal pressure-history payment
remains **open**. These PDE arguments are analytic, with exact Fourier
checks; no new Lean declarations or axioms are introduced.

The [signed pressure-source bank](labs/signed_pressure_source_bank.py)
pays a further component on **every actual smooth prefix, at every
amplitude**. A fixed multiple of original kinetic energy pays the full
pressure's time-integrated half-derivative norm and its remaining norm in
a logarithmically weakened negative Sobolev space. Thus the signed
primitive of the entire canonical pressure source has an original bound,
with all parents and frequencies retained. Current pressure stock and
spent diffusion share the same energy bank.

This weak payment alone does not control continuation. The complete
critical pressure work has an identified material observer: it is an
expected future signed geometric cost along the actual viscous particle
paths. Its material variation and spatial regularity are the remaining
unpaid quantities. An exact translated ABC history shows why Eulerian
observer motion must be retained; uniform inertial motion cancels in the
material derivative. No coordinate effect is treated as physical renewed
stretching.

A sufficient original-data observer bound with a strict remaining
geometric-dissipation margin would give a nonendpoint `L^3_t L^9_x` bound
and then gradient-energy continuation on both domains. That observer bound
is **open**. The previous route from an `R`-only bound retains its endpoint
obligations. The pressure bank, stochastic identification and new consumer
assembly are analytic with exact checks, not new Lean-certified estimates
or an arbitrary-data regularity theorem.

The [material-observer deformation calculation](labs/material_observer_deformation.py)
derives the exact strain and fractional commutator in that observer's
evolution. Its stochastic spatial derivative retains the deformation
Jacobian and geometric source on the same particle path. An actual
zero-mean unforced three-dimensional history shows that this observer
deformation can exceed its diffusion, even with the full regularized
source and generated parents retained. Automatic damping of that term
is therefore unavailable. The counterexample is local and does not refute
a finite full-original-datum history allowance.

The exact joint pressure--observer pairing cancels their common transport
and diffusion. Its remaining material pressure source splits into a
Riesz commutator, pressure turning and a viscous tensor product. The last
term spends kinetic dissipation with a coefficient given by the observer
tensor; that coefficient and the complete signed history remain **open**
original-data obligations. The tensor reconstructs the mean-zero observer
through its trace; it is not a nonnegative reserve.

The established complete curl-eigenflow class calibrates the required
cancellation: its signed pressure work is zero on every prefix, while the
ABC geometric observer has a nonzero source. Separate norm bounds can
overcharge this motion. Subsequent estimates must retain the actual
pressure, observer, phases and continuation value together. These new
identities and local-history arguments are analytic, supported by exact
Fourier checks; no new Lean theorem or arbitrary-data payment is asserted.

The [complete pressure-return test](labs/material_pressure_return.py)
retains the evolving geometric receiver in the same actual history.
Although its material pressure-source contribution is negative, receiver
evolution produces a larger positive contribution. The complete first
and second returns of pressure work are positive. An entire-field
analytic enclosure retains both regularizers, positive viscosity and
newly generated parents; the actual critical reserve has positive first,
second and third time derivatives on a short interval.

This is a finite burst, compatible with payment from sufficiently large
original resources. It establishes neither indefinite renewal nor failure
of a full-datum allowance. In the exact backward-observer identity, the
time-zero endpoint contains future receiver evolution; a favorable source
sign does not bound that endpoint. The remaining estimate must pay both
together. These local PDE arguments are analytic with exact Fourier and
rational checks, not new Lean-certified or arbitrary-data results.

The [saturated tangent payment](labs/saturated_tangent_payment.py) supplies
an analytic bound at **every amplitude on every available actual prefix**.
It reuses the existing stock built from critical velocity and its actual
time derivative. Coupling its saturation weights to the two physical
Gram constraints gives a nonnegative original-energy bank paying positive
normalized tangent production after its viscous payment. The resulting amplification
factor is finite from the full initial datum, viscosity and horizon;
it needs no future velocity bound or enstrophy ceiling.

This pays the tangent component of the complete stock equation. The
remaining bill is the **signed nonlinear-minus-temporal action gap**, with
both actions from the same fluid. A finite original bound on that history
would feed the existing critical-history and gradient-energy continuation
consumers. That bound remains **open**; the component does not establish
arbitrary-data regularity or exclude every averaged model. Exact algebra
and full pressure/tangent fixtures support the analytic proof; no new
Lean declarations or axioms are introduced.

The [full pressure-entropy test](labs/full_pressure_entropy_weight.py)
also gives a direct geometric payment on the periodic domain. An explicit
sector condition bounds the **full actual pressure work by half the
geometric dissipation**, uniformly over perturbation phases and an
unbounded amplitude family. Along actual histories that stay in this
sector, the original geometric reserve pays the accumulated cost without
resetting it. The condition alone does not control departures or uncovered
histories; this does not supply arbitrary-data coverage.

The same test settles the three-component variant left open by the
[joint entropy calculation](labs/joint_pressure_entropy.py). One actual
unforced three-dimensional family has increasing pressure-augmented
entropy for every fixed weight covered by its uniform block-diffusion
bound, including a constant chosen from the original datum. Meanwhile
the critical velocity moment, enstrophy and original geometric reserve
decrease. The signs persist on a common actual short interval, with all
pressure components, generated modes and positive viscosity retained.

Thus automatic absorption for the pressure completion fails even inside
a sector where the actual geometric work is paid. This does not refute a
finite original-data allowance. Exact rational checks support analytic
PDE arguments, not new Lean theorems or a singularity construction.

The [joint-pressure crossing](labs/joint_pressure_sector_crossing.py)
shows why the earlier coarse condition cannot simply be assumed invariant.
Track both phases of the actual coherent Fourier component, retaining
its nonlinear feedback from the remaining fluid. An actual unforced
three-dimensional history starts strictly inside this tracked region and
crosses outside. The construction uses full Fourier derivatives and local
PDE continuous dependence; it does not evolve a closed mode model.

Retaining the **joint canonical pressure** gives a larger sufficient
region for the same geometric payment. It contains the entire reached
crossing, with a strict initial margin. The same original reserve and
already spent dissipation pay the transition; no new allowance is issued
at the old boundary. Losing a sufficient certificate need not mean
losing physical depletion.

The coherent component supplies energy to the perturbation, with equal
and opposite internal transfer. A nonnegative original-energy bank bounds
the absolute fixed-mode exchange on every available finite-horizon prefix.
This coarse energy price does not control critical stretching or changing
scales. This local payment does not imply invariance or arbitrary-history
coverage. These are local periodic analytic results with exact
checks, not new Lean proofs, numerical NS trajectories or global regularity.

The [deformation calibration](labs/stochastic_deformation_calibration.py)
also tests the stronger pressure condition at its own boundary. An actual
unforced history crosses the specified observer's exact-pressure and
split-pressure regions while its original geometric reserve continues
to decrease. Sharpening those pressure norms therefore does not establish
an invariant description of physical depletion.

## Stochastic deformation and the remaining physical estimate

The Constantin–Iyer representation retains the actual noisy flow, its
label Jacobian, and the transported initial vorticity together:
`ω(t,x)=E[J_t(A_t(x))ω₀(A_t(x))]`, with `A_t=X_t⁻¹`.
An original-data bound on `∫E sup_label||J_t||op dt` would give a sufficient
BKM bound. The representation and its forced curl-source correction are
in [Constantin–Iyer, Proposition 2.7 and Remark 2.8](https://web.math.princeton.edu/~const/detsnsnew.pdf).
Smooth modified-model velocities still have noisy flows; the special NS
input is the evolution identity connecting that flow to vorticity without
an additional transported source.

The [pathwise flow](../mettapedia/Mettapedia/FluidDynamics/NavierStokes/StochasticLagrangian/StochasticLagrangianFlow.lean)
and its [Jacobian and volume preservation](../mettapedia/Mettapedia/FluidDynamics/NavierStokes/StochasticLagrangian/StochasticFlowJacobian.lean)
are already formalized on the stated local periodic interval. The
[earlier envelope consumer](../mettapedia/Mettapedia/FluidDynamics/NavierStokes/StochasticLagrangian/VorticityStretchingGate.lean)
assumes a finite-sample Cauchy bound and gives pointwise time-integral
estimates.

The [whole-space expectation consumer](MettapediaNS/StochasticCauchyContinuation.lean)
and [periodic expectation consumer](MettapediaNS/PeriodicStochasticCauchyContinuation.lean)
now use an arbitrary probability space and control the **spatial supremum**
of actual vorticity before applying the existing BKM continuation theorem.
The exact Cauchy reconstruction and its measurability are conditional
hypotheses. They retain deformation and sampled initial vorticity under
the same expectation; neither independence nor a Brownian construction is
assumed to follow from an abstract control problem.

For the actual deformation evaluated at the inverse label, a common
nonnegative envelope `g(t)` with

```text
sup_x E ||J_t(A_t(x))||op <= g(t),
integral_0^H g(t) dt < infinity
```

gives `integral_0^S ||omega(t)||infinity dt <= Omega0 integral_0^H g(t)dt`
for every available same-datum prefix `S<=H`. This yields a smooth
whole-space solution through `H`, and a periodic solution past `H`.
The supremum is bounded explicitly before its real-valued definition is
used. A bound on `E sup_label ||J_t||op` also suffices, and exponential
growth of the envelope is allowed. The constants are common to all
prefixes; separate finiteness on each shorter interval is insufficient.
The Brownian Cauchy identity and the arbitrary-data original-resource
envelope estimate remain separate obligations.

The current research priority is the **periodic dynamic estimate** feeding
these consumers: a common original-data deformation or high-vorticity
coherence bound under the exact unforced evolution. The remaining
whole-space coherence certification is deferred until a surviving physical
estimate needs it. The intended arbitrary-data result on both domains
remains open; the completed whole-space strain reconstruction is retained.

The [periodic high-vorticity coherence criterion](../mettapedia/Mettapedia/FluidDynamics/NavierStokes/StochasticLagrangian/FourierCoherenceRegularity.lean)
is already proved. Its [normalized-direction adapter](MettapediaNS/DirectionCoherenceContinuation.lean)
accepts a Lipschitz bound on `omega/||omega||` only where both vorticities
exceed a positive threshold. It reuses the certified angular-kernel and
eighth-moment estimates to give continuation past one prescribed horizon,
global periodic existence when the condition holds on every horizon, and
the existing official periodic statement. No coherence is imposed at zeros,
and no Lipschitz bound on the vorticity magnitude is substituted for the
direction condition. These are sufficient conditional consumers;
arbitrary data are not proved to satisfy their hypotheses.

The [noncompact whole-space strain recovery](MettapediaNS/WholeSpaceStrainRecovery.lean)
now identifies the actual velocity gradient and symmetric strain with
double-Riesz transforms of its actual curl in every Schwartz pairing.
It applies to each slice of an actual `NSEvolution`, with no compact-support
condition on velocity or vorticity. OpenAI's test-operator bounds and
harmonic uniqueness discharge the identification. Diagonal strain uses
off-diagonal Riesz transforms; cyclic off-diagonal strain retains a
difference of diagonal transforms, so the local isotropic terms cancel.
The [noncompact singular-integral transfer](MettapediaNS/NoncompactQuadraticSingularIntegral.lean)
now removes the spatial source cutoff. The near integral is eventually
unchanged at each observation point, and the square-integrable far kernel
retains the entire exterior contribution. The imported finite-`p` bounds
hold for smooth `L²` sources belonging to `Lᵖ`, for every `1<p<infinity`,
with constants independent of the source cutoff. Strong `L²` convergence
also preserves pairings with noncompact `L²` receivers. These are linear
source approximations, not assertions that a truncated vector field is
another incompressible fluid solution.

The [Newtonian/Riesz normalization](MettapediaNS/NewtonianRieszRecovery.lean)
identifies the physical potential with the Fourier operators, including
the diagonal local term. The [actual noncompact strain kernels](MettapediaNS/WholeSpaceNoncompactStrain.lean)
then recover the diagonal and cyclic off-diagonal strain entries almost
everywhere from the actual curl. The formulas apply to each spatial slice
of an `NSEvolution`; no compact-support or `L¹` condition is imposed on its
vorticity. Their signs and factors follow from the existing potential and
weak recovery theorems, rather than an assumed kernel representation.

The whole-space coherence continuation criterion still needs the geometric
high/low-vorticity estimate and its energy/Gronwall consumer. This static
kernel identification does not show that actual histories preserve
coherence or supply an arbitrary-data stretching budget.

The calibration uses an exact, globally regular, unforced three-dimensional
ABC flow at every amplitude and positive viscosity. Its actual BKM cost
is linear in the amplitude-to-viscosity ratio, while the expected maximum
Jacobian has an exponential lower bound. A complete small-noise shadowing
argument retains the Brownian probability cost. This excludes uniform
polynomial prices for that majorant across the family; finite exponential
allowances remain possible. The order of expectation, absolute value and
spatial supremum matters, as do the transported vector and its correlations.

There is an original-data payment on **every actual smooth prefix** for
a weaker quantity. With `E=||u||₂²`, the nonnegative bank
`sqrt((H−t)E(t)/(2ν))` pays accumulated spatial mean-logarithmic deformation,
pathwise, on both R3 and the torus. It bounds the material volume with
large deformation, without controlling the expected spatial maximum.
This component also follows from energy and volume preservation in
modified averaged models; it cannot close the NS problem by itself.
The missing estimate must control the actual directional reconstruction
using NS evolution and its geometric coupling. These new bounds and
calibrations are analytic with exact supporting checks, not newly
Lean-certified results. The arbitrary-data continuation estimate remains
**open**.

### Stochastic trajectory uniqueness leaves the deformation price open

[Galeati, Theorem 4.9](https://arxiv.org/html/2406.12788v2) gives strong
existence and path-by-path uniqueness from every point on R3 when the
initial datum is in L2 and H^(1/2). Its Leray class is the approximation
class in Definition 1.1, not every energy-class distributional solution.
Remark 4.16 expressly leaves sharper gradient estimates open; its
spatial logarithmic control does not bound the deformation moment used
by our continuation theorem. No periodic extension is imported here.

[Luo--Zhao, Theorem 1.2](https://arxiv.org/html/2610.41128v1) obtains
stochastic-flow derivative moments under a small quadratic-form bound.
For additive noise, the available Sobolev/Young estimate gives

```text
int |u|^2 phi^2
 <=delta ||grad phi||2^2+C delta^(-1)||u||6^4||phi||2^2.
```

Energy pays the time integral of ||u||6^2 on R3, not ||u||6^4.
The latter is already a Serrin regularity condition. This route therefore
does not supply the required original-data form bound; a different
NS-specific derivation would need its own proof.

In fact, sufficiently small form control would give continuation directly.
If `int |u|^2 phi^2 <=delta ||grad phi||2^2+g(t)||phi||2^2` holds for
every H1 test at almost every time, `0<=delta<=nu^2/16`, and every
same-datum prefix `0<S<=H` has a nonnegative integrable g with ONE
finite original-data cap
`int_0^S g<=G_H`, then, writing
Z=||omega||2^2 and P=||grad omega||2^2, the exact NS curl equation gives

```text
|int omega.(grad u)omega|<=sqrt(P)sqrt(delta P+gZ)
                         <=(nu/2)P+(g/nu)Z,
Z'+nu P<=(2g/nu)Z,       Z(t)<=Z(0)exp(2G_H/nu).
```

This analytic implication reaches the existing order-one consumers on
both domains. It identifies the unpaid physical input; it does not
derive g or require importing another stochastic-flow library.

Their Section 6 counterexample uses the prescribed drift
`b(t,x)=t^(-1/2)B(x/sqrt(t))`, with nonzero smooth compact B. Our energy
test in dimension three gives

```text
E_b(t)=sqrt(t)E_B,       D_b(t)=t^(-1/2)D_B,
E_b'+2nu D_b=t^(-1/2)(E_B/2+2nu D_B)>0.
```

Its L6 fourth power is `t^(-1)||B||6^4`, so the available construction
of g above has a divergent time integral even though its energy-class
norms are finite.
Thus this entire velocity cannot be unforced NS from its zero L2 trace;
it requires positive power input. The work is integrable near zero.
This does not exclude an internal component fed by surrounding fluid,
nor supply an unforced collapse. No new deformation bound or Lean
theorem is asserted by this literature audit.

### Fixed-endpoint moments can overcharge the actual direction

The [endpoint-moment calculation](labs/endpoint_deformation_moment.py)
tests an actual globally regular unforced cellular flow at every amplitude:
`u=A exp(-2νt)(sin x cos y,-cos x sin y,0)`. Its nonzero canonical pressure
is retained. Actual vorticity is vertical and its stretching is zero.

For `D_t(x)=DX_t(A_t(x))`, a backward-diffusion barrier and an invariant
matrix cone give, at the **fixed Eulerian point** `x=0`,

```text
E ||D_t(0)||op² >= exp[3A(1-exp(-2νt))/(8ν)-8π²νt].
```

More generally, every fixed moment order `p>1` has an exponential lower
bound in `A/ν`. This concerns expectation before any spatial supremum.
The [full calculation](labs/README.md#fixed-endpoint-deformation-moments-and-the-first-moment-boundary)
retains the decaying parent, nonlinear backward drift, stopping probability
and correct matrix order. It does not exchange the expectation and supremum
in the earlier ABC example.

These stronger moment majorants cannot have polynomial prices in a fixed
finite collection of initial Sobolev norms. Finite exponential original-data
allowances remain possible. No exponential lower bound for the required
**first moment** follows: the same argument loses its positive exponent at
`p=1`. Moreover, the transported initial vorticity stays vertical and has
norm at most `2A` pathwise, despite the large raw deformation moments.
Thus a Hölder or Cauchy--Schwarz step can charge deformation that does not
stretch the actual vorticity. The stochastic bounds are analytic with
exact finite checks, not new Lean proofs or an arbitrary-data payment.

### Joint histories need a compatible deformation response

The [joint-history calculation](labs/joint_deformation_entropy.py) tests
an actual local unforced three-dimensional flow from
`u₀=A(sin y,sin z,sin x)`, at every finite amplitude. Its original heat
drift is an auxiliary comparison, not a second unforced fluid. Full
nonlinear acceleration and the generated pressure are retained.

The tracer path laws have a common original-energy relative-entropy bound
`D(P_u||P_h)=D(P_h||P_u)<=E₀H/ν` on every available prefix. Nevertheless,
their full position-and-own-Jacobian path laws are mutually singular even
on arbitrarily short intervals. Both start with the same labels and
identity Jacobian. The different Jacobian ODEs give a measurable separator;
no Brownian second derivative or singular endpoint law is assumed.

Applying the **same** actual-gradient observer to both tracer laws preserves
the finite entropy. Its reference observer then still contains the actual
unknown gradient. The [complete derivation](labs/README.md#joint-trajectory-entropy-and-the-directed-deformation-response)
isolates that unpaid matrix response and gives a direct first-moment
Cauchy comparison on an original-data local interval, including inverse
labels and correct matrix order. The original clock and inherited response
must cross each seam. Extending this local price to arbitrary histories is
open. These are analytic arguments with exact algebraic checks; no new
Lean theorem or arbitrary-data reserve is claimed.

### Directional history and passive diffusion

The [directional Cauchy calculation](labs/directional_cauchy_history.py)
uses the vector actually reconstructed, rather than the Jacobian's action
on every possible direction. For an originally fixed `ε>0`, write
`Z=J_t(A_t(x))ω₀(A_t(x))`, `F=sqrt(1+|Z|²/ε²)`,
`a=ZᵀSZ/(ε²+|Z|²)`, and `L=∂t+u·∇−νΔ`.
The exact stochastic transport gives `L E F=E(aF)` and
`L E log F=E a`. Both retain the joint noise and transported direction.

Let `b` solve the actual passive equation `Lb=0`, with
`b₀=sqrt(1+|ω₀|²/ε²)`. Its maximum principle gives the original-data bound
`1≤b≤sqrt(1+||ω₀||∞²/ε²)`. The active log gain `η=log(E F/b)` starts at zero
and satisfies

```text
[∂t+(u−2ν∇log b)·∇−νΔ]η = ā+ν|∇η|²,
ā=E(aF)/E F,
||ω(t)||∞ ≤ sqrt(ε²+||ω₀||∞²) exp(sup_x η(t,x)).
```

Thus a uniform original-data allowance for `∫exp(sup_x η)dt` would give
the required BKM bound. **That allowance remains open.** The corresponding
Bellman representation has backward sampling drift `−u+2ν∇log b+c` and
reward `ā−|c|²/(4ν)`. These controls change sampling of the same fluid.
The potential `ā` still depends on the complete joint history; this is
not a closed independent control problem or a new fluid forcing.

There is a finite original payment for the ordinary mean component
`κ=E log F−Pᵘ log F₀`, on **every actual smooth finite-energy prefix**
of either domain, without amplitude smallness. Here `Pᵘ` is the passive
propagator and `Lκ=E a`. Its drift-independent scalar smoothing estimate
`||Pᵘ(t,s)||₂→∞≤C_D[χ_D+(ν(t−s))^(−3/4)]`, together with `|a|≤|∇u|`,
gives `∫₀ˢ||κ(t)||∞dt≤B(0)` for every available `S≤H`, where

```text
w_H(s)=C_D[χ_D(H−s)+4ν^(−3/4)(H−s)^(1/4)],
B(t)=sqrt(E(t)∫_t^H w_H(s)²ds/(2ν)),  E=||u||₂²,
B′(t)+w_H(t)||∇u(t)||₂≤0.
```

The constants depend only on the fixed domain, viscosity and original
energy and horizon; `χ_R3=0`, `χ_T3=1`. The R3 estimate reuses
[Hess-Childs–Raquepas–Rowan, Corollary 1.10](https://arxiv.org/abs/2503.16723).
The torus uses its weaker Nash estimate, without importing the paper's
sharp whole-space comparison. The bank charges each source's entire later
convolution effect. Composition retains the inherited profile and prepaid
history. This ordinary-mean payment does **not** bound its exponential.

The remaining difference retains `Cov(F,a)/E F`. Its exact evolution also
retains pressure, rotation and joint spatial derivatives. With
`Q=Z⊗Z/(ε²+|Z|²)` and `R=E(FQ)`, the tilted strain equation contains
`−E(a²F)/E F−ā²`, the full pressure term `−tr[(R/E F)∇²p]`, and
`−(2ν/E F)∑ⱼtr[(∂ⱼS)(∂ⱼR)]`. The latter terms have no general payment here.
Replacing the joint average by independent factors would discard the
precise correlation that still needs control.

An exact unforced periodic shear supplies a calibration at every amplitude
and positive viscosity. Its actual vorticity only decays, and `a=0` for
every stochastic realization. Nevertheless `log E F−E log F` is positive:
it includes passive mixing of the initial profile. At a permanent zero of
physical vorticity and strain it starts as `A⁴ν²t²/ε⁴+O(t³)`.
The passive normalization removes this contribution exactly: `η=κ=0`
throughout that flow. These are analytic stochastic and PDE arguments with
exact symbolic checks, not new Lean proofs or an arbitrary-data payment.

### Physical depletion requires the cancellation between noisy histories

The [direction-transfer calculation](labs/depletion_direction_transfer.py)
separates the noisy transported direction from the physical direction
`ξ=ω/|ω|`. For `F=sqrt(ε²+|Z|²)` and `R=E[F Z⊗Z/(ε²+|Z|²)]/E F`,
the exact decomposition is `R=r_perp I+c ξ⊗ξ+T`. Physical angular
coherence depletes the `c ξ⊗ξ` term. The remaining `tr(S T)` has no
proved spatial half-derivative gain. An exact global unforced Beltrami
flow has zero physical stretching at a fixed point while its noise-weighted
rate becomes positive there. The two directions cannot be substituted.

There is a cancellation-preserving bridge. Put `φ=sqrt(ε²+|ω|²)`,
`m=E F`, let `b` be the actual passive evolution of `φ₀`, and retain
`ζ=log(m/φ)>=0`. Then the sufficient physical gain is
`β=log(φ/b)=log(m/b)−ζ`, with the exact equation

```text
[∂t+(u−2ν∇log b)·∇−νΔ]β
 =ωᵀSω/(ε²+|ω|²)−νd_ε+ν|∇β|²,
d_ε=Σⱼ[|∂ⱼω|²/(ε²+|ω|²)−(ω·∂ⱼω)²/(ε²+|ω|²)²]>=0.
```

The [full transfer](labs/README.md#physical-and-stochastic-directions-with-the-cancellation-retained)
identifies the physical angular gain, the tensor remainder and the actual
viscous direction loss. The required original-data bound on
`∫exp(sup_x β)dt` remains open. This recovers the physical norm equation;
it does not itself bound the stochastic first moment or prove dynamic
coherence. Unsigned strain absorption from energy still lacks the critical
gain. The new stochastic and PDE arguments are analytic with exact finite
checks; the certified continuation consumers are unchanged.

The [projective deformation calculation](labs/README.md#projective-deformation-a-paid-inverse-density-and-an-unpaid-forward-moment)
identifies the angular density of the same inverse-label stochastic
deformation. An inverse moment has an exact conditional Fisher payment
from one original unit field, on both R3 and T3. The forward moment that
bounds expected deformation has the opposite diffusion sign. On actual
unforced flows from `A(sin y,sin z,sin x)`, its volume-cancelling angular
power strictly increases at third order while kinetic energy decreases.
Thus the inverse payment alone is not a forward stretching reserve.

The full forward density gives an identified Bellman problem whose
controls change sampling, not the fluid. Its moment equation retains
joint pressure, angular turning and mixed spatial diffusion. One original
bound on its time-integrated spatial supremum would give the existing
BKM continuation budget; that bound remains open. The stochastic and PDE
arguments are analytic, with exact algebraic checks. No new Lean theorem,
arbitrary-data payment or equivalence with the angular remainder is claimed.

The [pressure-shape receiver test](labs/README.md#pressure-shape-symmetry-and-the-history-receiver)
imports an instantaneous pressure symmetry with its stated limitations.
A regularized pressure summary preserves the physical vorticity-direction
contraction exactly and decreases the tensor norm. It supplies no critical
power gain. The noisy deformation receiver needs an additional joint term,
which actual coupled NS histories generate even from an initially isotropic
receiver. An exact decaying NS cell also places a rank-reduction degeneracy
at a vorticity maximum; nearby scalar gauge coefficients are unbounded.
These analytic tests retain the published exceptional cases and multi-time
qualification. They add exact checks, without a new Lean theorem or a
complete history payment.

The [coherent-flux estimate](labs/README.md#coherent-critical-flux-and-a-strong-endpoint-bound)
reuses the revised direction-history paper's signed flux mechanism.
A critical upper envelope, a common directional cone and uniform angular
comparability give a strong local L3/2 vorticity bound independent of the
inner radius. The estimate permits a changing cone axis and reaches the
classical local L3 velocity criterion through div--curl and Sobolev.
The geometric hypotheses remain conditional. Smooth unit-energy actual
NS histories retain the cone and critical upper envelope while their
angular contrast and strong critical norm become arbitrarily large.
Weak angular channels are therefore a separate dynamic obligation.
The spatial bound and positive-time examples are analytic, with exact
checks; no new Lean theorem or arbitrary-data payment is claimed.

The [time-graph flux test](labs/README.md#parabolic-comparison-and-the-signed-time-graph-flux)
checks a proposed use of delayed angular smoothing. Radius-dependent time
sampling requires an extra transport-and-diffusion flux; its sign can reverse
even on an exact unforced cooling shear with zero vortex stretching.
Subtracting the original heat evolution pays the prepared contribution
uniformly in the inner cutoff. A repaired endpoint estimate retains one
signed nonlinear correction, whose original-data bound remains open.
These analytic identities and exact checks do not establish the delayed
comparison hypotheses or an arbitrary-data continuation budget.

The [real-cascade feedback test](labs/README.md#complex-cascades-and-the-real-return-of-their-parents)
imports Li--Sinai's unforced complex blowup with its physical limitation.
Its divergent positive L2 norm excludes unchanged insertion as a fixed
orthogonally observed component of finite-energy real unforced fluid.
Restoring conjugates introduces genuine parent feedback and additional
motion. The existing three-dimensional fixture shows that this return
cancels kinetic-energy production exactly while its critical H1/2 norm
still grows. The known complex singularity is therefore not a ready-made
real counterexample, and energy-safe return alone is not a critical
payment. These are analytic conclusions with exact source checks.

The [moving sampling-density reserve](labs/README.md#a-moving-profile-reserve-and-its-sampling-density-response)
retains arbitrary observer rotation and actual pressure evolution.
Its current energy is nonnegative and has an explicit original-data
initial cap. The full balance dissipates weighted vorticity and retains
a signed density-response term. Paying that response and ensuring the
weight observes a continuation quantity are separate open obligations.
Exact unforced viscous tests also reject free monotonicity of the simpler
positive-head square, with its complete diffusion retained. The sampler
calculus and PDE transfer are analytic; no new global bound is claimed.

The [signed sampling-response tests](labs/README.md#signed-sampling-response-material-transport-and-parent-curvature)
compute that response on actual unforced histories. A globally regular
advected shear has increasing current reserve despite zero vortex
stretching; its complete signed response is paid uniformly in transport
speed while positive variation can be arbitrarily large. A material
observer removes this transport effect, with its full acceleration
accounted for. Mean-zero periodic parent-curvature tests still give a
positive material response. General response payment and observation of
a continuation criterion remain open; these are analytic tests with exact
symbolic checks.

The [canonical swirl-pressure test](labs/README.md#canonical-swirl-pressure-defeats-free-material-response-absorption)
shows why material centering does not provide a free diffusion payment.
Smooth finite-energy unforced whole-space data have an exact Gaussian
initial sampler while their full pressure generates positive response.
That response scales as amplitude to the fourth power and the viscous
cost as amplitude squared,so material monotonicity and universal
absorption without an allowance fail. A full original-data history
allowance remains open. The pressure-limit proof is analytic with exact
algebraic checks;no numerical sign is treated as a PDE theorem.

The [Cauchy reaveraging calculation](labs/README.md#compatible-cauchy-reaveraging-and-its-signed-cancellation-cost)
preserves the full physical seam field while averaging old auxiliary
noise. Compatible future propagation preserves actual vorticity and
contracts the expected-norm bound. The exact martingale compensator
retains future receiver matrices and nodal cancellation. Coupled 3D
fixtures distinguish vorticity-seeded renewal from all-direction
stretching;an exact shear has a complete original-data seam allowance.
General original-data payment remains open:free optimization of seam
placement has the unknown physical vorticity as its value. These are
analytic conclusions with exact algebraic checks.

The [directional Cauchy-gap estimate](labs/README.md#directional-cauchy-gap-propagation-and-unavoidable-opposite-histories)
separates transverse strain, direction turning and opposite stochastic
contributions. Actual fully three-dimensional data with equal energy
and enstrophy give opposite reaction signs: physical vorticity can grow
while the gap reaction depletes, or decay while that reaction amplifies.
Opposite contributions are unavoidable at periodic startup; their
short-time tail has an original-data bound, but repeated renewal remains
unpaid. These analytic results sharpen the signed accounting without
turning auxiliary fluctuation control into a regularity proof.

The [angular anti-twist calculation](labs/README.md#angular-anti-twist-retains-a-signed-parent-covariance-response)
connects the published vortex mechanism to actual whole-space histories.
Two Schwartz data have the same entire angular mean and scalar Sobolev
norms, yet a shared parent phase reverses their first nonlinear return
relative to heat. Canonical pressure and the twist integral agree exactly.
The mean equation retains its internally generated Reynolds stress.
Original energy pays this projected parent contribution at every visit
to a fixed scale; its fifth inverse-power scale cost leaves arbitrarily
fine renewal unpaid. These analytic results provide neither an
axisymmetric closure nor an arbitrary-data regularity theorem.

The [phase-memory return](labs/README.md#relative-parent-phase-and-the-full-generated-memory)
retains both angular quadratures and every generated residual. An exact
phase stock stays nonnegative in the projected model, but actual smooth
unforced histories can cross its zero level at any prescribed positive
viscosity. The complete projected pressure observation has a negative
second return relative to heat in that same test: failure of the partial
stock does not identify stronger physical stretching. Original energy
pays the signed net memory contribution at a fixed scale; positive
variation, residual pressure and changing-scale renewal remain unpaid.
These conclusions are analytic with exact symbolic checks, not new Lean
theorems.

The [full-fluid pressure test](labs/README.md#pressure-brakes-and-profile-intermittency-in-the-full-fluid)
removes the parent projection. Generated pressure brakes the complete
stretching-vector energy at the first return of a cyclic family. Yet
profile intermittency can make a nonnegative vorticity-moment completion
rise above its original value on actual positive-viscosity histories.
No fixed positive quartic weight makes that completion automatically
depleting across the whole profile family. Prepared phases also reverse
the full pressure work with equal initial energy and reserve. The signed
later pressure and mixed-diffusion allowance remains open.

The [separated-shear onset](labs/README.md#diffusion-activates-genuine-stretching-beyond-every-initial-time-jet)
has zero initial material stretching and zero stretching jets of every
time order, but positive local stretching on an actual unforced NS
interval. The analytic comparison retains all nonlinear pressure and
holds at every fixed finite amplitude and positive viscosity. Diffusion
brings the initially isolated parents into interaction. A full-datum
allowance remains possible. A parallel comparison has matching initial
integer Sobolev norms and stretching jets, yet stays free of stretching.
Those observations therefore do not identify future inactivity.
No arbitrary-history bound or new Lean certification is obtained.

The [Piola pressure receiver](labs/README.md#pressure-cofactors-and-the-cost-of-adapting-a-geometric-receiver)
reuses the generalized Betchov pressure constraint and derives a local
geometric decomposition with its complete interface flux. Actual NS
data reverse the apparent local pressure sign if that flux is omitted.
Symmetrizing the cofactor before differentiation also loses a nonzero
correction. The spatial cancellation retains a signed geometric bill;
it supplies no original-data time allowance or net critical gain.

The [passive projection return](labs/README.md#generated-solenoidal-pressure-histories-retain-self-interaction)
removes every pressure-free history from the generated observation while
retaining fourth-moment coercivity up to an original-data term. The
remainder starts from zero, but its own canonical pressure can produce
positive quartic work on actual unforced histories. Its exact equation
retains a full NS self-interaction and the coupled parent source. The
test rejects a free dissipative sign for that self-work; the complete
signed original-data allowance remains open. The PDE transfer is analytic,
supported by exact Fourier checks, not a new Lean certificate.

The [passive-parent coupling estimate](labs/README.md#original-data-coefficients-absorb-the-passive-parent-coupling)
bounds every mixed term of that split using the original L8 norm, without
future derivative bounds or amplitude smallness. Half the quartic diffusion
and an explicit datum-fixed exponential weight absorb the parent coupling.
The resulting nonnegative augmented stock retains the generated component's
own signed pressure work as its unpaid source. This is an analytic component
estimate on both domains; it supplies no critical power gain or unconditional
continuation bound.

The [generated pressure heat return](labs/README.md#generated-pressure-can-renew-the-next-signed-heat-correction)
tests a signed correction on an actual remainder generated from zero.
Its next nonlinear term is strictly positive on a four-wave example for
every fixed nonnegative discount rate. The complete corrected equation
also retains a new mixed-parent derivative that the preceding estimate
does not pay. This excludes automatic depletion of that return; it does
not refute payment by diffusion or a finite original-data allowance.
The identities and local PDE transfer are analytic, with exact Fourier
and all-discount rational sign checks, not new Lean proofs.

The [bounded pressure correction](labs/README.md#bounded-pressure-correction-and-its-mixed-parent-payment)
now controls that new mixed derivative using the original kinetic and
passive L8 bounds. Heat square functions give diffusion powers 39/20 and
3/2, both below two. A bounded modification is coercive and carries one
original-data allowance through every prefix. Its complete remaining
self-pressure source is explicit and unpaid; the usual estimates recover
the same cubic quartic-stock bill. This analytic component supplies no
critical gain or arbitrary-data continuation bound. An exact multi-shell
example also activates a null heat forecast under actual unforced motion.

The [actual pressure-reversal test](labs/README.md#an-actual-pressure-reversal-defeats-an-algebraic-choice-of-correction)
now finds an actual time where the coefficient of the bounded correction
loses influence while the unpaid self-source is positive. One original
periodic datum defeats every fixed coefficient, uniformly over finite
heat discounts. Time-dependent choices retain an additional derivative
bill. This analytic local test rejects automatic sign closure; diffusion
payment and a finite original-data history allowance remain possible.

### The paid angular bank is not a uniform critical allowance

The [fixed-energy test](labs/compact_euler_bank_obstruction.py) uses a
published compact steady Euler profile and a uniform Sobolev comparison
with actual unforced NS. On the **same** periodic torus, fix viscosity,
horizon, regularizer and positive initial energy. For any bank cap above
`E₀/(2√2ν)`, actual smooth unforced solution prefixes can have that exact
initial energy and stay below the bank cap, yet have arbitrarily large
`∫||ω||∞dt`. The complete nonnegative angular and strain-slack expenditure
remains paid by the original Qian bank.

The [analytic construction](labs/README.md#fixed-energy-and-angular-payment-do-not-uniformly-bound-critical-exposure)
retains the full pressure, positive viscosity and the distinction between
an expanding reference torus and the fixed physical torus. Its initial
maximum vorticity and higher derivatives grow. This rejects a **uniform**
conversion of the bounded angular bank into BKM control; prepared persistent
vorticity suffices, without repeated dangerous amplification. Full-datum
allowances and the physical β criterion remain possible. The PDE bootstrap
is analytic with exact scaling checks, not a new Lean theorem. Spatially
integrating the paid angular loss supplies no automatic critical gain.

### Signed pressure feedback and the control-action price

The [pressure-feedback test](labs/directional_pressure_feedback.py) checks
a specific proposed payment for the remaining history defect. Set
`Γ=η−κ`, `C=ā−E a`. Its complete signed equation is
`LΓ=C+2ν∇log b·∇η+ν|∇η|²`. The identified HJB optimizer has quadratic
sampling cost `ν|∇η|²`. A homogeneous charge of the positive defect to
a finite multiple of this cost fails, even on exact regular NS flows.

For the globally regular unforced ABC history
`u=e^(−νt)(α sin z+γ cos y,β sin x+α cos z,γ sin y+β cos x)`, put
`Σ=α²+β²+γ²`, `Π=α²β²+β²γ²+γ²α²`. At the origin,

```text
Γ(0)=Γ_t(0)=0,
Γ_tt(0)=6ναβγ[(ε²+Σ)Σ−4Π]/(ε²+Σ)³.
```

This retains the covariance and the signed cross-gradient term together.
For parents `(3λ,λ,λ)`, that coefficient is positive at every amplitude,
including arbitrarily large vorticity relative to `ε`. The complete signed
source therefore starts linearly in time, while the optimizer's action
starts quadratically. Their pointwise and expected integrated sampling
ratios diverge at startup. No finite coefficient depending on this fixed
full datum and prescribed horizon repairs a homogeneous action price.
An additive original reserve remains possible: this exact family has
`∫₀ᴴexp(sup η)dt≤H exp(sqrt(Σ)/ν)`. Neither regularity nor complete
history payment is refuted. No later recurrence is inferred from startup.

There is also a favorable signed feedback law for an unbounded family
of actual local histories. Take
`V=(sin z−sin y+cos y,sin x−sin z,sin y−sin x)` and
`W=(0,sin^(2m)(Lx)cos(Lx),0)`, with integers `m≥3,L≥2`.
The two data `A(V±MW)` share all core velocity derivatives through order
`2m−1`, every modal Gram matrix, all Sobolev norms and helicity. Their
internally generated pressure Hessians differ. Both have zero initial
core strain and the same nonzero vorticity.

For the specified sufficiently large finite `M`, the first stochastic
weighting correction opposes the pressure-induced turn in both phases.
It weakens positive stretching in one phase and weakens depletion in the
other; its positive part is not a separate dangerous-growth invoice.
The exact matrix and inverse-Laplacian laws retain every pressure mode.
Classical local existence transfers the strict coefficients to actual
short histories; no common time interval or invariant geometry is assumed.

These results reject the homogeneous control-action price and preserve
a local signed mechanism worth testing through subsequent parent returns.
They do not provide the missing arbitrary-data allowance. The arguments
are analytic with exact checks, without new Lean certification or
numerically constructed NS trajectories.

### A favorable correction reverses along one actual history

The [complete second-return calculation](labs/second_directional_return.py)
retains the parents generated by the first turn, the pressure derivative,
and the inherited stochastic direction law. It gives an analytic family
of actual unforced periodic NS histories in which `C=ā−E a` changes from
negative to positive while physical vortex stretching remains positive.
Thus a favorable first correction is not a sign invariant.

Use the preceding `V` and `W₁` with `m=3,L=2`, add
`W₂=(sin⁷(2z),0,0)`, and fix the original datum

```text
u₀(δ)=V+M W₁+(N*−δ/β)W₂,
M=2208567/13312, N*=168587281/21805056,
β=8257536/124415941, δ>0.
```

At the core, `C(0)=C_t(0)=0`, `C_tt(0)=−δ`. At `δ=0`, the complete
third derivative is an exactly computed `c` with `49<c<50`. Its evolving
parent contribution exceeds `51`; the inherited-direction contribution
lies between `−3` and `−2`. The full pressure time derivative supplies
the dominant positive return. Omitting the evolving parents gives the
wrong next sign. Two independent stochastic moment calculations agree.

The actual sign reversal uses a uniform interval, rather than extrapolating
these coefficients. Local well-posedness and continuous dependence give
one common smooth interval for a bounded neighborhood of these data;
the stochastic moment equations then give joint continuity of `C_ttt`.
For every sufficiently small positive rational `δ`, Taylor's integral
formula proves on that same history

```text
C(δ/c) ≤ −7δ³/(24c²) < 0,
C(6δ/c) ≥ 9δ³/c² > 0.
```

The physical stretching rate starts with derivative `120/13>0`, so it
is positive at both times. Kinetic energy decreases. No stochastic history
is reset, no pressure is independently prescribed, and all generated
Fourier modes are retained. The local PDE input is standard
[periodic well-posedness and continuous dependence](https://terrytao.wordpress.com/2018/09/16/254a-notes-1-local-well-posedness-of-the-navier-stokes-equations/).

This is an analytic local-history theorem with exact coefficient checks,
not a Lean proof or an explicitly enclosed numerical parameter range.
The change can be arbitrarily small and gives no infinite renewal or
singularity. It rules out permanent local depletion as the induction
principle; the finite original-data budget for complete histories remains
**open**.

## Earlier frozen-parent forecast and its benchmarks

The earlier all-amplitude candidate is the complete viscous forecast
`R(u) = 2ν ∫₀∞ ||Λ^(3/2) exp(-s A_u)u||₂² ds`, with
`A_u = ν(-Δ) + Π(u·∇)`. The same full fluid supplies its advector and
initial receiver. A fixed domain Sobolev constant gives
`M ≤ 2R + S_D⁶ R²/ν²`, where `M = ||Λ^(1/2)u||₂²`. This is proper
coercivity on the whole space and in the mean-zero periodic frame, with
no smallness hypothesis. Its exact unforced balance is
`R′ + 2νL = ∫₀∞ D_s ds`; the direct cubic term cancels, while the
complete changing-parent sensitivity retains pressure and shared phases.
The [coercivity calculation](labs/viscous_forecast_coercivity.py) and
[new history tests](labs/thermal_forecast_payment.py) are analytic PDE
arguments with exact finite certificates, not new Lean proofs.

The latter calculation certifies an actual unforced periodic flow whose
entire `R` and `G = (M+R)/2` increase while kinetic energy and `M` initially
decrease. A small genuinely three-dimensional perturbation preserves the
strict local signs by continuity; no explicit perturbation radius is
claimed. Thus universal monotonicity of these stocks is unavailable.

There is a direct complete payment in the period-`2π` triangular class
`u=(U(t,y),0,W(t,x,y))`, where `U_t=νU_yy` and
`W_t+U W_x=νΔW`. With the current parent amplitude `a=Σ|Û_k|` and
receiver energy `E_W`, the single joint account
`J=R+(E_W/ν)(a+a²/ν)` is nonnegative and satisfies
`J′+2νL+2Z_W(a+a²/ν)≤0`. It pays every compatible continuation without
resetting credit, at every amplitude and through changing parent shape.
This class is already classically regular and has no receiver feedback
into its parent. The proof does not cover general reciprocal parents.

Promoting that parent amplitude to the whole-fluid Wiener norm does not
produce a universally decreasing account. At an explicit six-mode,
genuinely three-dimensional unforced datum, its complete all-age
sensitivity bound proves that `R+E(a+a²)` increases. A separate local
argument excludes fixed superlinear power variants. Finite original-data allowances
remain possible. The open estimate is one original-data payment for the
complete signed renewal history, uniformly over every same-datum prefix;
nonlinear regeneration and geometric coverage remain unpaid. The
certified conditional geometric result below remains distinct from this
arbitrary-data research target.

The revised [Constantin--Ignatova--Vicol theorem](https://arxiv.org/abs/2609.20803v2)
now has a detailed integration in the living overview, under
"Anisotropic rigidity, circulation and the scope of forced constructions".
Its proof controls complete ancient histories: radial diffusion survives
the anisotropic zoom, bounded circulation removes the swirl source, and
the resulting meridional smallness permits a geometric enstrophy estimate.
The stronger version in Remark 5.2 needs anisotropic bounds on the
meridional components only. The general analytic-force theorem and that
refinement are separate from the unforced criterion below, which retains
the full mean bounds, including swirl.
The [Armstrong--Vicol formalization](https://github.com/scottnarmstrong/CIVAxisymmetric)
and its [CKN dependency](https://github.com/scottnarmstrong/CaffarelliKohnNirenberg)
are pinned dependencies of the shared project. The selected imports supply
full-fluid local regularity and annulus consumers. The local modules join
those consumers to the robust angular-defect proof; this does not certify
every upstream module.

The **weighted angular-defect criterion is now Lean-certified** for the
unforced problem at viscosity one on the unit backward cylinder, with
the fixed third axis. Retain the full CIV angular-mean bounds through
order two, including swirl, and fixed `0 < h < 1/2`.
If `w = u - P_ang u` and
`esssup_Qr [sqrt(-t)|w| + (-t)||grad w||op]` tends to zero, the candidate
point is regular. A sufficiently small universal bound at one scale also
suffices. The actual mean force is `-P_ang((w.grad)w)`; the proof uses its
amplitude and weak curl price, without a uniform force-derivative bound.
It retains both axis geometries, the nonzero lifted divergence and the
full fluid's localized stretching. The solution, pointwise preterminal
equations, suitable weak gradient and whole-cylinder terminal energy and
pressure classes are explicit hypotheses. The resulting local bound is
on the original fluid. This conditional exclusion is not arbitrary-data
regularity and does not produce an original-data renewal reserve. Its weighted
condition and vanishing `L-infinity_t L3_x` asymmetry are incomparable.
The [exact checker and fixtures](labs/README.md#weighted-angular-defect-criterion-and-rough-internal-forcing)
check finite identities rather than the PDE theorem; the theorem's
certificate is [`CIVRobustCriterion`](MettapediaNS/CIVRobustCriterion.lean).
[`CIVStandardMeanBounds`](MettapediaNS/CIVStandardMeanBounds.lean) accepts the
exact pinned `CIV.AnisotropicBounds`, deriving both mixed orders from the
same smooth mean with unchanged constants.

The [positive Green-potential test](labs/README.md#positive-green-potential-and-the-cost-of-following-vorticity)
examines a possible arbitrary-data reserve using the classical
vorticity--energy balance. Its full evolution retains signed pressure and
transport flux and the cost of changing observation points. An explicit
three-dimensional unforced datum makes even the discounted spatial maximum
increase; the opposite shared phase has the same initial energy and
isometric potential but the opposite initial trend. These are analytic
short-time conclusions with exact Fourier checks, not new Lean theorems.
The calculation rules out bare-potential monotonicity. Original-data payment
for the complete flux and the moving observation remains open.

The [original heat-parent pressure estimate](labs/README.md#original-heat-parent-pressure-has-one-complete-history-payment)
pays one complete part of that history on every smooth unforced prefix,
at arbitrary amplitude. A uniform weak-L3 occupation bound and div--curl
cancellation give a nonnegative reserve proportional to
`||u0||_infty ||u(t)||_2^2/nu^3`. The pressure and the diffusion kernel
belong to the full interacting fluid. The same estimate pays the heat
propagation of the full state from a prescribed lag, using one fixed
original-data energy bank. Nonlinear interactions within the remaining
window are open, including those involving old structures. An initially
zero generated carrier does not give a zero-cost extension. This partial
payment is analytic with exact fixtures, not a new Lean-certified regularity
theorem.

The [growing-peak test](labs/README.md#growing-vorticity-peaks-and-the-recent-history-cap)
retains an actual increasing global vorticity maximum. Generated pressure
work there still needs an allowance when its complete history is retained.
The original-data lag caps the leading activation in this short-time test;
controlling the subsequent change of the nonlinear source remains open.

The [causal pressure bank](labs/README.md#a-causal-pressure-bank-and-the-high-speed-renewal-problem)
bounds the time-integrated absolute maximum of a bounded carrier's actual
pressure corrector. One original-data bank pays all moderate-speed episodes
and the heat propagation of past states, including repeated returns.
The remaining recent-history diagnostic is active above a fixed
original-data speed budget. It is equivalent to the previous unpaid
diagnostic up to an explicitly paid corrector; its complete payment is open.

The [zero-net-work steering test](labs/README.md#zero-net-work-steering-is-not-unforced-renewal)
shows why that remaining price must use the unforced momentum equation.
An analytic construction of a smooth preterminal FORCED flow obeys the
exact unforced kinetic-energy identity, with finite absolute kinetic
forcing work, while its high-speed pressure-history cost diverges.
Its transfers require unbounded vorticity forcing. For this construction,
the complete flow becomes small in a critical norm before each late
transfer; ordinary unforced enstrophy absorption then prohibits that reset.
This is a test of weaker energy-based hypotheses, not an unforced
counterexample or a new Lean-certified theorem. Renewal with interacting
parents outside that small-data regime remains open.

The [unforced parent-transition bound](labs/README.md#unforced-parents-have-a-quantified-transition-speed-limit)
excludes those rapid resets even when arbitrary hidden parents keep the
whole fluid outside the small-data regime. The classical weak momentum
equation prices the change of an actual solenoidal observation using the
TOTAL original energy, with full cross interactions retained. Reproducing
the tested scale-lambda transfer in time O(lambda^-8) would require original
energy at least c lambda^5. A fixed finite-energy unforced fluid cannot
realize the entire sequence. At the NS time scale O(lambda^-2), the bound
permits summable costs; it does not exclude an arbitrary unforced cascade
or pay the remaining continuation diagnostic. The estimate is analytic,
with exact probe and full nonlinear tangent checks, not newly Lean-certified.

The [full-dissipation reconstruction](labs/README.md#full-dissipation-gives-an-exact-physical-history-reconstruction)
is now the working signed-history target. The previous sufficient observer
used half the physical geometric dissipation. Using all of it gives an
exact reconstruction of the actual density and a less demanding unpaid
positive-history term. A local unforced example distinguishes the two
diagnostics, while the strongest forced test remains an obstruction to
energy-only payment at full dissipation. An original-data price for the
new term would control both the vorticity integral and gradient energy,
with explicit constants for the existing continuation consumers. That
price remains open. These identities and tests are analytic with exact
algebra checks, not a new Lean-certified regularity result.

The [energy-feedback pressure bank](labs/README.md#energy-feedback-pays-growing-carriers-but-not-every-critical-renewal)
extends the paid channel to a causal speed cap that can grow without bound
as the same fluid spends energy. A logarithmic cap needs only twice the
constant-cap allowance. The complete scalar corrector and spent resources
are retained. Its exact scale test also identifies the limit: a cap covering
every critical inverse-energy growth would require an infinite bank.
This optimality statement concerns the energy-control relaxation, not the
realizability of a cascade by NS. The signed geometric-history price remains
open; changing between the fixed and feedback policies preserves that
obligation up to an explicitly paid original-data corrector. The extension
and its limitation are analytic, with exact finite checks.

An [actual activation test](labs/README.md#the-feedback-remainder-activates-on-an-actual-unforced-history)
then rules out the shortcut that this remainder always stays inactive.
For a smooth explicit three-dimensional datum, the global velocity maximum
initially grows. A complete local viscous comparison gives a positive
feedback history using the original heat carrier, with all physical
dissipation retained. This is a finite burst, not an infinite cascade,
growing-vorticity claim or refutation of the original-data allowance.
It does not assert activation for the earlier intrinsic-lag cap. The
physical interval proof is analytic; its finite coefficients are exact.

The [fixed critical quadratic-metric test](labs/README.md#fixed-critical-quadratic-metrics-are-not-universal-decreasing-reserves)
rules out a simple replacement for that history estimate. Every coercive
mixture of critical quadratic energy and signed helicity grows initially
on one actual unforced, pressure-free mixing flow. A symbol classification
and whole-space localization extend the obstruction to uniformly coercive,
translation-invariant, degree-one Fourier metrics on R3 chosen once for all
initial data. The same periodic example has a paid continuation history,
so critical-norm growth alone is
not a counterexample to regularity or to the signed-history target. The
argument is analytic with exact checks; it does not exclude nonlinear,
evolving or more general original-data reserves.

The [evolving critical-reserve test](labs/README.md#evolving-critical-reserves-must-prepay-actual-mixing)
keeps the entire history. In an actual pressure-free unforced shear family,
mixing makes the accumulated critical viscous cost exceed every fixed
multiple of the initial critical mass. Subtracting the complete nonlinear
production therefore gives a decreasing ledger that can become negative.
An explicit nonnegative reserve repairs this within that family, at every
finite amplitude, by prepaying the parent--receiver interaction from the
joint initial data. For general mean-zero periodic flows, the complete
parent equation yields an original-energy payment for one coarse parent's
replenishment, including hidden phases. The receiver's intrinsic nonlinear
production remains unpaid and contains the full NS problem on the
scale-doubled subspace. These are analytic calculations with exact fixtures,
not an arbitrary-data continuation bound or new Lean certification.

The [affine-core pressure test](labs/README.md#a-constant-core-activates-a-bounded-short-lag-pressure-history)
constructs smooth compactly supported whole-space initial data whose
canonical pressure is affine throughout a constant-velocity core.
For every fixed positive viscosity, the actual unforced flow initially
accelerates there while its vorticity has zero initial time jets of every
finite order. A bounded clipped lag carrier, with threshold equal to the
original speed maximum, has a strictly positive fourth-order full-cost
history even with the intrinsic lag. Reversing the signed arrangement preserves the
original unsigned resources but makes that history nonpositive initially.
This is a finite kinetic redistribution cost, not dangerous vorticity
renewal. It does not assert activation for the older unclipped policy with
a larger threshold. The clipped carrier has a paid original-data bank;
the arbitrary-data remainder price is still open. The actual-history
argument is analytic, with two independent exact pressure calculations.

The [Gaussian induction test](labs/README.md#full-stochastic-covariance-and-the-kinetic-cost-of-a-complete-profile)
separates a stochastic comparison from an actual fluid history. A smooth
solenoidal induction field has a divergent time-integrated maximum even with
the complete diffusion covariance retained. Its affine driver has infinite
energy and a different physical curl. For a whole family of these Gaussian
profiles, the relation between velocity and vorticity instead forces an
unbounded kinetic-energy requirement. Every actual finite-energy unforced
prefix must lose its signed overlap with that complete profile; rigid
rotation does not remove the cost. The calculation retains the actual
overlap evolution and its unpaid nonlinear terms. Critical concentration
evades this energy-only comparison, so it supplies neither a general
renewal payment nor a singularity construction. The application is analytic,
supported by exact covariance, norm and scaling checks.

The [critical pair-control test](labs/README.md#critical-velocity-differences-and-the-cost-of-stochastic-coupling)
uses actual velocity differences to remove uniform acceleration and the
quadratic pressure pairing. The full nonlinear separation transport
remains. Changing a spatially constant noise correlation moves terms
between diffusion and the separation kernel without adding physical
dissipation. An adaptive coupling can preserve both actual fluid marginals
while changing their joint law; a regular unforced heat flow gives an
exact, scale-dependent sampling failure. Retaining the joint density
restores the observation, with a correction that loses uniform control
in the tested stationary-law limit. Starting from product volume, a
prescribed finite budget on the control's mixed second derivatives gives
an exponential reconstruction bound on EVERY actual smooth periodic fluid prefix,
independent of its strain or amplitude. Incompressibility removes the
fluid's zeroth-order density compression. This pays one control-bridge
obligation, while the actual nonlinear stretching-history price remains open.

The [joint entropy and material-noise test](labs/README.md#joint-entropy-pays-density-gradients-but-not-an-unchecked-pressure-norm)
pays the sampling density's full Fisher cost from that same carried budget.
Its direct squared pressure coefficient nevertheless diverges on a regular
Taylor--Green flow, while the correctly matched pressure contribution is
zero. A concrete repair reuses Fang--Luo's stochastic representation and
the LA SALT mean-transport framework: selected divergence-free sine/cosine
noise pairs preserve volume and have exactly the ordinary Laplacian on
velocity covectors. Their averaged projected field is the actual unforced
fluid on each given smooth prefix. The complete projected fourth-moment
evolution retains mean strain, pressure and noise variation. Paying that
evolution from the original fluid datum remains open. This control family
permits initial depletion on coherent shear and growth on a decaying Beltrami
flow; the latter increase persists across all sufficiently high-frequency
transverse frames. Physical decay and growth of auxiliary fluctuations
are distinct. These conclusions are analytic with exact checks, not new
Lean proofs.

The [material-vorticity comparison](labs/README.md#material-vorticity-covariance-and-the-cost-of-changing-its-noise-frame)
now orders an entire mean-preserving noise family over complete histories.
Transverse phase-pair noise adds a positive source to the material
vorticity's second moment. For the same actual fluid and original law,
that moment dominates the additive-noise one at every time. This concerns
vorticity second moments, a different observation from velocity L4.
A partial covariance correction retains half the memory and restores a
positive share of actual vorticity diffusion. Its nonnegative tensor
stock controls physical enstrophy and has an explicit finite initial bound.
The complete signed strain production is still unpaid for arbitrary data.
An exact coherent history pays both physical and geometric diffusion from
one original stock; it does not settle interacting-parent renewal. These
periodic stochastic and PDE conclusions remain analytic with exact checks.

The [exact-frame comparison](labs/README.md#exact-incompressible-noise-and-the-material-covariance-minimum)
extends this ordering to finite smooth deterministic incompressible frames
whose full vorticity Lie-square operator is exactly the ordinary Laplacian.
It derives the necessary frame identities, even allowing an auxiliary
Lie-drift correction, and makes additive noise the minimum for these
second-moment costs on the same actual fluid history. A rotating frame
can preserve scalar Brownian diffusion while producing the wrong curl
evolution on a decaying NS shear. An additional one-particle diffusion
argument extends the minimum to convex deformation costs, including the
expected operator norm at the inverse label used by the Cauchy continuation
consumer. The comparison is analytic; it gives no original-data deformation
cap and does not cover weighted bridges or spatial suprema inside expectation.

The [old-covariance price test](labs/README.md#old-covariance-memory-and-the-original-heat-strain-payment)
now distinguishes a valid stock from an adequate price. An actual globally
regular unforced family retains large material covariance after its fast
physical vorticity decays. A weak slow parent stretches that memory at a
linear rate. This refutes the specified initial-scale coefficient for a
pointwise energy payment; it does not refute every full-datum allowance.
All strain from the original datum's heat evolution instead has a finite
original-data payment on every smooth prefix, at arbitrary amplitude.
The remaining signed source is the strain generated by the nonlinear
fluid itself. The complete adversarial family pays this remainder with a
uniform allowance, but that argument uses a small Wiener margin.
An original-data payment for arbitrary mutually renewing parents remains
open. The PDE family, uniform remainder and payment are analytic; the
checker certifies their finite coefficients, with no new Lean declarations.

The [generated circular-parent test](labs/README.md#generated-circular-parents-and-a-uniform-nash--fisher-price)
now supplies a uniform Nash--Fisher spatial price, including a whole-space
field version, and an identified first-return payment at every amplitude.
An actual opposite-helicity superposition refutes its transfer to the
merged covariance: the curvature cost cancels while generated pressure
work adds. Two original helicity labels, transported under the same actual
fluid with their cross-covariances retained, restore the first-return price
for arbitrary finite shared-envelope carrier families. The labels are
fixed at the original time; both channels and all physical interactions
remain. A three-profile, one-sign counterexample then refutes the proposed
universal pointwise extension even with initial spectral-spread payment.
The remaining physical obligation is current helicity creation and its
complete signed history, using the existing critical-sector consumer.
A seed-free stock also supplies an integrable initialization on R3.
These new functional, stochastic and PDE results are analytic with exact
coefficient checks, not new Lean proofs.

The [current-spectrum test](labs/README.md#current-spectral-spread-source-renewal-and-a-bounded-physical-correction)
retains the full pressure-projected nonlinear acceleration. A cyclic
three-dimensional first return depletes its source, but another actual
three-dimensional flow increases both current critical storage and source
storage at positive viscosity. Actual time differentiation removes the
source commutator and identifies a signed nonlinear-minus-temporal action
bill. A bounded tangent correction stays within nine times the physical
critical norm. Its full history price remains open; its original energy
discount passes the simultaneous-growth initial check only. These are
analytic identities and local PDE arguments with exact finite checks, not new Lean
or arbitrary-data payment theorems.

The [tangent-payment audit](labs/README.md#tangent-work-paid-regimes-and-the-remaining-concentration-cost)
now bounds the full candidate work for arbitrary current fluid states,
retaining the relation between its two derivative weights. It pays the
small-critical-norm basin and a complete pressure-free calibration from
original data. Positive cost requires a joint high-enstrophy/high-speed
norm regime. The absolute Sobolev bootstrap cannot close for large initial
critical norm at any proposed enstrophy threshold; increasing the energy
discount does not fix that implication. The signed physical history price
remains open. These new estimates and PDE consequences are analytic with
exact finite checks, not new Lean proofs.

The [translation-removal test](labs/README.md#translation-removal-preserves-the-physical-law-but-leaves-deformation-unpaid)
now separates pattern motion from the unpaid deformation. A regularized
translation observation has an exact full-history identity, but removes
the same amount from both actions and leaves their critical difference
unchanged. An invariant three-dimensional odd sector retains simultaneous
critical-norm, source and temporal-action growth while this correction
is zero throughout its smooth history. Translation removal supplies no
new payment for that sector. A whole-space Gaussian NS datum also
shows that splitting the signed acceleration-difference kernel into
positive and negative costs can create infinite far-field bills while
the actual signed work is finite. The original-data reserve remains
open. These are analytic arguments with exact coefficient checks.

The [caloric-projection candidate](labs/README.md#caloric-projection-pays-viscosity-while-retaining-adaptive-parent-work)
gives positive tangent work a favorable signed coefficient. Its auxiliary
heat envelope pays the complete viscosity evolution and critical
dissipation, with a finite initial stock and uniformly bounded derivative
weights on both domains. The full physical nonlinear defect remains.
An actual multiband three-dimensional datum produces positive nonlinear
work at every maximizing heat scale, so a zero nonlinear allowance for
the high-band observer fails. A separate signed parent component has an
original-energy price over every prefix at a fixed coarse scale, at
arbitrary amplitude. Pricing that component separately introduces
switching costs. The joint coarse-history payment below avoids those
variation assumptions; unrestricted fine histories remain open.
These analytic results have exact coefficient and
active-scale certificates, without new Lean declarations. The previous
energy-discounted tangent reserve remains a distinct, unpaid alternative.

The [joint caloric bank](labs/README.md#one-energy-bank-pays-the-complete-joint-coarse-history)
pays the complete signed nonlinear production of the coarse projection
from one nonnegative bank, at arbitrary amplitude on every actual unforced
prefix on both domains. It keeps pressure, shared covariance and generated
parents together. The proof needs neither a small reference solution nor
a bound on the variation of the maximizing scale or projection weight.
An exact one-sided heat-loss estimate makes physical kinetic dissipation
pay the full joint bill. Adding that bank to the candidate retains the
same continuation consumer, with an explicit unpaid fine-scale remainder.
The energy coefficient grows like the inverse square root of the prescribed
heat lag. Actual viscous shears show that this order is necessary for this
bank's nonnegative initial stock. This is not a refutation of other reserves
or regularity. The new payment and PDE examples are analytic, with exact
algebra and active-scale checks; no new Lean declarations are claimed.

The [annular reconstruction test](labs/README.md#annular-payments-do-not-give-a-uniform-instantaneous-critical-reconstruction)
checks the next proposed extension: summing banks assigned to the actual
energy at each scale. Their initial sum is finite, and their exact evolution
retains physical energy influx from other scales. But that sum has no uniform
comparison with the critical norm, even during actual critical-norm growth
in genuinely three-dimensional unforced flows. A repair that keeps the sign
of parent growth passes one example and fails another. Physical NS dilation
also defeats a fixed energy correction to this instantaneous comparison.
The examples retain canonical pressure and generated motion; total kinetic
energy decreases. They refute the stated datum-independent reconstruction,
not a full-datum history bound, the existing reserve with its explicit
critical term, or regularity. A high-frequency packet also increases the
critical norm through transfers inside one band while its net band-energy
influx is zero. The complete signed fine-history price remains open.

The [critical heat-return test](labs/README.md#critical-heat-corrections-expose-the-next-physical-return)
now retains exact joint phases through two nonlinear generations. Its heat
corrections have finite critical bounds on both domains and give a coercive
reserve with an explicit fifth-order bill. Actual cyclic histories initially
deplete that next return; other fully coupled parents reverse its sign during
critical-mass growth. The raw polynomial truncation can also lose positivity.
These analytic results have exact pressure and Fourier checks. A complete
original-data payment remains open; no arbitrary-data regularity or new Lean
certificate is claimed.

The [actual return-crossing test](labs/README.md#actual-unforced-histories-can-cross-from-return-depletion-to-regeneration)
now connects those different signs along one actual forward NS history.
The calculated return starts negative, becomes positive and accumulates
positive work, although the same datum's entire heat forecast stays
negative. Pressure and the changing generated parent are retained; kinetic
energy decreases while critical mass grows. This analytic finite-episode
construction rejects automatic preservation of depletion, while leaving
the full original-data payment open.

The [original-heat price test](labs/README.md#original-heat-can-price-a-signed-bill-without-bounding-the-current-speed)
states an explicit original-data rate whose complete signed comparison
would give continuation. A stronger current-speed substitution fails on
actual flows with slowly decaying generated parents, while their full
signed bill remains favorable. The nonperturbative return crossing above
also has a local payment from its one original reserve. Neither test pays
arbitrary later renewals; that original-data comparison is still open.

The [signed scale estimate](labs/README.md#a-full-signed-scale-payment-and-the-remaining-fine-history)
pays complete episodes below an explicit original-data frequency threshold,
at every amplitude and with all interacting parents retained. The remaining
signed fine-scale history is open. Fine modes alone need not stretch:
an exact unforced shear defeats charging every such mode by the heat rate.

The [heat-age curl/strain test](labs/README.md#heat-ages-retain-a-signed-curl-strain-transfer)
reuses the certified raw geometric cancellation. Smoothing just one factor
does not preserve it: a signed joint heat flux is created on actual
unforced histories. Its full evolution retains pressure and changing
parents. This refutes that cancellation shortcut; the original-data
payment remains open.

The [logarithmic renewal-price candidate](labs/README.md#a-logarithmic-renewal-price-and-the-unpaid-amplification-regime)
specifies a quantitative history restriction which would give an explicit
original-data enstrophy bound. It pays the complete decaying-shear mixing
class, including arbitrarily large amplification. It is unproved for
general interacting three-dimensional flows. The usual cubic estimate
already covers amplification factors up to 2048 for the proposed constants;
the completed numerical archives do not test the additional claim.
A full-pressure calculation also exhibits an actual unforced interval
where enstrophy and stretching efficiency both increase. The remaining
question concerns repeated renewal, not monotone loss of efficiency.
The new norm estimates, reserve implication and local PDE example are
analytic, with exact checks; no new Lean declarations are asserted.

The [alignment-pressure history test](labs/README.md#pressure-turns-aligned-vorticity-and-retains-a-history-cost)
reuses classical material alignment dynamics and the existing certified
separated-pressure estimate. Positive stretching damps the strain component
that rotates vorticity, but actual internal pressure can regenerate it.
An unbounded family has identical initial modal energies and arbitrarily
many matching local velocity derivatives, yet opposite subsequent turns.
The inherited pressure bank pays the input from sources at a fixed
separation. Actual scaled pulses rule out adding an unconditional
logarithmic gain to that energy-only kernel bound. The near-pressure and
viscous histories remain open; the examples are finite actual bursts,
not a composed infinite history or a counterexample to regularity.

The [coupled directional-strain test](labs/README.md#directional-strain-pressure-cancellation-and-a-paid-lower-term)
keeps the longitudinal and perpendicular components together. Its signed
pressure work loses one derivative after integration by parts, while
retaining changes in direction, normalization and boundary flux. The
ordinary kinetic-energy law already pays its lower-order time integral
on every actual unforced prefix. An exact three-dimensional example
nevertheless makes this strain energy grow; a second example also has
increasing enstrophy while kinetic energy decreases. Thus pressure cannot
be absorbed by positive stretching damping and viscosity alone uniformly
in amplitude. A finite original-data allowance remains possible. The
full signed pressure-history estimate would control an explicit enstrophy
continuation criterion, but that estimate is open. The PDE arguments are
analytic, supported by rational Fourier enclosures, with no new Lean claims.

The [joint pressure-response calculation](labs/README.md#joint-pressure-response-and-a-reserve-for-original-geometry)
retains the evolving pressure source alongside the directional response.
Their shared pressure term is a positive contraction, and a nonnegative
joint stock absorbs the direct pressure work and its return together.
The remaining debit is an explicit signed correlation of the actual
pressure-source, transport and diffusion equations. Its arbitrary-data
payment is open. Supporting estimates pay the original heat geometry
and one delayed nonlinear source using finite original-data accounts.
A compact family rules out a uniform response cap from the initial
maximum gradient alone. An exact Taylor--Green calculation retains a
positive generated return after favorable transport is subtracted.
These arguments are analytic, with exact finite checks, not new Lean proofs.

The [relative pressure-stock test](labs/README.md#relative-pressure-stock-and-cancellation-of-reference-diffusion)
refutes the proposed fixed pointwise price for that stock on an actual
planar NS history. Kinetic energy and enstrophy decrease, stretching is
zero, yet the stock initially grows because diffusion changes the pressure
source. A relative stock subtracts the same original heat evolution from
the directional strain and pressure source. Its complete evolution retains
the signed differences of their viscous covariances. Original heat costs
have finite payments, and a bound for the remaining relative source would
control continuation. That nonlinear history bound remains open; the
counterexample refutes neither an integrated original-data allowance nor
regularity. These new field identities are analytic, with exact finite
checks and no new Lean declarations.

The [internal transport test](labs/README.md#internal-transport-and-an-original-data-advected-reference)
also refutes the fixed price for the relative stock, on mean-zero actual
periodic NS histories. A slow shear carries fine cellular geometry through
a stationary heat reference. Vorticity stretching is zero, while the full
nonlinearity still feeds back into the parent shear. A uniform two-scale
energy argument connects the exact positive limiting invoice to actual
solution prefixes. This is a failure of that price, not a singularity or
a refutation of a finite integrated allowance.

A linear Oseen reference retains transport by the original datum's heat
flow and removes this leading false cost. Its full integrated gradient
cost is paid by original energy, enstrophy, viscosity and initial maximum
gradient. The actual nonlinear remainder and coupled pressure history
remain open. The construction is a comparison device; its remainder
retains the full nonlinear NS interaction. The new PDE arguments are
analytic with exact finite checks, rather than new Lean certification.

On the fully three-dimensional cyclic family, the same comparison gives
a positive local geometric law at every finite amplitude and positive
viscosity. The first missing parent feedback is a pressure gradient, so
actual and reference velocity agree through their second time derivative.
The first nonzero correction lowers actual cubic stretching by
`A^6 t^3/16+o(t^3)` relative to the reference. Actual stretching is still
positive. The generated geometry changes, and no repeated or arbitrary-
horizon depletion follows from this initial comparison.

The [complete parent-history calculation](labs/README.md#complete-parent-history-packets-and-the-remaining-critical-cost)
retains the full viscous time dependence of those interactions. Its
sixth-degree contribution is depleting, but the next, eighth-degree
contribution is positive at every positive time. That positive packet
has an exact finite initial-data reserve. These finite contributions
retain an explicit nonlinear remainder; their sum is not asserted to
equal an arbitrary-amplitude solution.

Changing the initial cyclic frequency scales also reverses the actual
local stretching comparison. The entire parent-memory kinetic work still
has an original-data payment on every unforced solution prefix. The
remaining critical obligation is a signed bound for the generated
motion's self-stretching, or for the exact full-history remainder.
Such a bound would feed the existing whole-space and periodic order-one
continuation theorems. Neither the kinetic bank nor the finite packet
payments establish it. These new PDE arguments remain analytic, with
exact finite Fourier and time-convolution checks and no new Lean claims.

The [generated self-stretching test](labs/README.md#actual-generated-self-stretching-and-its-first-burst-payment)
separates the two observations on the same actual cyclic history: its
first mixed correction depletes, while the generated motion stretches
itself. An original-data reserve pays the complete first burst on a
uniform local interval, even at arbitrarily large finite amplitude.
Viscosity alone can underpay this burst; the correlated parent source
pays the additional amount. Later renewals remain open. All mixed
reference contributions also have a complete original-data price, which
leaves precisely the generated self-stretching as the critical obligation.

The [fast-parent transfer](labs/README.md#actual-fast-parent-transfer-and-critical-return-cost)
constructs actual unforced periodic flows in which fast waves generate a
strong slow parent that closes a three-dimensional interaction loop.
The original heat and reference must cross the interface together: the
visible difference can be small while its next internal source remains
nonzero. The generator also builds a large original credit in the proposed
history account. Separately, a critical source-action estimate pays the
number of resolved small-to-large critical-norm returns on every actual
prefix in both domains. Renewals within a persistent supercritical
interval remain open; neither result establishes continuation.

The [fixed critical-history test](labs/README.md#critical-pair-production-and-carried-history-credit)
calibrates a different observer: weighted pair compression of the generated
velocity. Its proposed credit would control the existing continuation
criterion, but nonnegativity along arbitrary histories remains open.
A fixed coupled numerical history changes production sign; viscosity
already pays its sampled positive production, so it does not test the
hard renewal mechanism. An analytic calibration on the previously
constructed actual cyclic flows shows that viscosity alone can underpay
the critical bill at large amplitude. Their correlated source must remain
in the account. Neither calculation pays arbitrary later renewals.

The [source-variation payment](labs/README.md#active-critical-self-return-and-paid-source-variation)
now gives an original-data bank for the actual internal source's entire
weak vector variation on arbitrary solution prefixes in both domains.
Interpolation pays resolved critical changes, retaining phase information.
The source-action derivative in the complete critical-production variation
is therefore paid. The same calculation finds a positive self-return
component on an actual local history, ruling out automatic algebraic
self-depletion. No result yet makes every dangerous stretching renewal
consume a resolved source change; persistent self-production remains open.
These arguments are analytic with exact finite checks, not new Lean proofs.

The [known-parent reduction](labs/README.md#known-parent-feedback-and-the-forced-critical-history-test)
returns the primary attack to the first critical-energy equation. The
actual source is a known linear feedback plus the original reference's
residual; its deformation term has an explicit fractional-kernel bound.
One original-data intrinsic critical-surplus estimate would therefore
close continuation, without first paying a differentiated cubic receiver.
A separate test on the exact imported forced candidate shows that finite
critical force action and even finite vector variation do not imply such
a surplus bound for arbitrary inputs. The unforced coupling must remain
in the admissible histories. These new implications are analytic; the
existing forced obstruction was checked by a targeted Lean audit.

The [energy-neutral control test](labs/README.md#zero-total-force-work-still-allows-critical-amplification)
adds the exact unforced total kinetic-energy law to that adversarial
test. A remote finite reservoir cancels the singular core's external
force work, while the combined force retains finite critical action and
vector variation. The constructed flow is still forced. Its local energy
equation exposes the uncancelled core injection: an exact unforced copy
separated by a persistent vacuum annulus cannot start from rest.
Connected surrounding fluid with genuine boundary flux remains open.
The construction is analytic; the new force has a Lipschitz time
extension, with no globally smooth time extension asserted.

The [unforced critical-cluster test](labs/README.md#actual-unforced-critical-clusters-and-their-original-credit)
tests the intrinsic functional itself. On R3, finite collections of
widely separated actual unforced bursts can have unit total initial
energy and arbitrarily large critical surplus before a prescribed
horizon. All pressure interactions and original references are retained
through a stability comparison. The full original-data allowance still
pays every constructed subprefix; its resources grow with the collection.
This analytic result rejects an energy-only price for that functional,
without constructing infinite renewal in one flow or proving global
regularity. The finite Fourier and scalar checks are exact.

The [critical separated-triad payment](labs/README.md#complete-separated-critical-interactions-and-one-original-parent-clock)
pays a nonperturbative part of that history on every actual unforced
prefix, on both domains. A permutation-invariant selector retains every
receiving role. The critical commutator cancellation lets viscosity pay
the sufficiently separated interactions, with no scale-count loss.
One finite original clock also pays the remaining interactions involving
any prescribed bounded parent frequency. The explicit partial reserve
carries its signed credits across returns. Insufficiently separated fine
interactions still require the arbitrary-history estimate; the stricter
registered full-datum price is unchanged and unproved. These all-frequency
and PDE implications are analytic, supported by exact finite checks.

The [bridge-current test](labs/README.md#actual-fluid-diffusions-and-incompressible-bridge-minimizers)
rules out one proposed optimizer identification. An actual mean-zero
unforced viscous shear has a strictly cheaper Brownian path-law
competitor preserving every joint law `(X0,Xt)`, with divergence-free
label-conditioned drifts. Those density histories do not determine the
Eulerian current. The same failure occurs relative to the original Oseen
reference on an actual reached nonlinear history. Fixing the full current
restores a minimization identity
but prescribes the unknown future velocity. The result is analytic;
other stochastic lifts and Bellman supersolutions for actual compatible
histories remain possible. The intrinsic fine-history price stays open.

The [actual path-action test](labs/README.md#ordinary-tracer-path-action-is-not-coercive-for-the-fine-critical-cost)
also rules out an energy/ordinary-action-only payment on actual unforced
R3 histories. In the accepted unit-energy family, both relative path
entropies against the original Oseen reference tend to zero while the
remaining fine critical cost diverges, with prior credits retained.
Thus bounded tracer-history observations do not supply the missing
scale-sensitive estimate. Full-datum resources, deformation-sensitive
stochastic representations and the registered critical price remain
outside this exclusion. This corollary is analytic, not newly Lean-certified.

The [continuation calibration](labs/README.md#critical-cost-growth-can-coexist-with-small-actual-deformation)
limits how those counterexamples inform the full goal. A specialization
of the accepted actual R3 seed has unbounded intrinsic critical surplus,
but vanishing BKM integral and uniformly small common-noise Jacobian
distortion on its entire constructed short interval. Its initial higher
norms grow. Thus the earlier critical-cost exclusion does not establish
failure of a continuation-level stochastic payment. An original-data
price for either the full critical bill or the correctly weighted joint
vorticity reconstruction remains open. This calibration is analytic.

The [physical vorticity forecast](labs/README.md#physical-vorticity-forecast-and-a-paid-original-pressure-bank)
uses the actual gradient equation to cancel explicit strain-square
production while retaining pressure curvature and mixed diffusion. Its
physical observation subtracts the carried centered covariance exactly.
A bound on this observation controls enstrophy without an inverse matrix
or an assumed continuation to the prescribed horizon. One original
heat/energy bank pays the complete known-parent part on every smooth
prefix. The joint generated pressure and diffusion history remains
unpaid. The full-pressure Beltrami calibration is an already regular
class; it does not establish arbitrary-data payment. These results are
analytic with exact checks, not new Lean-certified theorems.

The [generated-only forecast price test](labs/README.md#a-reached-weak-state-exposes-an-old-reference-charge)
rejects a specified original-coefficient pointwise price on a complete
actual unforced history. An original phase cancels the passive field's
outgoing slow mode; the fluid becomes weak while its heat reference
retains that mode. The positive generated charge cancels favorable
reference work, and physical enstrophy is decreasing. Thus the next
signed price retains every earned reference credit. The general
integrated allowance and arbitrary-data regularity remain open. The
PDE construction is analytic, supported by exact coefficient checks.

`CIVAnalyticSymmetry` certifies propagation of an analytic
vector field's exact core symmetry and equality with the existing angular
mean. `CIVSwirlSource` certifies the logarithmic radial integral and its
decay even for polynomially growing swirl profiles.
`CIVLiftedSwirlSource` identifies the full four-dimensional spatial
integral, including the axis, and derives integrability and local L1
convergence on finite time/axial cylinders. `CIVSwirlSourcePairing` proves
vanishing against the actual axial derivative of compact smooth tests.
`CIVSwirlRescaling` applies these results to the prescribed anisotropic
rescaling of one original swirl field: bounded original circulation
becomes `|R S| ≤ D ε^h`, while polynomial velocity growth is allowed.
The resulting source price is `C ε^(2h) (1 + |log ε|)`, with `h > 0`.
The original circulation and polynomial velocity estimates remain
hypotheses. They are not obtained for arbitrary NS histories here.
`CIVAxisymmetricVorticity` derives the potential-vorticity equation from
the existing Cartesian momentum residual at viscosity one. Pressure
cancels, the incompressibility defect is retained, and a locally identified
force contributes its actual curl. For smooth axisymmetric profiles solving
the unforced equation on a spatial slice, the scalar equation extends to
the axis by continuity. `CIVPotentialRescaling` proves its exact anisotropic
scaling: radial diffusion retains coefficient one, axial diffusion has
coefficient `δ²`, and the residual scales by `λ⁵ δ`. The rescaled scalar is
`-δ² ∂Z B̃ - ∂s Ũ`, with `s = R²/2`; it is not the ordinary vorticity of
the rescaled velocity. Its quadratic swirl source equals the previously
controlled lifted source almost everywhere, including the axis as a null
set. `CIVPotentialLift` constructs the actual smooth lift across the axis
and proves its radial Laplacian and weak drift divergence against all
compact C1 tests. The lifted divergence is the physical divergence defect
minus `2 B`; physical incompressibility retains the latter term.
`CIVLiftedWeakEquation` derives the complete adjoint identity against
arbitrary compact smooth space-time tests, retaining axial viscosity and
the quadratic swirl source. Its unforced consumer starts from the
Cartesian momentum and divergence equations on the prescribed time
domain. Viscosity one and globally smooth profile extensions are explicit
hypotheses. The residual identity retains a nonzero force as a residual;
the physical zero-residual consumer is unforced.
`CIVLiftedTimeControl`, `CIVObservationCost` and `CIVPrelimitObservations`
derive the genuine time derivative of a compact spatial observation and
bound it using only field bounds on the test's support. The bound retains
transport, lifted divergence, radial diffusion, axial viscosity, quadratic
swirl and the equation residual. It requires no uniform time derivative
or second spatial derivative of the scalar.
`CIVPrelimitContinuity` combines that bound with the existing normalized
mollifiers and a local spatial Lipschitz bound. An observation supported
in a ball of radius `r` gives
`|q(t,x)-q(s,x)| ≤ 2 Lq r + Cψ |t-s|`.
Translation leaves the test cost unchanged. Choosing the radius before
the time increment gives one time modulus for the entire rescaled family,
uniform over observation points with a fixed margin inside the bounded
region. Closed time intervals and their endpoints are included. The
unforced consumer uses the original Cartesian equations at the sampled
times and the potential vorticity of that same velocity. The local CIV
bounds, including spatial Lipschitz control, remain hypotheses; they are
not arbitrary-data estimates.
`CIVScalarCompactness` uses the resulting joint equicontinuity and Mathlib's
compact-open Arzela--Ascoli theorem to extract one continuous scalar limit
on the off-axis ancient domain. One strictly increasing subsequence works
on every compact subset, including the closed terminal time.
`CIVRescaledCompactness` applies this to the potential vorticity of the
original unforced velocity. Its Cartesian equations need hold only
eventually on each sampled compact time interval. Smooth extensions bound
the finitely many earlier residuals; they need not be ancient solutions.
`CIVScalarAxisLimit` extends the limit by zero on the null spatial axis.
A uniform scalar bound up to the axis gives local L1 and mean-square
convergence, and more generally convergence of each positive integer
power of the absolute error. It does not assert axis continuity.
`CIVScalarProductLimit` then passes products with uniformly bounded weakly
converging observations: the strong scalar convergence controls the error,
and weak convergence handles the fixed limiting scalar. This is the
product step needed for drift and divergence observations in the adjoint
equation; bounded test weights and weak L2 convergence suffice.
`CIVWeakCompactness` and `CIVWeakFieldLimit` extract actual L2 limits for
countably many fields on one subsequence, retain sharp eventual bounds,
identify their distributional directional derivatives and glue compatible
local representatives into globally measurable fields.
`CIVDriftBounds` derives the complete spatial derivative of the actual
lifted drift from the cylindrical profiles. Its sufficient operator bound
is `4 L` in the product-max norm, uniformly up to the axis.
`CIVDriftCompactness` applies the common extraction to all five velocity
components and their 25 spatial derivatives, refining the already chosen
scalar subsequence. It passes their weighted scalar products and identifies
the five diagonal observations with the actual lifted divergence.
Finitely many early rescalings enter only an auxiliary extraction bound;
the limits retain the original eventual constants.
`CIVWeakSliceTests` constructs one good-time set for all smooth compact
spatial directional tests. Its consumer starts from the actual time-tested
pairings, local integrability of those observations and L2-valid field
slices. A countable dense subset of the L2 test-pair range removes the
test-dependent exceptional times, without assuming time continuity of the
drift. `CIVWeakSliceFields` derives all these hypotheses from the actual
jointly measurable fields, inherited cylinder bounds and space-time weak
derivative tests. Fubini supplies L2 slices and integrable observations;
genuine product tests supply their weak time identity. The drift extraction
now returns the resulting spatial coordinate tests on common good-time sets,
retaining the same fields, subsequence, sharp bounds and scalar products.
`CIVDriftReconstruction` assembles those same five scalar velocity fields
and 25 derivative fields into a measurable vector and continuous linear
matrix. It recovers the genuine prelimit velocity and derivative, and
identifies the diagonal sum with the matrix's basis-independent trace.
The actual limit's cylinder bounds and space-time identities imply the
vector weak derivative for every direction on common good-time sets.
A countable cylinder cover extends that identity to the full spatial
domain, with each test's entire support contained at the same time.
The product-max norm and its dimension constants remain explicit.
`CIVHilbertCoordinates` transports that same vector and derivative into
an actual Hilbert product, with the pushed-forward original Haar measure
and both norm-equivalence constants. It preserves the matrix trace, the
weak derivative, the compact-C1 divergence identity and the adjoint scalar
equation with its selected diffusion directions. The comparison theorem's
selected divergence agrees almost everywhere with the original matrix
trace on every valid slice. No axial diffusion or zero-divergence
assumption is added. The equation-transport consumer requires the source
weak equation explicitly; compactness alone does not supply it.
`CIVDriftSobolevLimit` derives global spatial slice bounds from the same
countable cylinder cover, provided the inherited constants are uniform
in the spatial boxes. It derives local integrability of the reconstructed
vector and matrix and supplies the existing comparison theorem's local
Sobolev-data hypothesis in the transported Hilbert space. No independent
weak derivative witness or global spatial bound is assumed instead.
Local profile construction and the original component estimates remain
separate formal steps.
`CIVCurlForcePairing` now certifies the amplitude-only price for the
normalized curl source. For radial force `R B` and axial force `U`,
`|R B| <= K` and `|U| <= delta K` give
`|integral G phi| <= K (delta^2 C1(phi) + delta C2(phi))`.
The inverse-radius costs are integrable through the lifted axis, and the
test need not be radial. A smooth regularization proves the exact radial
integration-by-parts identity; it does not assume absence of an axis
source. The two adjoint terms cancel for a constant axial force.
`CIVCurlForceRescaling` identifies this source with `lambda^5 delta`
times the actual Cartesian azimuthal curl divided by radius. The original
Cartesian momentum residual and incompressibility at the constructed
sampled points produce the almost-everywhere force matching needed by
the observation consumer. Smooth cylindrical profile extensions and the
local momentum identities remain explicit hypotheses.
`CIVCurlForceObservations` replaces a pointwise bound on the curled
residual with this weak price in the actual observation derivative and
increment estimates. It also proves vanishing of the complete space-time
force distribution as `delta` tends to zero. Force amplitudes need be
bounded only on each test's support; no uniform space or time derivative
bound on the force family is used. Uniform test costs follow from common
compact support and derivative bounds, with the weights anchored to the
physical axis.
`CIVCurlForceCompactness` turns the force-inclusive observation bound into
time equicontinuity and one compact-uniform scalar subsequence on the
off-axis ancient domain, including its terminal time. Each cylinder may
discard a different finite initial prefix; those early smooth fields need
not satisfy an ancient equation. No pointwise bound on the curled force
or uniform force derivative is required. The same existing normalized
mollifiers and compact-open extraction are reused. The resulting scalar
and subsequence have the interface used by the existing strong/weak
product limits.
`CIVScalarWeakLimit` derives convergence of the complete surviving adjoint
integrand from those same weak L2 observations and the strong scalar
limit. Its velocity and divergence use the same five velocity and 25
derivative components, with the divergence identified as the actual
matrix trace. All prelimit and limiting tested integrals are finite;
independent flux limits are not assumed.
`CIVScalarSourceLimit` splits the literal tested equation into the
surviving terms, axial viscosity, quadratic swirl flux and computed
residual, with their actual signs. Axial viscosity disappears with
`delta^2`; force amplitudes remove the residual even if force matching
and bounds hold only eventually on each test support. Decay of the
normalized circulation `R^2 F`, together with the stated local swirl
bound, removes the swirl flux. The circulation decay is an explicit
physical input here; the robust prelimit barrier is not proved by this
consumer or replaced by an unforced circulation assumption.
`CIVCirculation` derives the actual angular equation from Cartesian
momentum at the constructed physical sample. Axisymmetric pressure cancels.
The normalized circulation is `R^2 F`, exactly `delta` times the original
Cartesian angular momentum. Its operator has radial diffusion, axial
coefficient `delta^2` and the singular radial drift `1/R`; its torque source
is bounded by `delta lambda^3 |force| R`, with no force derivatives.
`CIVCirculationComparison` proves comparison on a finite radial--axial
rectangle, including its axis and terminal-time faces. The singular radial
coefficient is evaluated only at an interior positive maximum, where the
first derivative is zero. `CIVCirculationBarrier` combines a decaying
remote-past linear barrier with a growing quadratic barrier. It proves
comparison for both signs and provides a consumer starting from the actual
sampled Cartesian momentum equation and force amplitude.
`CIVCirculationLimit` derives pointwise circulation decay from these actual
finite-cylinder estimates. The velocity, pressure and force profiles may
depend on the rescaling index. A single globally smooth extension across
the candidate singular time is not required. The fixed-profile theorem is
retained as a corollary. Each fixed rectangle may discard its own finite
prefix; no finite-index ancient equation is assumed. The remote time and
positive quadratic parameter are fixed before taking the rescaling limit.
Their subsequent removal uses the strict gain `T^(-h) -> 0`. The same
profile and radial weight supply the existing lifted swirl-flux consumer,
including tests crossing the axis. The full swirl and drift bounds and
eventual sampled-domain momentum/force bounds remain explicit inputs.
`CIVActualScalarEquation` derives the limiting tested equation, rather
than assuming it as a compactness input:
`q_t + div(B q) = Delta_X q + d q`.
Radial diffusion survives and the actual lifted divergence `d` is retained.
Cartesian force norms produce the normalized amplitude bounds, and
literal Cartesian momentum identities produce joint almost-everywhere
force matching at the constructed anisotropic samples. The equation is
proved for the same selected scalar and drift observations under the
component, circulation-decay and force hypotheses above. These are the
source equation data needed by the existing Hilbert-coordinate and
comparison consumers; their remaining physical producers are separate.
`CIVAngularMean` proves the exact convective decomposition for the existing
co-rotating vector mean. The same derivative conjugation removes both mixed
terms and retains the joint fluctuation interaction. `CIVAngularEquation`
identifies the time, viscosity and pressure terms of that same mean and
its actual force `-P_ang((w.grad)w)`. Physical three-dimensional divergence
commutes with the mean; this does not set the later lifted divergence to zero.
`CIVLocalCutoff` constructs smooth extensions supported inside the original
open cylinder. `CIVAngularLocal` transfers the actual equation and force
back to the original local flow, requiring spatial C1 pressure only on
the current slice, with no time derivative of pressure. Its consumer starts
from original local momentum and an almost-everywhere bound on the exact
weighted C1 sum. Local continuity justifies the pointwise force price
`|F| <= epsilon^2/(s sqrt(s))`, `s=-t`. At a parabolic time sample the same
force has the cubic normalization required above. The original mean and
its force are locally equivariant, and original incompressibility gives
incompressibility of this same mean. Viscosity is normalized to one.

`CIVOriginalRescaling` puts every fixed closed rescaled rectangle inside
the original physical cylinder eventually, with the rectangle fixed
before the index is chosen and with a positive boundary margin for its
centres. Both strict inequalities `0 < h < 1/2` have distinct roles:
`delta` and the physical axial scale must tend to zero. The SAME local
unforced equation and exact essential weighted-defect bound then give
`lambda^3 |F| <= epsilon^2/(b sqrt(b))` throughout that rectangle.
The constant is independent of its radius and time depth. The lifted
weak-force sample is identified with that same physical sample.
`CIVComponentRescaling` transfers genuine component derivatives through
order two, including both mixed orders and swirl. Its inputs are the
original local Cartesian C2 field and the full anisotropic component
bounds; radial velocity has amplitude `lambda`, axial velocity and swirl
have amplitude `lambda delta`. No derivative array is postulated for a
separately chosen rescaled field. Local equivariance supplies the actual
mean swirl's zero trace on the axis.
`CIVSwirlAxisBound` derives the required coefficient bound for swirl
divided by radius from its first radial derivative and zero axis trace.
For reconstructed smooth profiles it gives the local squared-coefficient
bound, including the axis, consumed by the existing quadratic swirl-source
limit. The reconstruction must agree with the actual swirl on a
neighbourhood; pointwise value matching alone is insufficient.

`CIVCompactIntegral` adapts the compact-parameter integration lemmas from
Armstrong--Vicol's [angular-mean smoothness proof](https://github.com/scottnarmstrong/CIVAxisymmetric/blob/9f539dc7bf7ddd414d3ef81df539e1bef229f681/CIV/Setting/AngularMeanSmooth.lean),
with attribution and the [Apache license](licenses/CIVAxisymmetric-LICENSE).
It imports no external CIV or CKN solution predicate. `CIVAngularSmooth`
uses these lemmas to derive local smoothness of the SAME angular mean and
nonlinear internal force from smooth original velocity. The actual local
momentum equation identifies the force on an open neighbourhood, retaining
the derivatives needed by curl matching. Spatial C1 pressure on each slice
suffices; no time regularity of its gauge is required.
`CIVSmoothAxisDivision` constructs smooth division by signed radius by
integrating an actual radial derivative. It reconstructs the original
component, agrees with its derivative on the axis and preserves the
evenness of the quotient of an odd component.
`CIVMeridianProfiles` applies it to the original local equivariant fields.
Equivariant smooth extensions are constructed by a physical cutoff and the
existing mean; no extension is assumed to satisfy NS outside its original
domain. The radial and swirl coefficients of the actual mean and force
are smooth through the axis, even in signed radius, and reconstruct the
Cartesian meridian components. All three original components retain local
smoothness. This supplies local regularity, not a uniform bound on higher
derivatives of the internally generated force.
`CIVLocalCutoff` also constructs an extension on a whole compact inner
time cylinder, with agreement on a larger open neighbourhood. The original
point-neighbourhood constructor is retained as a corollary.
`CIVPrelimitExtensions` uses physical windows
`[-r^2/2, -lambda_n^4]` and a fixed inner spatial ball to construct one
sequence of globally smooth representatives. Every fixed rescaled
rectangle eventually lies in their agreement regions, including all
boundary faces. The theorem retains the whole inner physical-cylinder
coverage. Original velocity, its angular mean and its internally generated
force agree on neighbourhoods. Actual unforced momentum and physical
incompressibility transfer there, and the same force has cubic price
`epsilon^2/(b sqrt(b))`. Pressure remains the original spatially C1 pressure
on each time slice. No equation is imposed outside those agreement regions
or across the candidate singular time.
`CIVPrelimitComponentBounds` transfers the full original CIV C2 component
bounds to this SAME supplied family, using the actual normalized germs
and their derivatives. Swirl, both mixed derivative orders and the original
constant are retained. It does not select a separate family for geometry.
`CIVPressureGauge` constructs a smooth pressure from the velocity's
negative zero-pressure momentum residual, by a spatial line integral.
On an actual unforced ball it equals the original pressure minus its
value at the centre, requiring only spatial C1 regularity of that original
pressure. Its harmonic part is retained. The scalar angular mean is
smooth and rotation invariant.
`CIVPrelimitPressure` applies this construction to the same supplied
velocity family, using its whole inner physical-cylinder coverage. The
full and mean momentum equations hold on eventual sampled neighbourhoods;
the mean force remains that family's actual internal force. The pressure
construction supplies no additional terminal suitability or integrability
claim for the new gauge.
`CIVHarmonicPressureExample` certifies the local unforced, incompressible
history `u = t^2 e_z`, with pressure `-2 t z + a(t)` for any time-only gauge.
The constructed pressure retains `-2 t z`. This spatially uniform example
has infinite whole-space energy; it tests the pressure reconstruction.
`CIVActualCirculation` derives the raw meridian equation from the existing
Cartesian swirl identity and the actual rotation-generator identities.
`CIVRawCirculationRescaling` identifies its normalized source with the
same Cartesian torque: a bound `lambda^3 |F| <= K` gives source at most
`delta K R`. Neither step assumes a global smooth radial-energy profile.
`CIVActualCirculationLimit` applies the finite-cylinder barrier to these
actual mean fields, retaining both signs, the axis trace, all boundary
faces and the fixed-cylinder order of limits.
`CIVOriginalCirculation.original_mean_circulation_tendsto_zero` supplies
every premise from the original local unforced velocity, spatially C1
pressure, full CIV component bounds and exact essential weighted defect.
It constructs the shared prelimit family and proves pointwise vanishing
of the original mean's normalized circulation along every admissible
anisotropic zoom. This circulation step needs a finite defect bound;
smallness is reserved for the separate return to full-fluid regularity.

`CIVRawPotentialVorticity` constructs the actual scalar directly in
signed-radius coordinates. If `V = lambda v_r` and `W = lambda delta v_z`
at the physical sample, then
`q = (delta^2 partial_Z V - partial_R W)/R` has the actual derivative-valued
axis trace and equals `lambda^3 delta (omega_theta/r)` at that sample.
Parity and the full second derivatives control division by radius.
`CIVActualPotentialBounds` transfers the original full CIV bounds to this
SAME supplied family, including its axis values. On every fixed strip
`t <= -b`, the eventual scalar bound is
`C [b^(-(3/2-h)) + b^(-(3/2+h))]`, independent of the chosen spatial radius.
Neighbourhood agreement preserves the scalar and its axis trace.
`CIVRawScalarSources` uses continuous raw-radius lifts to prove vanishing
of the compact axial-viscosity and quadratic swirl pairings. The first
retains the actual `delta^2` factor. The second uses actual circulation
decay and a first radial derivative to dominate swirl divided by radius,
with bounds allowed to hold only eventually on each fixed compact set.
No global smooth radial-energy representation is assumed.

`CIVActualMeridianMomentum` differentiates the actual rotation-generator
identity to determine the angular Hessian. It derives both meridional
momentum components, retaining centrifugal swirl, pressure and the
curvature terms in the vector Laplacian. `CIVRawMeridionalCurl` takes
their genuine curl in smooth signed-radius coefficients. Pressure cancels
by Schwarz's theorem, and the physical divergence defect remains visible.
`CIVActualPotentialEquation` identifies those coefficients and Q with the
same Cartesian velocity and derives its classical potential-vorticity
equation off axis from actual momentum and incompressibility.
`CIVRawPotentialRescaling` transports that equation through the raw
anisotropic sample. Radial viscosity stays one; axial viscosity is
`delta^2`. The force is exactly `lambda^5 delta curl(F)_theta/r` at the
physical sample, not an independently prescribed scalar source.
`CIVPrelimitPotentialEquation` supplies the equation, physical cylindrical
incompressibility and force-amplitude price together for the SAME
exhausting family, from the original local unforced fluid and its exact
essential weighted defect. Canonical mean pressure and the actual internal
Reynolds force are retained. No uniform force-derivative bound is assumed
or concluded. A finite defect bound suffices for this preterminal step;
the separate full-fluid regularity target retains its smallness condition.

`CIVOffAxisProfiles` constructs a common smooth radial-energy extension
for each fixed compact off-axis test. It reconstructs the actual raw
observations on open neighbourhoods of that support; no smooth square-root
composition at zero or cutoff-independent extension derivatives are
assumed. Every compact off-axis support supplies a strict positive
threshold. `CIVOffAxisTransport` proves that genuine first and second
derivatives, the complete scalar operator and physical cylindrical
divergence commute with this construction.
`CIVRawLiftEquation` identifies the trace of the actual lifted drift's
derivatives and derives the tested weak identity for arbitrary compact
off-axis tests. Physical incompressibility leaves divergence `2 V/R`.
`CIVActualMeanWeakEquation` obtains that identity from the same actual
mean velocity, canonical mean pressure and internal Reynolds force.

`CIVRawCurlForce` reconstructs both force components from one Cartesian
force and identifies their source with the actual normalized curl. The
weak price is `K (delta^2 axialCost + delta radialCost)` from the cubic
amplitude `lambda^3 |F| <= K`; no force-derivative bound appears.
`CIVActualCurlForceLimit` proves vanishing of the normalized curl-force
distribution in space-time on each fixed off-axis test. Bounds may hold
only eventually, and all prelimit source pairings are finite. It derives smoothness and
equivariance for the internally generated force from the same velocity.
`CIVPrelimitWeakEquation` combines these results for the SAME supplied
exhausting representatives of the original local unforced fluid, using
its original spatial pressure regularity, incompressibility and exact
essential weighted defect. Its tested PDE and actual curl-force limit are
conclusions, not independent scalar or force histories.

`CIVAxisCutoff` and `CIVAxisResidual` adapt the Armstrong--Vicol cutoff
argument to the actual time-first Euclidean lifted coordinates, with
attribution and the pinned source revision. Four-dimensional radial Haar
volume costs `epsilon^4`; derivatives of the compact test cost at most
`epsilon^-2`. The resulting near-axis adjoint residual is bounded by
`C epsilon^2`, including the nonzero divergence term.
`CIVActualLiftBounds` derives the common scalar, drift and trace bounds
from the original full mean C2 geometry. One constant and one finite
discarded prefix work for **every** small cutoff. The residual estimate
differentiates only the test; its coefficient bounds come from the original
mean geometry. No force derivative is priced.
`CIVPrelimitScalarSources` combines the original mean's circulation decay
with neighbourhood matching and the actual derivative bounds to remove
both complete compact axial-viscosity and quadratic-swirl pairings,
including tests crossing the axis.
`CIVAxisRemoval` proves linear splitting and the final order of limits:
rescaling index first at each fixed cutoff, then cutoff to zero.

`CIVOriginalScalarResidual` combines the actual tested PDE, amplitude-only
internal curl-force limit, both scalar-source limits and the uniform axis
estimate. Its complete scalar residual tends to zero against **all**
compact smooth tests in each fixed negative-time cylinder, including
tests meeting the axis. It constructs one exhausting original-fluid
representative family before any test or cutoff is chosen. All prelimit
pairings are finite. No independent scalar equation, prescribed force,
terminal extension or global energy-coordinate representation is assumed.

`CIVRawWeakDivergence` removes the axis for the actual spatial
weak-divergence identity against compact C1 tests. The cutoff derivative
sees only the radial drift `-B X`: its factor `X` pays the inverse cutoff
scale, giving the bound `2 C_bump |B|`. A compact continuous majorant
justifies dominated convergence. No additional fluid or force derivative
is required.
`CIVPrelimitWeakDivergence` derives both spatial and space-time identities
for the same original-fluid representatives and the same trace `-2B`.
One eventual index prefix covers all times and compact C1 tests in a
fixed cylinder. Fubini is applied only after proving integrability.
These identities are localized to the original-fluid agreement region;
the representatives need not be incompressible outside it.

`CIVRawScalarLipschitz` adapts the quotient and coordinate-edge argument
from the pinned [Armstrong--Vicol source](https://github.com/scottnarmstrong/CIVAxisymmetric/blob/9f539dc7bf7ddd414d3ef81df539e1bef229f681/CIV/Zoom/OmegaLipschitz.lean),
with attribution. `CIVActualScalarLipschitz` derives its inputs from the
same original mean's full C2 bounds, retaining both mixed derivative
orders. On `t <= -b` and `R >= rho > 0`, the eventual scalar Lipschitz
constant is `2 C (1+b^(-2)) (2/rho+1/rho^2)`. The actual radius map is
one-Lipschitz, so this also controls the four-dimensional radial lift.
No uniform third derivative or scalar gradient at the axis is assumed.

`CIVRawScalarCompactness` transports the complete raw equation and its
amplitude-priced force into the existing time-control interface using a
constructed common coordinate extension on each observation ball. The
extension may vary between balls; the observed scalar sequence does not.
`CIVActualScalarCompactness.actual_scalar_compactness_of_extensions`
supplies every input from original local unforced NS, the exact essential
weighted defect, the full CIV C2 bounds and the same exhausting family.
For each fixed negative terminal time it extracts one subsequence on
**all** off-axis compact sets, including that terminal time. It also
concludes local L2 membership of the same scalar limit and vanishing
of every positive integer error moment on compact sets crossing the axis.
`CIVRawScalarAxisLimit` proves that passage using original bounds through
the axis and compact domination of the finite early prefix; it asserts
no continuity of the limit on the axis.
`CIVRawScalarProductLimit` reuses the existing strong/weak argument for
bounded observations converging weakly in L2 on the **same** subsequence.
The original CIV constant remains an assumed evolving-mean bound.

`CIVRawDriftCompactness` extracts the five actual raw drift coordinates
and the correction `d = -2B = 2V/R` together, on one refinement of the
scalar subsequence. The raw observations are continuous through the axis;
the earlier representatives enter a finite extraction bound. The limits
retain the sharper eventual original bounds. Local representatives agree
almost everywhere on overlaps and are glued into measurable fields before
forming products. The weighted raw scalar-product consumer retains bounded
measurable test weights on this same refinement.

`CIVRawDriftWeakLimit` passes actual incompressibility to the limiting
space-time identity against compact C1 tests through the axis. Its correction
is the same sixth observation. `CIVRawScalarWeakLimit` combines strong scalar
convergence with all six joint products to identify every surviving adjoint
term. Integrability is proved before exchanging sums, integrals or limits.
`CIVActualDriftCompactness.actual_joint_compactness_of_extensions` constructs
these limits, products and both tested equations directly from the original
local unforced fluid and the same exhausting representatives. For any
prescribed countable family of compact sets below a fixed negative terminal
time, one joint subsequence works for all observations and tests. Their
coefficient bound is independent of the spatial compact region. The scalar's
compact-uniform convergence off the axis and strong integral convergence
through it are preserved on every compact set below that terminal time.
No independent force, scalar PDE, global energy-profile representation or
derivative bound for an auxiliary axis-cutoff extension is assumed.

`CIVRawDriftDerivative` transports the actual first spatial jets through
one local coordinate extension and reuses the existing `4M` operator bound.
The resulting bound contains no extension threshold or lower radius.
`CIVRawDerivativeObservations` defines the 25 genuine off-axis derivative
observations, with measurable zero values on the axis. A continuous
fixed-representative price gives their finite compact bounds without
assuming continuity of these derivative observations on the axis.
`CIVRawDerivativeWeak` proves integration by parts through the axis for
each coordinate and derivative. The differentiated cutoff is paid by the
four-dimensional radial tube volume, giving a sufficient `O(epsilon^2)`
near-axis estimate. Integrability is proved before removing that cutoff.

`CIVActualDriftDerivative.actual_drift_derivative_bound_of_mean_germs`
derives the bound `4 C (1+b^(-2))` on `t <= -b < 0` from the original
mean's full C2 data and the same representative germs. The actual zero
radial-velocity trace pays `B = -V/R`. One eventual prefix covers all
25 observations, points and times on the fixed cylinder, independently
of radius. Its companion `actual_derivative_identity` concludes their
genuine spatial weak derivative identities through the axis.

`CIVRawDerivativeCompactness` extracts all 25 measurable derivative
observations on one refinement, simultaneously over countably many compact
regions. Fixed-representative compact bounds control the finite early
prefix; the glued limits retain the sharper eventual bounds.
`CIVRawDerivativeLimit` passes the actual row identities to the existing
drift and this constructed matrix, with integrability of both summands.
The strengthened `actual_joint_compactness_of_extensions` constructs this
matrix on the **same final subsequence** as its scalar, drift, trace and
products. All previous convergence and both tested equations are retained.
The derivative bound is independent of the spatial compact region.

`CIVRawDriftSobolevLimit.ae_hasWeakFDeriv_of_joint_limits` connects these
joint identities to the existing countable-test reconstruction. Under its
explicit cylinder-cover hypotheses, one set of good times handles every
spatial direction and every supported smooth test for this same drift and
matrix. It does not select unrelated derivative fields or time slices.

`CIVRawObservationRelations` retains the exact radial drift relation,
identifies the full diagonal derivative sum with actual lifted divergence
off axis, and keeps the scalar-curl error `delta^2 V_Z X/R`. Since
`|X_i|/R <= 1`, its bound has no inverse-radius loss. The original normalized
component bounds pay `V_Z`, so the error vanishes on every fixed cylinder.
The axis is used as a null set in the limit passage, rather than assigned
pointwise derivative or trace identities there.
`CIVRawLimitCompatibility` passes these relations to the same weak limits;
strong L1 scalar convergence suffices for its curl passage. The strengthened
original-fluid constructor now also concludes, locally almost everywhere
on every prescribed compact set, `b_X = (d/2)X`, `trace(g) = d` and
`D_X W = -X q`. Original incompressibility is used only on the representatives'
actual matching neighbourhoods. All previous outputs and hypotheses are
retained; no independent trace, curl relation or derivative matrix is assumed.

`CIVRawScalarAxisLimit.ae_abs_le_zeroExtension` exposes the sharp essential
scalar bound inherited from the actual eventual bounds. The joint constructor
retains this bound as well as its earlier L2 conclusions.
`CIVAncientCylinders` constructs compact observation cylinders exhausting
all space below a fixed terminal time, with open time interiors covering
every strictly earlier time and compact spatial set.
`CIVRawComparisonInputs` obtains the comparison theorem's global spatial
Sobolev data on common good-time slices. Its selected divergence equals
the same retained trace. The actual space-time scalar equation is changed
to iterated integrals using its proved integrability, then transported
with the same spatial measure and the four radial diffusion directions.

`CIVActualComparison.actual_scalar_abs_comparison` constructs the exhausting
representatives and this entire comparison package directly from the
original local unforced fluid, full CIV mean C2 bounds and exact essential
weighted defect. No independent cylinder cover, scalar equation or derivative
bound is supplied. The actual scalar's compact-uniform convergence and both
drift/derivative weak observations use one subsequence; the radial, trace and
curl relations remain. Its limiting potential scalar satisfies sharp
essential comparison from almost every earlier time to almost every later
time. This is comparison for the partially diffusive limit, not a maximum
principle for the original fluid's vorticity.

`CIVActualScalarDecay` passes the original spatially uniform coefficient
bound to this same scalar on singleton compact observations. The finite
discarded prefix may depend on the point; the limiting bound has no
spatial-radius parameter. All its time powers decay under `0 < h < 1/2`,
giving uniform spatial smallness in the remote past. The source index
limit is taken first at each fixed ancient time.
The strengthened `actual_scalar_abs_comparison` now combines this produced
decay with the existing ancient comparison theorem and concludes that the
same scalar vanishes. Continuity is used only off the spatial axis; a
sequence approaching the retained upper time from below proves its zero
trace there. No independent past-decay norm or new subsequence is assumed.
All previous actual source, comparison, trace and curl outputs remain.

`CIVFiniteRadiusRigidity` gives a quantitative prelimit form of the
meridional rigidity step. Small radial variation and a second axial
derivative bound control the axial derivative; actual incompressibility
and bounded radial velocity supply the remaining constant. Its price
retains an inverse outer radius, as required by affine compressing fields
on a finite tube. No uniform third derivative enters.
`CIVCompressionLimit` fixes the outer radius, axial interval and inner
axis cutoff before using the same scalar subsequence. No velocity limit
or pointwise upgrade of weak derivative convergence is needed.
`CIVActualCompression.original_meridional_depletion_subsequence` obtains
uniform depletion of all four normalized meridional quantities for the
original angular mean on every fixed finite radial interval, at the
specified negative time. Original fluid, full CIV C2 and exact weighted-C1
defect hypotheses are unchanged. One subsequence works for all those
radius intervals, including the axis. Neighbourhood agreement retains
the actual radial-coefficient derivative there.
`normalizedMeridionalSize_eq_scaled` identifies the observer as ell squared
times the physical axial derivative, radial coefficient, radial derivative
and axial derivative of radial velocity at the sampled point. The latter
term retains its additional axial scale factor before this identification.

`CIVRecedingEquation` derives the receding-axis density equation from the
same mean momentum, actual internal force and physical incompressibility.
Its scalar is the translated numerator `Theta = delta^2 V_Z - W_R`,
not the finite-axis potential scalar evaluated on a fixed-radius box.
`CIVRecedingGeometry` proves the moving physical-domain cover from a
Cartesian bound on the full center and the shrinking physical offsets.
`CIVPrelimitPressure` reconstructs the canonical pressure on that same
inner domain, including moving observation points.
`CIVRecedingWeakEquation` tests the equation in ordinary two-dimensional
meridional measure. Radial diffusion has coefficient one; axial diffusion
retains `delta^2`. The curvature flux, swirl flux and both internal-force
components remain explicit before taking limits.
`CIVRecedingPrices` bounds the same scalar and its first spatial
derivatives using only the original mean C2 bounds. Curvature and swirl
have inverse-distance prices as the axis recedes; the curl force needs
only its actual amplitude.
`CIVRecedingWeakPrices` assembles all five error terms into a compact-test
price tending to zero. `CIVRecedingWeakSource.exists_actual_receding_weak_source`
obtains the domain, full component bounds and this vanishing weak residual
directly from one original local unforced fluid, with one family of smooth
representatives. Each compact cylinder is fixed before its index prefix,
which works for all tests supported there. No independent scalar equation,
force or uniform force-derivative estimate is an input.

`CIVRecedingTimeControl` differentiates compact spatial observations in
ordinary meridional measure. `CIVRecedingObservations` pays their complete
time rates from the same scalar and flux amplitudes. No uniform scalar
time derivative or force derivative is assumed.
`CIVRecedingContinuity` combines those rates with the original spatial C2
bounds and the existing normalized mollifiers. A fixed observation point
has one time modulus for the whole retained source tail, including closed
time endpoints.
`CIVRecedingScalarCompactness` extracts one strict scalar subsequence on
every compact subset of the full translated ancient domain, including its
negative terminal time. Each finite early prefix uses smoothness only.
`CIVRecedingScalarDecay` retains the actual derivative weights: the same
limit is bounded by `C [(-t)^(-(1-h)) + (-t)^(-(1+h))]`, uniformly in space.
Both powers decay in the remote past under the stated anisotropy range;
the coarse compactness bound would not provide that decay.
`CIVActualRecedingCompactness.original_receding_scalar_compactness` derives
this scalar limit, its uniform past-smallness and the vanishing tested
residual from the original unforced fluid. Source data and scalar limit
use the same representative family and subsequence.
`CIVRecedingDriftCompactness` extracts both actual drift components and
all four first spatial derivatives together on a refinement of that
scalar subsequence. Compatible local representatives are glued before
forming products. Finite early prefixes affect extraction bounds only;
the limit retains the sharp eventual original-field bounds.
`CIVRecedingScalarProducts` proves strong local scalar convergence in
every positive integer moment and its joint products with the weak drift,
including bounded measurable weights. Its extension changes only times
above the chosen terminal time; no spatial axis is removed.
`CIVRecedingJointLimits` retains these choices on one common refinement.
Actual integration by parts identifies all four derivative rows.
`CIVRecedingDivergence` derives the actual correction
`V_xi + W_Z = -V/(a_n+xi)`, pays it on each fixed cylinder, and proves that
the same limiting rows have zero trace and the same drift has zero weak
divergence.
`CIVRecedingScalarEquation` passes the complete actual residual to the
weak equation `Theta_t + div((V,W) Theta) - Theta_xixi = 0`, retaining only
radial diffusion. `CIVActualRecedingLimit.original_receding_joint_limit`
obtains that equation, compatible drift and rows, compact scalar limit
and uniform remote-past decay from the original unforced fluid with the
same source hypotheses. No independent limiting equation or derivative
matrix is supplied.
`CIVRecedingDriftReconstruction` reconstructs the two components and the
actual derivative matrix, retaining finite operator bounds and its true
trace. `CIVRecedingSobolevSlices` derives one common set of Sobolev time
slices for every spatial direction and test. A countable cylinder cover
retains these rows on the full translated plane.
`CIVRecedingHilbertCoordinates` transports those same fields and the
actual Haar measure to a two-dimensional Hilbert space. The matrix is
conjugated, its trace is preserved, and only the single radial diffusion
vector is transported.
`CIVRecedingComparisonInputs` supplies the existing Sobolev comparison
contract and proves that its selected divergence is zero from the same
actual rows. `CIVRecedingComparisonEquation` establishes integrability
of the compact pairings before Fubini and identifies the transported
adjoint equation with that selected divergence.
`CIVRecedingScalarVanishing` applies partial-diffusion comparison and the
original uniform past-smallness to the same scalar; continuity recovers
all spatial points and the negative upper-time trace.
`CIVActualRecedingComparison.original_receding_scalar_vanishes` derives
compact-uniform convergence of the actual translated numerators to zero
from the unchanged original-fluid hypotheses. No comparison inequality,
independent drift, assigned matrix, scalar equation or extra decay is
assumed.

`CIVRecedingFiniteRigidity` uses a mean-value point of the bounded radial
velocity on a long fixed interval, the true cylindrical divergence and
an axial finite difference to control compression across that interval.
`CIVRecedingCompressionLimit` combines that estimate with the same
vanishing numerator and original C2 bounds. The interval and axial
increment are fixed before taking the source limit.
`CIVRecedingPhysicalObservers` identifies all four resulting observers
with ell squared times the original physical meridional quantities.
The last observer retains its axial scale factor, delta times V_Z.
`CIVActualRecedingDepletion.original_receding_meridional_depletion_subsequence`
returns this uniform four-term smallness to the original angular mean,
on every fixed translated rectangle and one strict subsequence. Its
original-fluid hypotheses are unchanged; neighbourhood agreement
preserves the genuine physical derivatives.

`CIVMeridionalPointLimits` preserves the same physical centers while
splitting their normalized axis distances into a bounded subsequence
or a receding sequence. The finite-axis identity includes the true axis
coefficient and matches the receding physical observer.
`CIVMeridionalSmallness.original_uniform_meridional_smallness` then gives
uniform o(1/(-t)) decay of the four physical compression quantities of
the original mean on every closed inner ball. Its actual late-point
contradiction uses the square-root time scale and adds no terminal
extension, regular surrounding annulus or point-regularity hypothesis.

`CIVAngularCurl` identifies the curl of the actual vector mean with the
mean of the original curl, rotating both derivative indices.
`CIVAngularStretching` cancels the two linear vorticity cross terms
while retaining the quadratic fluctuation term and the full
fluctuation-strain term. `CIVAngularIntegral` proves preservation of
physical ball integrals and the weighted enstrophy contractions using
volume-preserving rotations and Fubini. The spatial cubic decomposition
has coefficient one for every continuous rotation-invariant cutoff.
`CIVLocalAngularStretching.weighted_stretching_integral_split_on_cylinder`
returns that exact identity to the original locally smooth velocity,
its own angular mean and its genuine vorticities on every inner ball.
The extension used for differentiation is not a global fluid solution.
Individual fixed coordinate derivatives are not commuted with the mean.
`CIVAngularTensor` proves exact orthogonality of the complete derivative
tensors, retaining both rotating indices in their physical Frobenius
pairing. `CIVWeightedAngularTensor` carries this identity through
weighted spatial integration.
`CIVLocalAngularTensor.vorticityGradient_contractions_on_cylinder`
then gives both mean and fluctuation vorticity-gradient energies at most
the original energy on every inner ball of the actual locally C2 fluid.
The coefficient is one for every continuous invariant cutoff; no
independent tensor or global fluid solution is supplied. These
contractions compare the parts at a fixed time, rather than asserting
temporal decay of the derivative energy.
`CIVCompactDivCurl` assembles the exact compact Green and div-curl energy
identities from the installed upstream integration-by-parts results.
`CIVCutoffDivCurl` recovers the weighted derivative energy with principal
coefficient four and the explicit remainder
`8 * integral |grad chi|^2 |V|^2`. Solenoidality is needed only on the
cutoff support. `CIVSecondDivCurl` commutes the actual derivatives and
obtains the same coefficients for the Hessian, with remainder
`8 * integral |grad chi|^2 |DV|^2`.
`CIVLocalDivCurl.recovery_on_cylinder` and
`CIVLocalDivCurl.mean_recovery_on_cylinder` return both estimates to the
original locally smooth solenoidal velocity and its own angular mean.
The principal coefficients are independent of the cutoff, radius and
annular bounds. The estimates retain the actual Euclidean derivatives;
the extension needs no fluid equation outside the original domain.
`CIVWeightedCurlIBP` transfers the true fluctuation curl and retains both
cutoff contributions, including their factor two.
`CIVQuadraticReceiverBound` keeps both product derivatives of
`Dv (curl w)` and proves a universal Young bound.
`CIVQuadraticIntegralBound` integrates that payment and uses the div-curl
estimates. `CIVLocalQuadraticBound` returns it to the same original local
mean and fluctuation. `CIVQuadraticAbsorption` pays their derivative
energies from the original vorticity-gradient energy.
`CIVQuadraticPerturbation.full_stretching_perturbation_on_cylinder`
then bounds the full stretching difference by
`alpha*M + (d + 450*m^2/alpha)*Y + (720*m^2/alpha)*R0 + (8*alpha/5)*R1 + 2*|B|`.
Here `alpha > 0` is arbitrary, `m` bounds the actual fluctuation velocity
on the cutoff support, and `d` bounds its actual operator derivative.
`Y` and `M` are the original vorticity and vorticity-gradient energies.
`R0` and `R1` are the literal cutoff-gradient energies of the mean
velocity and derivative; `B` is its exact cutoff curl work. The theorem
uses an invariant cutoff and proves integrability of the original local
weighted vorticity energy. All principal coefficients are independent of
the cutoff and its annular bounds.
These are fixed-time spatial bounds. Uniform terminal payment of `R0`,
`R1` and `B` requires control of the original fluid on the surrounding
annulus. `CIVWeightedPerturbation` inserts the exact almost-everywhere
weighted defect without changing its operator norm: at negative time,
`m = epsilon/sqrt(-t)` and `d = epsilon/(-t)`. Its bulk coefficient is
`(epsilon + 450*epsilon^2/alpha)/(-t)`.
`CIVAnnularFieldBounds` transfers an original velocity and operator
derivative bound `K` to its own mean and fluctuation on the same annulus.
`CIVAnnularCutoffCosts` proves integrability and the literal prices
`R0 <= K^2*S`, `R1 <= 3*K^2*S` and `|B| <= 24*K^3*L`, where
`S = integral |grad chi|^2` and `L = integral |chi| |grad chi|`.
`CIVAnnularPerturbation` constructs `A = 1 + K^2*S + K^3*L` and obtains
`|g_chi(u)-g_chi(v)| <= alpha*M + C_alpha*(epsilon+epsilon^2)/(-t)*(Y+A) + C_alpha*A`,
with `C_alpha = 49 + 720/alpha + 24*alpha/5`. This principal constant and
the resulting positive defect threshold are independent of the cutoff
and annular bound. The allowance retains the actual cutoff costs;
narrowing a cutoff need not preserve its allowance. A uniform terminal
bound `K` is still a hypothesis of these spatial estimates, rather than
a consequence proved here.

`CIVMeridionalReflection` constructs the meridional component by reflection
in a meridian plane. It proves smoothness through the axis, the negative
orientation sign for curl, and the actual reconstruction on every rotation
orbit. Angular invariance already implies the required reflection
invariance of the cutoff. `CIVMeridionalEnergy` splits the same physical
curl and curl-derivative energies, retaining both derivative indices.
`CIVLocalMeridional.vorticity_contractions_on_cylinder` returns the
coefficient-one contractions to the original local mean.
`CIVLocalMeridional.recovery_on_cylinder` then bounds its meridional
derivative energy by `4*Y_v + 8*R0_b`, and its Hessian energy by
`4*M_v + 8*R1_b`. The remainders are the actual cutoff-gradient costs of
that meridional component. No independent meridional evolution or
exterior equation is supplied.
`CIVMeanStretchingIdentity` proves the cylindrical stretching identity
from the actual angular derivative. `CIVAxisStretchingBound` derives the
needed vorticity equivariance and regularity for the original local mean.
Its `actual_mean_axis_stretching_young` bounds the absolute swirl-axis
term by `p*|D Omega|_F^2 + (v_theta^2/p)*|Omega|^2` for every `p > 0`.
The undivided horizontal-vorticity bound also includes the axis.
`actual_mean_stretching_bound_signed` retains the signed mixed term
`(partial_r v_z)*Omega_r*Omega_z`. The earlier pointwise absolute-value
bound remains valid, but integration by parts must precede taking the
absolute value of this mixed integral. `CIVMeanMeridionalSize` identifies
its four good coefficients with the same physical meridional-size
observer already controlled by rigidity.

`CIVAxialCurl` constructs the actual receiver `H = curl(v_z e_z)` and
bounds its value and axial derivative by the same velocity's derivative
and Hessian. `CIVMixedSwirlPairing` proves, including on the axis, that
both pairings with `v` retain only its own swirl. For
`I = integral chi^2*Omega_z*<partial_z v,H>`,
`CIVMixedStretchingIBP` proves the physical three-dimensional identity

    I = - integral chi^2*(Omega_z*<v,partial_z H>
                          + partial_z Omega_z*<v,H>) - 2*B_mixed,
    B_mixed = integral chi*partial_z chi*Omega_z*<v,H>.

`CIVMixedStretchingYoung` then obtains, for every `alpha > 0` and a
swirl-amplitude bound `m` on the cutoff support,

    |I| <= alpha*M_v + (25/(4*alpha))*m^2*Y_v
           + (10/alpha)*m^2*R0_v + (8*alpha/5)*R1_v + 2*|B_mixed|.

`CIVLocalMixedStretching` transfers this estimate to the original local
angular mean, proves integrability of its actual observations, and
requires no equation outside the physical cylinder.
`CIVMixedAnnularPayment` pays the remaining boundary work from the same
original full-fluid annular C1 bound: `|B_mixed| <= 4*K^3*L`.
Together with the earlier literal `R0_v` and `R1_v` prices, this pays all
the mixed term's cutoff work. Its principal coefficients are independent
of the cutoff and of `K`. No favorable mixed-stretching sign is assumed.
The [exact fixtures](labs/README.md#signed-mixed-stretching-and-cutoff-work)
retain the factor-two boundary work and a counterexample to interchanging
signed integration with pointwise absolute value.
`CIVMeanRotationObservations` proves the actual derivative-tensor and
curl-gradient rotation laws, retaining both indices. The full stretching
and signed mixed observation are scalar invariants. `CIVMeanPointwise`
transports the original mean's signed law to every physical point. At
the axis, horizontal vorticity vanishes; axial stretching is paid by the
same meridional-size observer. No axis points are discarded.

`CIVMeanStretchingPayment` proves integrability and the complete spatial
estimate, with `G` bounding that physical observer on the inner ball:

    g_chi(v) <= alpha*M_v + (G + 29/(2*alpha)*m^2)*Y_v
                + (20/alpha)*m^2*R0_v + (4*alpha/5)*R1_v + 2*|B_mixed|.

Its `mean_stretching_with_annular_allowance` uses the same original
full-fluid annular bound and the already constructed `A_chi` to obtain

    g_chi(v) <= alpha*M_v + C_alpha*(G+m^2)*(Y_v+A_chi) + C_alpha*A_chi.

The common `C_alpha = 49 + 720/alpha + 24*alpha/5` is independent of the
cutoff and annular bound. `m` bounds the actual swirl on cutoff support.
This completes the fixed-time spatial mean estimate. The earlier
uniform meridional smallness controls `G`.

At unit viscosity, `CIVMeanSwirlEquation` and `CIVLocalMeanSwirlEquation`
derive the swirl equation for the original local unforced fluid's own
angular mean. The radial drift is `v_r - 1/r`, and the reaction is
`v_r/r + 1/r^2`.
The source is the exact angular component of
`-P_ang((w.grad)w)`, with amplitude at most
`epsilon^2 / ((-t)*sqrt(-t))`. Pressure needs only spatial C1 regularity
on each observed slice. A constructed pressure is used for local
momentum, without a terminal pressure-integrability claim.

`CIVMeanSwirlComparison` compares both signs on the physical half-disk,
retaining the axis and outer sphere as separate boundary pieces.
`CIVMeanSwirlBarrier.original_swirl_all_prefixes` proves, for
`0 <= eta < 1/2`,

    |v_theta(t,r,z)| <= C_eta*(-t)^(-eta)
                        + epsilon^2/(1/2-eta)*(-t)^(-1/2).

The same finite `C_eta` works on every compact prefix before time zero.
It is constructed from one actual smooth initial slice and a supplied
uniform outer-sphere bound. The meridional hypothesis uses the same
Cartesian physical observer controlled by geometric rigidity, including
the explicit nonnegative-radius adapter. The source is not set to zero,
and no force derivative bound is assumed. `CIVCartesianSwirl` identifies
this scalar with the norm of the same reflection-defined Cartesian swirl
on every physical rotation orbit, including the axis.
The [exact fixtures](labs/README.md#actual-mean-swirl-and-one-barrier-for-every-prefix)
separate an actual local viscous swirl column from kinematic phase and
force-derivative tests.

`CIVFullStretchingPayment.original_stretching_all_prefixes` combines the
actual swirl evolution, mean stretching, angular-complement estimate and
coefficient-one vorticity-energy projections. For `0 <= eta <= 1/4`, it
constructs one finite `C_eta` and proves for the original full fluid:

    g_chi(u) <= alpha*M_u
                + (beta/s + L*s^(-2*eta))*(Y_u + A_chi) + 2*C0*A_chi,
    s = -t,
    C0 = 49 + 720/(alpha/2) + 24*(alpha/2)/5,
    beta = C0*(eta + epsilon + epsilon^2 + 32*epsilon^4),
    L = 2*C0*C_eta^2.

The same original annular bound supplies both the swirl comparison's
outer sphere and every displayed cutoff allowance. Positive universal
thresholds for `eta` and `epsilon` make `beta` as small as prescribed,
independently of the cutoff, annulus and solution. No extra future
interior bound is assumed.

`CIVLocalVorticityEquation.original_vorticity_equation` derives the full
three-dimensional viscous vorticity equation from the original local
unforced momentum equation. Mixed derivatives, the Laplacian and pressure
cancellation are identified on the same velocity germ. Spatial C1
pressure on each observed slice suffices. This is the original fluid's
equation, separate from the partially diffusive blow-up limits.
`CIVEnstrophyBalance.original_enstrophy_hasDerivAt` now certifies the
actual localized time-energy identity, including both cutoff terms:

    Y' = 2*g - 2*M - 2*D + T,
    D = sum_i integral partial_i(chi^2)*<omega,partial_i omega>,
    T = integral grad(chi^2).u*|omega|^2.

Incompressibility is used only on the cutoff support. One common smooth
extension matches the original energy curves at nearby times; it need
not solve a fluid equation outside the physical neighbourhood.
`CIVEnstrophyFluxPayment.original_flux_bounds` proves, for every `delta>0`,

    2*|D| <= delta*M + (24/delta)*K^2*S_chi,
    |T| <= 12*K^3*L_chi.

The same original annular C1 bound supplies `K`. No annular second
derivative bound is assumed: viscosity pays the vorticity derivative.
`CIVEnstrophyTimePayment.original_differential_bound` combines these
identities with `alpha=1/4` and `delta=1/2`. With the same all-prefix
`C_eta`, `C0=principalConstant(1/8)` and `L=2*C0*C_eta^2`, it yields

    Y' + M <= (2*beta/s + 2*L*s^(-2*eta))*(Y + A_chi)
                 + (4*C0 + 48)*A_chi.

This is derived from the actual original equation and geometric and
annular inputs, without an additional scalar energy-budget hypothesis.
`CIVEnstrophyGronwall.original_power_bound` certifies a single finite
terminal-independent allowance `B` with

    Y(t) + A_chi <= B*(-t)^(-beta_e), beta_e=2*beta.

The proof uses an explicit integrating factor. The integrable
`s^(-2*eta)` coefficient enters the finite initial allowance, while the
terminal power stays `beta_e`. `CIVEnstrophyGradient` recovers the true
spatial gradient by compact div-curl, proves its spatial integrability
and time continuity, and bounds its cutoff energy by `8*(Y+A_chi)`.
Its `original_CIV_gradient_power_bound` derives the required meridional
smallness from the full original CIV bounds, including swirl and both
second mixed derivative orders, on one late interval.

`CIVScaledGradientTime.exists_universal_cutoff_time_decay` fixes a
positive angular-defect threshold before the fluid, cutoff, annular
price and anisotropic constants. Under the same full CIV and actual
uniform annular C1 inputs, it proves genuine terminal time integrability
of the original gradient observation `G_chi` and

    ell^(-1) * integral_{-ell^2}^0 G_chi(t) dt -> 0,
    G_chi(t) = integral chi^2*|Du(t)|_F^2.

`CIVRadialCutoff.exists_cutoff` constructs an actual smooth rotationally
invariant cutoff equal to one on a closed inner ball. It composes a real
bump with the squared Euclidean norm. `CIVInnerBallGradient` proves
continuity of the actual ball-gradient energy, spatial and terminal time
integrability, and genuine joint space-time integrability. Its
`exists_universal_inner_ball_decay` transfers the same universal defect
threshold to the original shrinking cylinders:

    ell^(-1) * integral_{B_ell x (-ell^2,0)} |Du|_F^2 -> 0.

The statement retains the full CIV bounds and the supplied original
uniform annular C1 bound. Fubini identifies the iterated observation with
the physical product-volume integral after joint integrability is proved.
`CIVCoordinateGradient` transports Euclidean balls, product volume and
time/space order to `Fin 3 -> R` coordinates. Its derivative matrix has
the velocity component first and derivative direction second, with an
exact Frobenius-density identity and the explicit native norm bounds

    ||Du||_sup^2 <= |Du|_F^2 <= 9*||Du||_sup^2.

Open-top and closed-top cylinder integrals agree for the actual product
measure. `CIVWeakCoordinateGradient` derives the compact spatial test law
from this same original velocity. Locally integrable weak gradients
satisfying that law agree with its classical derivative almost everywhere,
and their physical ball energies agree. Its
`original_weak_gradient_cylinder_decay` transfers the decay to a gradient
with native matrix `L2` control and the actual almost-everywhere slice
test identities. Joint density integrability, slice local integrability
and Fubini are proved before this transfer; gradient equality is not an
additional premise. `CIVImportedWeakGradient` identifies these tests with
the actual imported `CKN.HasWeakGradientOn` predicate.
`CIVImportedSuitableGradient` obtains the tests and joint measurability
from the suitable solution's interior boxes, exhausting the entire late
interval. Its matrix `L2` bound uses the separate terminal
`CIV.GlobalEnergyClass`; compact interior boxes alone do not supply it.

`CIVImportedGradientIntegral` converts the real physical integral into
the precise nonnegative scaled Dirichlet integral used by CKN, with the
same derivative and no norm-equivalence loss. Open-top and closed-top
integrals agree without a terminal extension. For the original suitable
unforced fluid at unit viscosity, its
`original_suitable_bounded_of_ball_decay` concludes `CIV.IsBoundedNear`
from the physical ball-energy decay, terminal energy and preterminal
continuity. `physical_bound_of_coordinate_bound` transports this conclusion
back to a bound on the original velocity on a backward physical cylinder.
The full suitable-solution predicate and terminal energy remain explicit
hypotheses; these adapters do not construct them from another solution
representation. The
[history checks](labs/README.md#local-unforced-vorticity-and-enstrophy-histories)
test viscous decay, positive stretching and nonzero cutoff diffusion
without asserting finite-energy whole-space singularities.

The annular derivative bound and the final geometric assembly are now
certified. The imported CIV consumers are:
[`RegularSphereFull`](https://github.com/scottnarmstrong/CIVAxisymmetric/blob/9f539dc7bf7ddd414d3ef81df539e1bef229f681/CIV/Regularity/RegularSphereFull.lean)
selects a bounded annulus without assuming axisymmetry of the full fluid;
[`SingularGradientLimsup`](https://github.com/scottnarmstrong/CIVAxisymmetric/blob/9f539dc7bf7ddd414d3ef81df539e1bef229f681/CIV/Regularity/SingularGradientLimsup.lean)
gives the top-time scaled-gradient threshold. Their exact imported
declarations, `CIV.serrinInteriorEstimates` and
`CIV.timeZeroSingularSetNull` are included in `UpstreamAudit`.
They retain the CKN suitable weak-solution class and the separate energy
and pressure control up to the terminal time. Their stated annulus and
derivative consumers also retain preterminal pressure smoothness.
`CIVImportedAnnulus` reuses the underlying covering and regular-sphere
proofs to derive terminal singular-set nullity and a bounded annulus for
the same unforced fluid from suitability, terminal energy and preterminal
velocity continuity. These two consumers require no pressure smoothness
or full-fluid axisymmetry.

`CIVLocalPressureGauge.centeredPressure_contDiffOn_cylinder` constructs a
jointly smooth preterminal pressure `p(t,x)-p(t,0)` from the same smooth
velocity, its actual unforced equation and spatial C1 pressure. No bound
or time regularity of `p(t,0)` is assumed. The centred gauge is used only
for classical interior estimates; the original pressure stays in the
suitable solution and terminal energy class. No terminal norm or suitability
is claimed for the auxiliary gauge.
`CIVCoordinateMomentum` identifies the actual momentum equation in the
imported coordinates, retaining advection, pressure and both Laplacian
indices. Its physical operator derivative is at most the native absolute
coordinate sum, with constant one. `CIVClassicalAnnulus` reuses the three
Armstrong--Vicol interior levels on nested annuli and time intervals.
`CIVOriginalAnnulus.original_unforced_annulus_C1_bound` therefore supplies
the actual original fluid's uniform C1 bound on a smaller closed annulus
up to the candidate time, without an additional pressure norm or an
assumed derivative price.

`CIVRobustCriterion.exists_universal_regular_scale` joins this produced
annular constant to the localized geometric estimate, physical gradient
decay and imported CKN criterion. Its positive threshold is quantified
before the fluid, radius, anisotropic constants, annulus and cutoff.
`defectEssSup` is exactly the extended essential supremum of
`sqrt(-t)*||u-P_ang u|| + (-t)*||D(u-P_ang u)||op` on the physical `Q_r`.
`regular_of_defectEssSup_vanishing` proves local boundedness when this
quantity tends to zero. `physical_bound_of_defectEssSup_vanishing` returns
the bound on an actual backward cylinder in the original coordinates.

`CIVStandardMeanBounds.fullMeanCIVBounds_of_anisotropicBounds` transports
the published full bounds on `nativeVelocity (meanVelocity u)` to the
physical meridian, for all three components and all four ordered second
derivatives. The same `C` and `h` suffice; actual smoothness identifies the
two mixed orders. Its `regular_of_anisotropicBounds_and_defect_vanishing`
is the endpoint using the exact pinned CIV predicate.
These assembled theorems are normalized to viscosity one, the unit
cylinder and the fixed third axis. A generic positive-viscosity or
moving-frame adapter is not asserted by these declarations. The full
mean bounds and vanishing defect remain assumptions, rather than
consequences for arbitrary initial data.
`CIVImportedEndpoint.zero_force_c2` applies
to the full unforced fluid; it imposes no derivative bound on the rough
internally generated angular-mean force.
Radial diffusion survives while axial
diffusion vanishes. The limit is not an ancient NS momentum solution.
A fixed linear profile has strictly positive lifted source mass, so the
decay hypothesis cannot be replaced by bounded profiles alone.
`CIVMeridionalRigidity` proves the boundedness-and-incompressibility
calculus that excludes axial compression in both limiting geometries,
once its classical hypotheses have been derived. The actual receding
application now uses the quantitative prelimit estimate above. The
fixed-geometry application feeds the assembled local regularity criterion
above. Removing its geometric hypotheses remains open.
`CIVTransportCommutator` and `CIVTransportConvergence` identify the actual
transport/convolution error, retain the weak divergence, and prove spatial
almost-everywhere and local mean-square convergence under the stated
scaled-kernel bounds. The transported scalar need not be differentiable.
`CIVMollifier` constructs nonnegative unit-mass smooth kernels, derives
those scale-uniform bounds from one fixed shape, and proves recovery of
the scalar almost everywhere and in local mean square.
`CIVSpaceTimeSmoothing` proves joint measurability and mean-square
convergence of both recovery and the actual commutator over finite
space-time cylinders. These statements use chosen measurable
representatives with uniform spatial bounds and the weak divergence
identity almost everywhere on the cylinder's time domain. The Sobolev
representative and essential-bound adapters are described below.
`CIVPartialDiffusion` differentiates the genuine convolution in a selected
family of directions. `CIVWeakTimeEquation` derives its weak time equation
by testing the distributional PDE against a temporal test times a spatial
kernel. `CIVTimeRegularization` then constructs a time-Lipschitz
representative for each spatial observation from a bounded weak derivative.
`CIVSmoothedTimeBound` supplies that bound from the complete PDE terms,
including weak divergence, uniformly in the observation point. This last
adapter uses bounded chosen representatives on the real time line and the
weak equation on a larger interval. Its kernel-dependent constant can
diverge as the smoothing radius tends to zero.
`CIVCommonTimeRepresentative` derives spatial Lipschitz bounds from the
kernel and constructs one jointly Lipschitz field, equal to the actual
convolution for almost every time and every spatial point.
`CIVTimePrimitive` identifies its increments with the integral of the
actual right-hand side and its time derivative almost everywhere at each
spatial observation. A countable family of kernels admits common good
times for all its observations; this is the trace compatibility needed
for a sequential smoothing limit.
`CIVComparisonTrace` preserves sharp essential bounds through normalized
smoothing, transfers the uniform bound to the representative, and proves
initial vanishing and a uniform compact support for the positive excess.
`CIVPositivePartTime` derives its exact squared-excess time identity from
the actual weak PDE, retaining the moving barrier's speed and allowing
crossings. `CIVCubicTime` gives the corresponding cubic identity.
`CIVCubicEntropy` proves the C1 multiplier calculus through zero excess,
spatial integration by parts for the selected diffusion directions, and
the exact transport contribution of the weak drift divergence. Its
pointwise commutator price uses the supplied uniform scalar bound.
`CIVGrowingBarrier` computes the gradient and directional Hessian of
the growing height, retaining only the chosen diffusion directions.
`CIVSpatialEnergy` combines spatial diffusion, weak drift divergence and
the local mean-square error into the cubic energy inequality.
`CIVMollifiedEnergy` applies it to the actual normalized convolution and
growing barrier, with the same right-hand side as the certified time
equation. The barrier defect, commutator integrability and fixed excess
support are derived from the stated drift and scalar bounds. Its error
coefficient and support radius do not depend on the smoothing scale.
`CIVSpaceTimeEnergy` derives integrability of the complete cubic time
rate on the fixed cylinder and its exact space-time increment from the
actual weak equation. Fubini uses the pointwise integral identity, without
assuming one derivative exceptional set for all spatial points.
`CIVIntegratedComparison` combines that identity with the spatial estimate
at common good times and derives continuity of the cubic energy and time
integrability of the actual squared error. The existing Gronwall theorem
bounds the excess throughout a forward interval by its initial value plus
the complete commutator bill, times an exponential. Its coefficient is
`D + 3 U / 2`, where `D` bounds the weak drift divergence and `U` bounds
the scalar. Both this coefficient and the error ball of radius `U / σ`
are independent of the smoothing radius. No energy inequality is assumed.
`CIVComparisonLimit` removes the smoothing using almost-everywhere
convolution recovery and dominated convergence on that fixed error ball.
The commutator bill vanishes using weak divergence only on the equation's
time domain. A countable family of kernels supplies common initial traces;
a countable sequence of positive slopes removes the growing barrier.
Applying the actual weak equation to the negative scalar then proves the
two-sided comparison: for almost every initial time, every essential
initial bound controls almost every later slice. The constant in the
conclusion is the initial bound, not the larger assumed uniform bound.
`CIVLocalComparison` removes the global-time bound requirement. It proves
locality of the complete adjoint test operator and extends fields by zero
outside the working interval without altering the weak equation there.
The required spatial integrability follows from the measurable bounds.
`CIVAncientComparison` then proves that an actual ancient weak solution
with locally bounded chosen Lipschitz representatives vanishes if its
uniform size tends to zero in the remote past. This includes the paper's
polynomial decay condition. Good initial times are selected from
positive-measure intervals, and a countable exhaustion covers the ancient
domain. Continuous representatives and their continuous boundary traces
also vanish. The local bounds may depend on the compact time interval.
`CIVSobolevRepresentative` constructs jointly measurable, spatially
Lipschitz representatives from compact-test weak derivative data and
essential derivative bounds, including exceptional times. The actual
normalized smoothings have the same Lipschitz bound; their limits yield
the representatives and prove joint measurability. Essential bounds
are preserved. `CIVSobolevComparison` preserves the weak divergence and
actual PDE under spatial almost-everywhere drift replacement.
`CIVSobolevDivergence` extends the weak derivative identity from smooth
tests to compact C1 tests, identifies its trace with weak divergence,
and derives the bound `|div B| ≤ dim(E) ‖∇B‖`.
`CIVEssentialComparison` repairs exceptional times and spatial values,
preserves the complete weak PDE, and proves sharp comparison for the
original scalar on a compact interval. Its final consumer assumes jointly
measurable drift, weak derivative and scalar, with essential bounds and
weak derivative identities at almost every time. It constructs the
Lipschitz representative and the weak divergence instead of assuming them.
`CIVWeakDerivativeSelection` constructs a jointly measurable weak
derivative directly from the drift's differentiated spatial smoothings.
On each Sobolev slice it agrees almost everywhere with every locally
integrable weak derivative. No measurable choice of slice derivatives is
supplied. `CIVComparisonOn` derives comparison on any open time interval
from the actual weak PDE and local essential bounds, with constants
allowed to vary by compact interval. Rational intervals provide a common
full-measure set of initial times; every essential initial bound controls
almost every later slice. Its ancient consumers prove vanishing under
uniform past decay, including polynomial decay, and feed the existing
continuous-representative and boundary-trace results. This completes the
scalar comparison endpoint of Lemma 3.3 in compact-test Sobolev form.
The divergence is the trace of the constructed weak derivative; no
comparison inequality, scalar differentiability or initial trace is a
premise. The full CIV Navier--Stokes theorem remains an external result:
its analyticity, ancient-limit compactness and local regularity bridges
are not supplied by this comparison theorem.
The scalar equation has no stretching source. In
the CIV application that simplification comes from its geometric limiting
argument, which remains a separate obligation. The comparison does not
supply an original-data bound for arbitrary Navier--Stokes histories.
The [angular-defect calculation](labs/README.md#civ-anisotropic-rigidity-and-angular-parent-generation)
shows why small complement amplitude alone cannot replace its derivative
control: smooth localized unforced data with zero angular mean create a
large initial mean-vorticity source at high axial frequency. The complete
nonlinear history still requires a viscous payment. No arbitrary-data
regularity conclusion follows from this import.

The [joint pressure selector](labs/README.md#joint-pressure-selection-with-zero-integrated-frame-work)
now constructs one causal bounded-speed component frame on the full actual
fluid. It moves along the observed fourth moment's level set, so its
spatially integrated frame work is exactly zero, while its rotational
pressure derivative is nonpositive. Every nondegenerate independent coupled
datum activates this rule on its original local interval. A same-fluid
comparison gives a strict first improvement over the frozen frame.
The complete receiver and pressure-source variations remain, and an actual
positive-pressure comparison shows that the rule can stall. Local and
stochastic histories retain nonzero frame work before joint integration.
The all-prefix control construction and local comparisons are analytic,
supported by exact checks; **complete signed pressure payment remains open**.
No new Lean PDE theorem or arbitrary-data regularity result is claimed.

The [frame-independent pressure activation](labs/README.md#frame-independent-unforced-pressure-activation)
now supplies an analytic whole-space adversarial test. One even solenoidal
datum has null pressure forecasts at every heat time and in every component
frame, yet its actual unforced evolution creates positive pressure work
in every frame. A positive finite rotation design, solenoidal localization
and separation retain both physical pressure variations and nonlocal
interactions. Unit-energy concentration makes integrated pressure grow
like the concentration cubed, faster than the complete diffusion price.
An energy-only unweighted allowance therefore fails across all global
component frames. The full original fourth moment grows at the same rate,
so a finite full-datum payment remains possible. These are actual local
analytic histories with exact algebra, not new Lean PDE certificates or
an unforced singularity. Complete physical regeneration remains open.

The [joint geometric memory](labs/README.md#joint-geometric-memory-and-signed-parent-return)
retains the actual even and odd fluid geometry and their shared fourth
moment. A partial correction keeps at least 29/32 of the full fourth
moment and 7/8 of its diffusion. It pays the first pressure birth of the
preceding whole-space construction on one original local interval.
The independent coupled family's complete first parent return also
depletes at every finite amplitude. Stored parents of opposite phase
reverse the corrected work, with positive viscosity and identical
unsigned resources, even inside the preserved coupled symmetry class.
Thus the correction supplies a local mechanism; complete signed parent
history still needs one original-data allowance. These physical results
are analytic with exact checks, not new Lean regularity theorems.

The [joint frame and memory test](labs/README.md#one-joint-frame-law-and-the-complete-reactivation-price)
uses one positive finite rotation law for every quartic tensor, retaining
the same choices for geometry, pressure and viscosity. Packet volume
preserves those choices across source degrees. One analytic whole-space
unforced history has positive endpoint gain for every global frame and
partial memory observation. Its complete bill retains frame work;
unit-energy concentration defeats an energy-only allowance. The full
original fourth moment remains an available resource. The construction
sharpens the required signed history price; it supplies neither indefinite
renewal nor arbitrary-data regularity. Exact algebra supports the analytic
transfer; no new Lean PDE certification is claimed.

The [heat-adapted joint reserve](labs/README.md#heat-adapted-joint-memory-and-the-complete-nonlinear-price)
now prepays all memory creation by viscosity from a finite original fourth
moment. Its actual NS balance retains full quartic diffusion and the
complete nonlinear variation, including null-forecast activation. One
original coefficient depletes every finite forward stored-parent amplitude;
a shared coefficient also pays both previous opposite-phase fixtures
locally. A stronger opposite parent increases every nonnegative member
of this reserve family, identifying its unpaid branch. The construction
and physical comparisons are analytic with exact checks. **The complete
signed nonlinear history price remains open**, including the full
independent coupled family and arbitrary data in both domains.

The [first reached parent renewal](labs/README.md#reached-parent-renewal-and-finite-observation-payment)
now follows the same original cosine-family history beyond its first
cancellation. Pressure creates a third velocity component, and the later
complete bill can turn positive. The infinite heat tail has an eighth-order
activation price, so it cannot hide that return. A decreasing observation
weight, fixed from original parameters, pays this first reached bill while
retaining full diffusion and its own switching work. Its remaining weight
is carried forward. An invariant odd-flow sector has zero parity memory
yet can increase its physical fourth moment; changing that weight cannot
pay its internal parent renewal. These results are analytic with exact coefficients;
**payment of all later renewals remains open**, including weight exhaustion.

The [finite spatial covariance](labs/README.md#finite-spatial-covariance-and-complete-physical-work)
retains at least one eighth of the full fourth moment and one twenty-fourth
of its viscous dissipation for every smooth periodic field. Its complete
balance also retains transport and pressure work. Initial velocity and
kinetic energy pay all transport on pressure-free histories, without a
smallness assumption or a reset at continuation seams. This includes the
known regular triangular class. A three-dimensional phase pair has the
same entire heat-covariance observation but opposite nonlinear work;
negative pressure work can coexist with larger positive transport.
An invariant smaller-scale sector retains the original pressure problem.
These analytic results and exact checks identify the required joint
history; **complete coupled-family and arbitrary-data payment remain open**.
No new Lean PDE theorem is claimed.

The [uniform-speed pressure test](labs/README.md#uniform-speed-pressure-renewal-and-an-original-vorticity-price)
shows that minimizing the fourth moment over gradient additions does not
make its initial gap a sufficient reserve. An explicit mean-zero datum
has uniform speed; actual positive-viscosity unforced evolution increases
even the minimized moment above the original fourth moment. Pressure
redistributes speed while kinetic energy decreases. A separate original
vorticity bound pays the complete pressure and covariance histories on
the invariant class of three-component flows independent of one coordinate,
at every finite amplitude. This recovers a known regular class with genuine
planar pressure feedback; its scalar vorticity maximum principle is the
additional resource unavailable in arbitrary three-dimensional flow.
The actual-history transfer and complete price are analytic, supported
by independent exact Fourier and polynomial calculations. The full
coupled-family and arbitrary-data payment remain open.

The [phase-locked transfer test](labs/README.md#phase-locked-transfer-with-three-dimensional-parent-feedback)
retains a fully three-dimensional actual unforced flow with nonzero
internal parent feedback. Exact symmetries keep a selected same-scale
triad's helical phases fixed on a local interval while it receives energy;
the full enstrophy and fourth moment initially increase. The surrounding
fluid also raises the averaged planar vorticity maximum despite positive
viscosity. Phase variation alone cannot pay this transfer, and the earlier
planar maximum principle cannot be applied to that internally forced
average. A separate original-data allowance and amplitude-history control
remain possible. These local PDE conclusions are analytic, supported by
independent exact physical calculations; indefinite activity and complete
history payment remain open.

The [coherent-family audit](labs/README.md#coherent-family-counts-and-a-critical-growth-replay)
reuses that phase-locking obstruction. A compact independent family also
increases its critical H1/2 quantity while its selected helical phases stay
fixed. The audit retains the growing number of Fourier parent pairs and
distinguishes threshold crossings from completed hysteretic excursions.
Universal phase-curvature coercivity and a scale-independent count of all
pairs are unavailable; bounded variation alone supplies no missing
original-data history gain.

The [kinetic-transfer test](labs/README.md#pressure-renewal-before-kinetic-transfer)
shows that the complete fourth-moment pressure bill cannot be priced solely
by kinetic transfers, even before taking cancellations between them. A
smooth three-dimensional datum has no initial kinetic triads, yet actual
unforced pressure produces a first-order quartic gain after viscosity.
The kinetic transfer envelope accumulates only at second order. An
original cubic receiver already observes the new modes before they carry
kinetic energy. A separate finite original-data allowance pays that fixed
receiver's entire later work; its evolving replacement remains unpaid.
These are analytic history statements with independent exact checks,
not new Lean PDE certificates or a refutation of larger original reserves.

The [large oscillatory family](labs/README.md#complete-pressure-payment-for-large-oscillatory-data)
has a complete original-data pressure allowance, including all generated
parents and positive renewal of the cubic receiver. This is an analytic
consequence of Chemin–Gallagher's existing nonlinear-defect theorem.
The initial critical norm can be arbitrarily large, provided an explicit
frequency-separation condition makes the nonlinear defect sufficiently
small. Joint pressure cancels the initial slow advection; bounding those
terms separately would lose the mechanism. One nonnegative reserve pays
all later returns without resets. Exact Fourier and independent symbolic
checks support the physical calculation; the imported PDE estimate is
not newly Lean-certified. **Payment without the nonlinear smallness
condition, the complete independent cosine family and arbitrary data
remain open.**

The [generated circulation calculation](labs/README.md#generated-circulation-and-its-complete-return)
shows why the initial slow-output cancellation cannot be assumed to
persist. The same actual unforced oscillatory history creates a circulating
vertical mean at third order, with positive kinetic input and positive
quartic return to the remaining fluid. Both pressure variations and the
mean subtraction are retained; their complete sign differs from the
favorable receiver term alone. The original energy pays the mean's signed
kinetic transfer. The existing full-mean enstrophy compensation also remains
available, leaving the actual fluctuation self-stretching as the open
history estimate. The local PDE transfer is analytic with exact algebra,
not newly Lean-certified; no complete-history or singularity claim follows
from this finite-order result.

The [quantified viscous layer](labs/README.md#a-quantified-viscous-layer-pays-the-complete-fluctuation-history)
now gives an analytic complete-history stretching allowance in a larger
explicit regime of that oscillatory family. Its full decaying approximation
and error retain the generated mean, pressure and every later mode. An
amplitude-dependent Sobolev estimate brings the actual flow into the standard
small Wiener regime; both intervals are paid by one original gradient-integral
bound. The dimensionless amplitude can grow as a small multiple of log N,
beyond the previously used quadratic-exponential sufficient condition.
The constants are conservative, and a small complete remainder at release
is still required. Fixed-frequency arbitrary amplitudes, general data and
whole-space transfer remain open. Exact finite and symbolic checks support
the analytic proof; no new Lean PDE theorem or priority claim is made.

The [horizontal analytic radius](labs/README.md#a-finite-analytic-radius-pays-the-complete-coupled-layer)
now pays the complete nonlinear error with a sharper geometric estimate.
Preserved reflection and incompressibility control vertical motion with
one horizontal derivative. A prescribed decreasing radius pays that
derivative, while viscosity pays the remaining mixed terms. The resulting
original-data all-time stretching bound covers M=N^(1/3)/16 along an
explicit sequence, beyond the logarithmic regime. Pressure and the
generated horizontal mean are retained. A small complete remainder at
release is still required; arbitrary data and whole-space transfer remain
open. The PDE argument is analytic with exact supporting checks, not a
new Lean theorem or a priority claim over the large-data literature.

The [split release](labs/README.md#release-with-a-large-evolving-mean)
removes the requirement that the entire released velocity be small.
Vertical-frequency damping controls the actual fluctuations while their
generated horizontal mean survives. Iftimie--Raugel's periodic thin-domain
estimates then pay the complete two-way exchange, yielding an original-data
enstrophy cap and all-time unsigned fluctuation-stretching allowance.
The sufficient regime includes M=(N/L)^(2/3) along an integer family,
with L fixed from domain constants. Small fluctuation and a weighted mean
threshold remain necessary; arbitrary data and whole-space transfer remain
open. The PDE argument and literature reuse are analytic, supported by
exact operator and normalization checks, not newly Lean-certified.

The [original heat-parent reserve](labs/README.md#one-original-heat-parent-and-the-complete-generated-fluid)
keeps the full generated fluid and its stochastic value on the same state:
`u=heat(u0)+q`, with `q(0)=0`. A finite strain bank, determined entirely
by the original datum, prices all explicit parent transport, deformation,
mixed pressure and the heat parent's nonlinear defect. Every generated
parent remains in q; all its diffusion is retained. The analytic prices
allow every finite independent coupled-family amplitude and also apply
in both domains under stated original Fourier/Sobolev premises.
The reserve starts at exactly `||u0||4^4/4`. Its **joint generated
self-renewal history remains open**; one original signed payment before
all same-datum prefixes would supply the full-fluid continuation bound.
Exact complete source identities and five independent original NS
recurrences support this analytic reduction. Vanishing initial work
coefficients do not establish a later sign or pay its Bellman variation.
No new Lean PDE theorem or complete family regularity result is claimed.

The [complete generated geometric onset](labs/README.md#generated-geometry-depletes-its-first-complete-joint-return)
provides a positive analytic test of that reserve. At every nondegenerate
independent finite amplitude, its entire joint bill depletes on one
original NS interval. The stochastic value is flat there because every
admissible passive comparison history has negative accumulated thermal
cost, including slower modes it can generate. Five independent full NS
recurrences verify the negative degree-nine intrinsic return. Pressure
and all generated geometry are retained. This local payment uses its
own original short-horizon bank; it does not pay the prescribed longer
history or justify resetting any stock. The all-policy comparison and
actual PDE transfer are analytic, not newly Lean-certified.

The [evolving planar-departure payment](labs/README.md#original-parent-resources-pay-complete-planar-departure)
retains the hidden component's fourth moment and its own diffusion.
Exact actual unforced data show why bounded parent strain alone misses
rapid transfer across an averaging boundary. The component's diffusion
and one finite original heat-parent-square bank pay that entire transfer,
including all explicit pressure and parent sources, on every smooth
periodic prefix at every finite independent amplitude. The same stochastic
value still observes the whole generated field; the corrected reserve
adds no initial capital. Five independent original NS recurrences verify
that the departure's first intrinsic return also depletes. Its **complete
joint intrinsic history remains open**. The all-prefix price and local
PDE transfer are analytic; normalized periodic averaging does not supply
a whole-space projection or a new Lean PDE certificate.

The [generated planar-parent payment](labs/README.md#original-dissipation-pays-generated-planar-departure-parents)
also prices the departure observer's complete generated planar deformation,
mixed pressure and nonlinear averaging. Its causal growth coefficient has
one finite original kinetic-dissipation cap on every smooth periodic prefix
at every finite independent amplitude, leaving a quarter of departure
diffusion. Generated parents may interact and change sign; no smallness or
autonomous decay is assumed. Exact joint source identities, original bank
coefficients and five independent NS recurrences support the analytic
estimate. The **whole-generated pressure/Bellman work and departure
self-pressure remain jointly unpaid**; their planar occurrences have not
separately been erased. The same full-state stochastic value and exact
original initial capital are retained. This is an analytic periodic payment,
not new Lean PDE certification or complete coupled-family regularity.

The [direct departure-pressure consumer](labs/README.md#departure-pressure-controls-actual-fluid-continuation)
gives a separately derived physical continuation contract. Original kinetic
dissipation pays the generated planar component in the **full actual**
gradient equation; no future pointwise planar norm is assumed. One carried
original source allowance and a finite signed payment of the departure's
complete self-pressure would bound its fourth moment, then the full fluid's
gradient energy before every prescribed prefix. All explicit parent sources,
mixed pressure and nonlinear averaging are retained. Exact full-equation
identities, scalar prices and five independent original NS histories check
this analytic reduction. The **signed departure-pressure payment remains
open**. The earlier whole-state stochastic contract remains an alternative;
no value transfer or comparison of differently discounted signed histories
is asserted. The physical norm bridge is analytic, not new Lean certification
or a whole-space continuation result.

The [first positive departure-pressure renewal](labs/README.md#positive-departure-pressure-renewal-has-a-local-viscous-payment)
now tests that contract on actual original coupled histories. At every
nondegenerate finite independent amplitude, complete self-pressure turns
positive at degree thirteen, while its full viscous diffusion starts at
degree eight. Original local Sobolev bounds therefore give an analytic
short-interval payment with no intrinsic allowance and half the retained
diffusion. Five independent full NS recurrences verify both coefficients.
The same source bank and discount remain attached to the original history;
no later sign or payment on the prescribed longer horizon is inferred.
This is an analytic local mechanism, not new Lean PDE certification or
complete family regularity.

The [nonnegative caloric pressure correction](labs/README.md#caloric-departure-pressure-stock-and-its-complete-physical-defect)
now has a finite original-energy price for its heat-smoothed endpoint over
every actual periodic prefix and every finite amplitude. The same causal
discount and spent source allowance are retained; its new thermal bank is
fixed and spent once from the original datum. Complete NS transport,
pressure, parent and averaging variations remain in its joint defect.
An exact zero-stock operator fixture rules out a universal instantaneous
diffusion price, while the original coupled family's leading geometry
depletes its own forecast. These operator states are not asserted as later
coupled-family seams. The **complete noncaloric history payment remains
open**; the new correction's variations are not covered merely by the
earlier fourth-moment prices. The physical heat/energy payment and
continuation contract are analytic, not newly Lean-certified.

The [complete caloric variation and later-window payment](labs/README.md#complete-caloric-variation-and-a-later-actual-history-payment)
now bound both receiver and pressure variations by heat smoothing, with
every actual nonlinear source retained. On one enclosed later coupled-flow
interval, the unchanged original discount pays the resolved variation;
one original error allowance pays every weighted subprefix. The pressure
stock is genuinely positive there. Exact amplitude transport covers every
positive scaling at the fixed original parent ratio and Reynolds number.
This is an analytic physical payment with complete enclosed operators,
not a new Lean certificate. Its preceding and subsequent pressure history,
low-stock activation and the full independent family remain open; the
current gradient norm in the variation bound is not globally controlled.

The [null forecasts and fixed heat-boundary payment](labs/README.md#null-forecasts-and-complete-history-above-a-heat-boundary)
now separate exact phase cancellation from spectral concentration.
Half-period odd velocity fields have null forecasts at arbitrarily many
frequency shells. Two explicit equal-energy multiscale initial fields
have actual local unforced evolutions with opposite signs of forecast
renewal. These whole-velocity examples are not reached states of the
coupled-family departure observer. For that current observer, an exact
heat-chain identity pays the entire signed renewal above any fixed
positive heat cutoff using one original-energy allowance, on every
smooth mean-zero periodic history and at every independent finite
amplitude. The allowance diverges as the cutoff tends to zero. The
**complete history near zero heat time remains open**, as do full-family
regularity and whole-space transfer. Universal calculus, local PDE
transfer and the all-prefix price are analytic; exact operator and
scalar checks do not supply new Lean certification.

The [complete coupled-parent caloric onset](labs/README.md#complete-coupled-parent-caloric-onset)
now identifies that reserve's first birth on actual original family
histories. Translation symmetry and vanishing departure on the three
degenerate axes force the pressure forecast to start at degree thirteen,
with one strictly positive heat profile for every independent amplitude
and viscosity. On those actual histories, intrinsic pressure variation
is negative while the complete variation is positive: generated parents
reverse the sign. The retained diffusion starts at degree eight and pays
the original local cold burst with no new intrinsic allowance. Existing
parents prevent restarting that delay on later seams. The **complete
cold history remains open**. Exact symbolic coefficients and seven
independent NS recurrences support the analytic selection and physical
local payment; no new Lean certificate or full family proof is claimed.

The [complete caloric heat-parent price](labs/README.md#complete-original-heat-parent-caloric-payment)
now pays every contribution of the known original heat parent to the new
caloric variation, including activation at empty stock. Heat maximal and
square-function estimates retain both pressure legs. One finite original
bank and a chosen fraction of departure diffusion pay the entire parent
history on every mean-zero periodic smooth prefix, at every independent
finite coupled amplitude. With a quarter of the remaining diffusion
assigned to that parent, three sixteenths of full departure diffusion
remain. Complete exact sources, a positive null-stock operator fixture,
scalar prices and seven independent original NS recurrences support the
analytic argument. The remaining bill is `Dplus Vcold[r;R N(q)]-k_C Vcold`:
all generated planar and departure parents remain jointly present. Its
complete history, full family regularity and arbitrary-data/domain transfer
remain open. No new Lean PDE certificate is claimed.

The [generated parents and low-frequency returns](labs/README.md#generated-parents-and-returns-at-fixed-frequencies)
now have an analytic payment over every smooth mean-zero periodic prefix.
At a fixed original frequency boundary, one finite original-energy bank
pays every low-input interaction and every high-high return to a low
output, including empty forecast stock. Parents may exchange energy,
change phase and regenerate modes; all outputs and both pressure legs
remain. Formal amplitudes and seven independent original NS recurrences
show a positive generated caloric return whose entire leading source lies
in the priced sector. After these payments, an eighth of departure
diffusion remains for high-high high-output renewal, measured against the
same full departure observer. That complete history remains **open**.
The bank grows like the frequency cutoff to the fifteenth power, so this
is not a uniform all-scale argument. Exact complete operators and scalar
replays support the analytic theorem; no new Lean PDE certificate or
complete family regularity is claimed.

The [coarse pressure-geometry payment](labs/README.md#original-payment-of-coarse-pressure-geometry)
also pays every observer term containing a coarse frequency slot, on
every available smooth periodic prefix at every finite amplitude.
Heat square functions retain both pressure legs; original kinetic
dissipation pays the interacting generated planar parent. One finite
original bank carries this payment through the whole prescribed horizon,
including empty stock. An exact joint example has positive full forecast,
negative fine forecast and positive fine variation, so the full
activation decision remains part of the interface. The remaining bill
has four fine observer slots and all generated parents, with a sixteenth
of departure diffusion retained. Its complete signed history and the
certified continuation bridge remain **open**. Exact operator identities
and scalar certificates support an analytic payment, not new Lean PDE
certification or complete family regularity.

The [paid fine caloric observer](labs/README.md#a-paid-fine-caloric-observer-retains-full-fluid-control)
derives a reserve using the fine forecast's own activation rule. Original
energy and spent kinetic dissipation pay the complete physical pressure
difference from the full departure field; both projected original and
generated low sources receive new original caloric prices. The reserve
still controls the **full** departure fourth moment. Every fine and
generated planar parent remains in its actual unforced tangent. Empty
stock can still activate, and the complete signed fine history remains
**open**. The observer-change payment holds on every smooth mean-zero
periodic prefix at every finite amplitude; it is analytic, not newly
Lean-certified. A uniform cutoff limit and whole-space transfer remain
separate obligations.

The [evolving planar-phase test](labs/README.md#evolving-planar-phase-and-actual-empty-stock-activation)
constructs an analytic local pair of actual three-dimensional unforced
flows. They have identical fine velocity, total energy and quadratic heat
spectra. Their evolving planar parents have opposite phases: one fine
pressure forecast activates from zero, while the other initially stays
empty. New geometric phase is first order in time; its kinetic energy is
second order. That refutes a caloric renewal price paid only by newly born
phase energy and a fixed fraction of diffusion, without an original allowance.
Accumulated physical pressure is instead quadratic in time and has a local
phase-energy price, capped by the original full kinetic energy.
The observation uses the full velocity with zero reference; it is not
asserted as a reached original-heat-departure seam of the coupled family.
Both full flows initially create positive vorticity stretching, so an empty
projected pressure stock does not establish its depletion. Exact operators
support the analytic local transfer, not new Lean PDE certification.
The complete original-data history payment remains **open**.

The [direct fine-pressure consumer](labs/README.md#a-direct-fine-pressure-continuation-contract)
uses the already paid observer difference in the original-heat departure
equation. One carried original bank leaves three sixteenths of departure
diffusion for the fine field's signed physical pressure history. Its
original all-prefix payment would control the full departure fourth moment
and feed the established analytic full-fluid continuation bridge. Every
generated parent remains; the fine field is not autonomous. This is a
separate valid alternative to caloric-stock payment. Complete physical
history, exact Lean alignment and whole-space transfer remain **open**.

The [joint phase reserve](labs/README.md#a-joint-phase-reserve-and-its-complete-physical-defects)
now retains the even--odd fourth-moment interaction in the actual
original-heat departure. Its complete heat release is paid by the full
phase diffusions, and one extra original discount preserves a sufficient
moment without new initial capital. Every nondegenerate independent
finite coupled amplitude has a negative leading corrected bill on one
actual original local interval. An invariant odd-velocity class has zero
correction and positive physical pressure, refuting a universal instantaneous
fractional-diffusion price with zero original allowance. The actual
original-heat departure in that invariant class also has positive pressure;
an amplitude rescaling gives the instantaneous obstruction on actual
reached departures. These are general-data examples, not reached seams
of the independent coupled family. The **complete
phase history remains open**, including repeated returns and intrinsic
odd-sector pressure. Exact complete sources and five independent NS
recurrences support this analytic consumer and local PDE payment;
no new Lean certificate or complete-family theorem is claimed.

The [physical phase-parent payment](labs/README.md#complete-original-prices-for-physical-phase-parents)
now derives new prices for the correction's complete original heat,
generated planar, coarse-input and fine-fine low-output sources. Separate
phase transport need not cancel; its work, both mixed-pressure legs and
the generated horizontal mean remain. One declared original additive
bank and a causally discounted growth cap pay these sources on every
available smooth mean-zero periodic prefix, at every finite independent
amplitude. At least five eighths of phase diffusion remain. The unpaid
fine nonlinear source has fine inputs and high output, but its receiver
still contains the complete departure and joint phases. Neither its
coarse receiver work nor the intrinsic odd-sector pressure has been
declared paid. Complete signed fine history, certified norm alignment,
changing scales and whole-space transfer remain **open**. The physical
estimates are analytic, supported by exact full sources and original NS
derivative recurrences, not new Lean PDE certificates.

This absorbs parent work into the reserve through originally capped
growth. It does not independently bound absolute unweighted parent
work while the residual fine bill remains unpaid.
The new crude low-output bank grows as the sixteenth power of the
cutoff, so it supplies no uniform all-scale limit.

The [coarse receiver payment](labs/README.md#original-payment-of-coarse-receivers-in-fine-renewal)
identifies that unpaid interaction on actual original coupled histories:
the fine-source bill first turns positive through coarse receiver geometry.
A separate original kinetic price pays the complete receiver difference
on every smooth periodic prefix, retaining pressure and projected transport.
The full departure reserve remains coercive and at least nine tenths of
its preceding diffusion remain. One new original bank is assigned once.
After that paid observer change, the genuinely fine first return is
strictly depleting at every nondegenerate independent finite amplitude.
The negative sign holds on one original local interval and cannot be
restarted at later seams. Complete fine signed history, full-family
payment, certified norm alignment, scales and whole space remain **open**.
These are analytic all-prefix prices and local physical transfers,
supported by complete exact operators and independent original NS
derivatives, not new Lean PDE certificates. The earlier cutoff cost
still prevents a uniform all-scale conclusion.

The [physical reflection average](labs/README.md#physical-reflection-averaging-and-original-covariance-payment)
derives a complete alternative consumer from observers of the same actual
history. The coupled family preserves three physical affine reflections
on every available smooth prefix at every finite independent amplitude;
its spatial covariance therefore stays diagonal. Original kinetic energy
and viscosity absorb intrinsic covariance work through one original bank
and a finite growth cap. The averaged reserve still controls full departure
and retains both physical pressure and every planar/coarse output return.
Cancelling pressure by increasing the averaging coefficient loses
fourth-moment coercivity, even in that reflection class: explicit global
unforced shear flows give an unbounded moment-to-observer ratio. This
rejects uniform averaging as a pure cancellation repair. The complete
signed pressure/return payment remains **open**, as does the preceding
fixed-centre fine-history payment. The physical consumer, symmetry law and
resource prices are analytic, supported by exact complete operators,
translation checks and independent original NS derivatives; they are not
new Lean PDE certificates or complete-family regularity.

The [complete output-return payment](labs/README.md#original-resources-pay-every-planar-and-coarse-output-return)
now absorbs every planar and coarse output of that averaged consumer
on every available smooth original periodic prefix, at every finite
independent coupled amplitude. The planar source retains all horizontal
frequencies and the joint stress `average_z(v_h v3)`, together with its
cubic receiver. Two-dimensional interpolation gives a growth price
whose time integral is paid by original kinetic energy and dissipation.
One additional original bank pays the remaining coarse terms. The reserve
still controls the full departure and retains at least three quarters of
the incoming diffusion. Actual original coupled histories have a positive
first planar return even though `average_z(v3)=0`: separately averaging
its components erases a real source. The price permits that positive
return and later changes of sign. The remaining bill is signed fine
three-dimensional pressure work. Its complete original-history payment,
full-family regularity, certified norm alignment, uniform changing-scale
control and whole-space transfer remain **open**. The physical all-prefix
price is analytic, supported by complete exact operators, scalar prices
and independent original NS derivatives; it is not a new Lean PDE theorem.

The [moving component frame](labs/README.md#moving-component-geometry-and-its-physical-control-cost)
has a physically identified cost on the **same full unforced fluid**.
Partial component separation retains full fourth-moment control and a
positive fraction of angular diffusion. One original finite frame-motion
budget pays its complete rotation cost over every compatible prefix.
Auxiliary control changes the observation; the actual drift, pressure
and viscosity remain. A compatible frame with a finite original signed
pressure allowance would give an explicit full-fluid gradient bound and
continuation. That **frame selection and pressure payment remain open**,
even for the complete independent coupled family. The motion cap is a
control constraint, not a proved bound on natural fluid geometry.
Complete separation loses uniform angular diffusion on explicit global
unforced triangular flows. Actual original coupled histories also have
positive individual and projected component work, despite negative summed
initial pressure. These reject independent component depletion and a
zero-allowance instantaneous diffusion price, not an integrated full-datum
budget. Exact fields, four original NS recurrences and two moving frames
support the analytic calculation; no new Lean PDE certificate is claimed.
This full-fluid observer is a distinct alternative: existing departure
banks and consumers have not been transplanted or discarded.

The [complete coherent-coupling estimate](labs/README.md#original-dissipation-pays-the-complete-coherent-coupling)
uses original kinetic dissipation to absorb every retained-channel and
known-parent interaction, including pressure, through one finite growth
budget at every independent finite coupled-family amplitude. The same
estimate applies to arbitrary smooth mean-zero periodic data with zero
reference. The [complete channel-return estimate](labs/README.md#original-dissipation-pays-the-complete-axis-return)
also pays feedback from the unresolved remainder into those channels,
using original energy and weighted diffusion. One nonnegative original
bank covers its absolute history on every prescribed finite horizon;
averaged joint stresses retain their mean, phases and all generated modes.
The remaining cost is ordinary three-dimensional self-pressure.
Complete independent NS recurrences show its positive first return on
actual original-family histories; finite signed payment must allow such
bursts. The original discount and bank carry their spent history across
compatible seams. Paying the remaining weighted self-pressure would give
the existing periodic continuation premise, but that payment is **open**.
The operator checks are exact; the physical energy estimates, Bellman
comparison, local transfer and continuation implication are analytic,
not new Lean PDE theorems. Whole-space localization retains separate costs.

The [pressure-aware channel estimate](labs/README.md#the-reached-pressure-receiver-retains-its-complete-history-bill)
extends this payment to the joint Bernoulli-head receiver. Another growth
price is finite from the same original kinetic history, retaining the
nonlocal pressure adjoint. The head has an analytic stochastic
representation with the actual full-fluid drift and all parent transport
in its source. Additional pressure-parent work and ordinary pressure
renewal remain open. On actual original-family histories, the reached
remainder's first intrinsic work is positive throughout the fixed-weight
range supplied by the known coercivity cap. Its initial lower-dimensional
pressure generates fully mixed modes at the next time order. This rules
out permanent depletion for those fixed stocks, while leaving finite
original history payment possible. Exact full operators, original prices
and independent NS recurrences support the analytic statements;
no new Lean PDE theorem is claimed.

The [material-pressure estimate](labs/README.md#original-resources-pay-material-pressure-and-the-joint-boundary)
pays complete parent transport and deformation, including the nonlocal
pressure commutator, from original resources and retained diffusion.
The boundary payment uses the whole joint stress `u tensor u-U tensor U`,
preserving shared phases and both evolving parents. One refined original
discount and nonnegative bank cover every same-datum smooth prefix, at all
finite independent amplitudes and with zero reference for general mean-zero
periodic data. Cross-pressure, generated-parent work, intrinsic pressure
and heat remain together in the explicit unpaid history. Actual original
NS recurrences show positive head-stock birth from generated parents and
initial depletion in the material legs. Neither sign is assumed permanent.
The physical payment and continuation transfer are analytic with exact
checks; no new Lean PDE theorem or full-family closure is claimed.

The [generated-parent pressure estimate](labs/README.md#original-resources-absorb-complete-generated-parent-pressure)
absorbs the complete generated-parent head work, including its canonical
pressure, into original finite growth and additive banks with allocated
diffusion. The triangular reference has an explicit Fourier-amplitude bound
from its original decaying shear; all its generated modes are retained.
Every finite independent amplitude is allowed, and zero reference covers
general smooth mean-zero periodic data. The refined unpaid bill contains
cross-pressure, intrinsic renewal and heat. This absorption does not give
a standalone original bound for the absolute born work without the remaining
payment. The entire coherent-parent pressure square separately has a signed
original allowance. A joint two-fluid observer retains the full stochastic
source and controls the same remainder norm with an original finite
comparison cost. Exact positive-viscosity phase fixtures refute permanent
depletion of that observer, even after pure-parent-square accounting.
These physical payments and local transfers are analytic, supported by exact
operators and independent NS recurrences; arbitrary-history payment remains
open and no new Lean PDE theorem is claimed.

The [complete mixed-pressure estimate](labs/README.md#original-parent-strain-absorbs-complete-mixed-pressure)
also absorbs cross-pressure into growth with a finite original integral.
The full conditional joint stress supplies an original bound for accumulated
parent strain through the one-dimensional channel heat equation. The exact
Helmholtz identity then prices every mixed-pressure direction and both work
signs, without spending additional diffusion. All finite independent
amplitudes are permitted; zero reference gives the same estimate for general
smooth mean-zero periodic data. The latest unpaid history contains only
intrinsic renewal and thermal pressure. One original finite allowance still
must pay that complete signed sum before every same-datum smooth prefix.
This physical absorption is analytic, supported by exact operators,
independent transverse-slice reconstruction and complete NS recurrences;
full-family continuation, arbitrary-history payment and whole-space transfer
remain open. No new Lean PDE theorem is claimed.

The [selective remainder heat reserve](labs/README.md#selective-remainder-heat-payment-retains-full-nonlinear-recharge)
gives another explicit sufficient contract. A uniform fourth-moment
variation bound lets the same original parent-strain bank pay its entire
mixed-pressure variation; no additional diffusion is spent. The value pays
complete auxiliary heat, then retains every actual nonlinear recharge leg.
Original material, born-parent and channel payments for the previous
receiver are not silently payments of this new observer. Its complete
signed recharge remains open. The correction vanishes on one original
short interval, preserving the positive intrinsic first return. An exact
conformal covering also moves the accepted thermal-release example entirely
into the mixed remainder. Its whole rotated cellular/passive class has one
original all-time signed payment at every finite amplitude, despite an
initial positive thermal excess. That invariant triangular class does not
close the independent three-parent family. These heat, stochastic and
physical payments are analytic, supported by exact full operators and
independent NS birth recurrences; no new Lean PDE theorem is claimed.

The [parent-budget thermal value](labs/README.md#original-parent-strain-in-the-thermal-bellman-value)
includes actual parent transport in the stochastic comparison, spending
the same original accumulated-strain budget. A full pressure commutator
gives its finite signed thermal allowance without a remainder-gradient
charge. The existing original channel bound also prices the new direct
deformation, mixed-pressure and born-parent variations. The actual
intrinsic source and complete joint channel reaction remain together
in the explicit unpaid observer history. All finite independent amplitudes
are permitted in these partial prices; no new observer payment closes the
family. A companion whole-fluid observer retains generated channels in
its state and pays the explicit parent sources from the same original
strain budget, retaining all diffusion and one finite original stock.
Its joint intrinsic source history remains open and is not identified
with remainder-only intrinsic work. Auxiliary passive controls are not
identified with fluid forces.
The Bellman, stochastic and continuation comparisons are analytic,
supported by exact full operators and original births; no new Lean PDE
certificate, moving-scale or whole-space result is claimed.

The [current-budget comparison](labs/README.md#current-budget-comparison-and-actual-whole-fluid-renewal)
retains variation near the actual remaining parent-strain allowance.
This preserves the complete physical Bellman comparison and halves the
quadratic part of the original growth cap, retaining all full-fluid
diffusion. Complete original NS recurrences separately identify the
whole-fluid intrinsic return: its leading coefficient changes sign with
parent amplitudes and is positive on an unbounded region. A locally flat
pure-heat branch shows why the older global budget envelope cannot cancel
that positive return. The sharper current-budget variation has no assumed
sign; its full original-history payment remains open. Exact full operators,
pressure-adjoint work and nine independent NS recurrences support the
analytic local-history, stochastic comparison and continuation arguments.
No new Lean PDE theorem, complete coupled-family payment, general-history
closure, moving-scale or whole-space transfer is claimed.

The [small-strain thermal gap](labs/README.md#uniform-small-strain-thermal-geometry)
now gives a uniform analytic bound over every passive control and every
cooling horizon. Below a fixed total-strain threshold, the original
coupled-family thermal geometry remains negative without any smallness
assumption on fluid amplitude. The complete pressure tensor and gradient
diffusion are retained. The current-budget value is consequently flat
on an explicit neighborhood. Actual original NS renewal can still be
positive there; a separately justified original short-horizon bank also
refutes a zero-allowance diffusion payment. Finite original signed
allowances remain possible and required. Exact invariant-sector covering
transports the passive estimate to matched integer scales while retaining
every actual parent segment; unrestricted lower-frequency controls and
changing-scale histories are not included in that transport. All-control
comparison, actual interval transfer and the signed-history consequence
are analytic, supported by complete operator and constant checks. Full
independent-family and general-history payment remain open.

The [complete intrinsic receiver change](labs/README.md#original-resources-absorb-the-complete-intrinsic-receiver-change)
now has an analytic all-prefix price. A full cubic polarization retains
all twelve nonlinear pressure pairings. Expanding around the whole fluid
charges every diffusion term to its existing full-fluid dissipation;
original channel smoothing and kinetic history pay finite growth and
additive budgets. Every independent finite family amplitude is permitted,
including positive returns and changing parent geometry. The early positive
whole-fluid return lies entirely in this mixed part. An additional original
bank and discount carry that payment through every compatible prefix.
The unpaid source is now the remainder's intrinsic work **together with**
the current-budget Bellman variation evaluated at the whole fluid. Its
complete signed history still requires one finite original allowance.
Exact full operators, two original NS recurrences and scalar prices support
the estimate; no new Lean PDE theorem or complete family payment is claimed.

Original kinetic dissipation pays the complete moving-parent source,
its derivative and its stochastic impulse at every finite amplitude.
A physically identified logarithmic/HJB potential has a nonnegative
periodic action reserve. The entire retained joint higher component also
has a complete mixed-pressure history payment, including all later feedback.
Its leading geometry depletes uniformly, while an additional compatible
orientation permits actual positive pressure returns. The payment therefore
follows the full history without requiring a permanent favorable sign.

The remaining sufficient contract bounds the finer fluid's own signed
pressure resultant on the same stochastic paths, before all same-datum
smooth prefixes. A signed finer pressure cost against diffusion is another
sufficient contract: an explicit Bellman comparison already pays its complete
combined parent. A reached finer field starts with favorable pressure work
and later reverses on one actual globally regular unforced history.
This permits finite bursts and rules out permanent depletion as its payment.
A separate complete original-prefix enclosure at viscosity `1/5000`
gives accumulated finer signed cost greater than `3.44e-7` by time `45/64`.
The same receipt also gives a positive excess against the full quartic
diffusion. Keeping direction-change diffusion sharpens the continuation
contract; a joint pressure/direction bound identifies its remaining bill.
The complete covariance evolution retains the nonlocal pressure response,
parents and mixed diffusion. An exact actual unforced datum with no retained
parent refutes permanent intrinsic covariance damping. Opposite velocity
phases have the same initial pressure variance and unsigned direction
measurements but opposite quartic pressure and vorticity work. A finite
original-data allowance may still pay the burst and all later returns.
A joint quartic-vorticity stock cancels the first exchange uniformly on the
original coupled family, but its complete next return is positive. Analytic
local histories at positive viscosity refute monotonicity of that fixed
stock even after an initially favorable viscous comparison. The original
signed-history allowance remains open.
An evolving z-independent component family has a complete analytic
original-data reserve for its signed direction/pressure history at every
amplitude. Its full three-dimensional defect retains horizontal feedback
and vertical pressure transfer. Actual original three-parent prefixes
refute the direct monotone-payment extension of that reserve: generated
horizontal gradients grow while the vertical fourth moment depletes.
An additional finite original renewal price remains open.
An original-ratio joint component weight cancels the first exchange, but
its complete next return changes sign. A kinetic-square correction with
original prices pays the whole first-renewal interval along actual
large-amplitude coupled-family flows. Later renewals must use its remaining
stock; the complete all-horizon family payment is open.
Arbitrary-amplitude finer payment, controlled changing scales and general
geometry are unresolved. Detailed derivations, prior
complete benchmark payments and exact checks are in the
[lab catalogue](labs/README.md).

The [cellular stochastic Bellman reserve](labs/README.md#actual-cellular-heat-release-and-one-original-bellman-reserve)
pays the complete joint pressure/gradient cost over all time for every
finite cellular-parent amplitude and every smooth periodic vertical datum.
An actual globally regular member nevertheless has a positive geometric
stock rate while kinetic energy decreases. It refutes universal favorable
heat and any subunit instantaneous diffusion payment. The original reserve
pays this release and every later return without resetting at a seam.
Exact full-field checks identify the scalar stochastic evolution and
Bellman algebra; the PDE construction and all-time payment are analytic,
not newly Lean-certified. These parents decay autonomously. Their
three-dimensional renewal defect retains internal parent feeding,
component pressure exchange and the changed pressure geometry; the full
independent coupled-parent payment remains open.

The [complete thermal reserve](labs/README.md#complete-thermal-payment-retains-original-coupled-parent-recharge)
extends the heat payment to smooth three-dimensional fields in both domains.
A nonnegative difference between the velocity fourth moment and the joint
pressure stock pays complete signed heat release, retaining every gradient.
The original coupled histories recharge this stock: their quartic pressure
work is positive while their joint geometric work initially depletes.
Small positive viscosity also refutes a zero-allowance extension of the new
pressure contract. A finite original history allowance remains possible.
The multiplier estimate, actual local transfer and conditional continuation
are analytic with exact checks, not new Lean PDE theorems. Full independent
family payment through the original transient remains open.

The [thermal/geometric switching test](labs/README.md#thermalgeometric-switching-preserves-a-complete-activation-bill)
identifies a limit of combining those two stocks. No fixed blend both
retains the favorable first coupled-family intrinsic return and pays all
complete thermal release without an additional allowance. Exact actual
cellular fields already separate the required weights. Evolving weights
retain an explicit activation cost and both interacting parent legs;
their full balance telescopes across compatible seams. The cellular
all-time payment also bounds this complete signed switching bill.
These are analytic implications supported by exact checks, not new Lean
PDE theorems. Datum-dependent weights, finite original allowances and the
full independent-family history payment remain available research targets.

The [positive-head reserve](labs/README.md#positive-bernoulli-head-pays-complete-classes-and-retains-a-nonlocal-cost)
preserves the original coupled family's first intrinsic depletion and
removes the negative-head heat channel on the entire unequal cellular
class. One physically identified stochastic/Bellman allowance pays every
finite parent amplitude and every smooth vertical datum over all time.
An exact actual planar datum nevertheless has a positive corrected-stock
rate greater than `33` while kinetic energy decreases: nonlocal pressure
has a negative matrix direction even when the scalar head is positive.
A finite original-vorticity reserve pays the complete signed history of
every mean-zero planar flow, including this burst and all nonlinear
pressure feedback. These PDE and stochastic payments are analytic with
exact full-field checks, not new Lean theorems. General 3D vorticity
retains stretching and stochastic deformation; its original history
payment through the full independent-family transient remains open.

The [original negative-head birth](labs/README.md#joint-original-geometry-pays-the-first-negative-head-birth)
retains the next complete three-dimensional pressure event. For every
finite nonzero independent parent amplitude and positive viscosity,
the two sheets and their shared phases give favorable intrinsic and
both-parent corrections, despite adverse individual regions. The
complete local history bill improves with heat, diffusion and the
changing stock all retained. Exact full recurrences support the analytic
local result; later renewal and an arbitrary-horizon reserve remain open.

The [evolving-head test](labs/README.md#evolving-original-head-geometry-renews-the-pressure-bill)
shows why that initial improvement cannot be imposed at later seams.
On the same actual original `3:1:1` unforced history at viscosity `1/5000`,
the complete clipping correction to the intrinsic pressure-and-heat bill
later has a strictly positive integral. The sign survives the moving
clipping boundary, complete observation tails, time variation and original
NS comparison errors. Both evolving pressure parents remain in the balance;
the result does not assert a positive total stock rate or a failure of
finite payment. This is an enclosed calculation with analytic physical
transfer, not a new Lean PDE theorem. A finite original reserve must pay
the change of geometry as well as benefit from its initial depletion.

The [selective heat Bellman reserve](labs/README.md#a-selective-heat-bellman-reserve-retains-the-original-geometry)
pays the complete signed viscous bill for every explicit heat history,
with a finite original bound in both stated domains. Its value vanishes
near the original shear, preserving the coupled family's initial depletion
at every fixed finite amplitude triple. The actual nonlinear recharge
retains cooling memory and both pressure parents; nonzero full commutators
prevent their replacement by the evolution of a cooled snapshot.
The complete independent-family pressure payment remains open. The value
construction, local PDE transfer and conditional continuation are analytic
with exact operator checks, not new Lean PDE theorems.

The [fixed-scale cooling payment](labs/README.md#original-energy-pays-every-fixed-scale-cooling-recharge)
pays the complete joint recharge beyond each prescribed positive cooling
scale along actual unforced histories, in both domains. Original kinetic
resources control the full nonlinear difference, including both parents,
without a future gradient cap. One nonnegative reserve carries the same
remaining time through compatible seams at every finite coupled-family
amplitude. Its price diverges as the scale approaches zero. The exact
stopping split therefore retains unpaid near-scale variations and intrinsic
pressure work. These are analytic results with exact full operator checks;
the complete family and general continuation payment remain open.

The [coherent-channel cap and pressure memory](labs/README.md#actual-coherent-channel-control-and-linear-pressure-memory)
give an original-energy bound for the entire one-coordinate part of actual
periodic histories, with full nonlinear feeding retained at every finite
amplitude. Stochastic smoothing makes that averaged stress cost integrable
in time. Its original cap normalizes a coercive stock containing the full
pressure response linear in generated modes. A complete positive-viscosity
phase example shows why this information is needed: identical energy and
cooling observations conceal opposite nonlinear pressure work. The correction
removes its first escape and preserves the original coupled family's
favorable first intrinsic return. These are analytic physical results with
exact complete operator checks, not new Lean PDE certificates. The evolving
corrected pressure history, mixed three-dimensional modes and whole-space
transfer remain open; the channel cap does not bound the full fluid.

The [complete original pressure-memory payment](labs/README.md#one-original-allowance-pays-the-complete-pressure-memory)
now controls the entire signed history of that linear correction at every
finite periodic coupled-family amplitude. One-dimensional stochastic
smoothing bounds the retained channels in L6; the full L3 pressure receiver
then pairs with the original kinetic bound on the generated remainder.
The resulting allowance is fixed before every same-datum prefix and is
carried through compatible seams. An enclosed later endpoint of the actual
original `3:1:1` history has negative memory: the correction adds to its
bill, and the finite original allowance pays that change. This refutes a
permanent discount, not finite payment. These are analytic physical results
with exact operator checks and an enclosed observer, not new Lean PDE
theorems. The remaining near-scale intrinsic pressure and heat-value
recharge, complete mixed 3D renewal and arbitrary-data continuation remain
open. Summing the memory reserve with the corrected stock recovers the
uncorrected stock plus a fixed constant; this payment alone does not bound
the entire fluid.

The [complete component reserve and 3D renewal](labs/README.md#an-evolving-component-family-has-a-complete-reserve-3d-feedback-renews-it)
connects actual passive-scalar stochastic viscosity, one original reserve,
compatible history composition and the periodic continuation consumer.
The horizontal fluid itself evolves nonlinearly with full pressure.
Both complete component sources remain in its arbitrary-3D defect;
neither is replaced by an autonomous prescribed parent. An actual smooth
history also crosses a singular pressure/stretching quotient chart while
the division-free reserve remains finite and pays the whole invariant
family. These are analytic physical payments and local PDE arguments
with exact checks, not new Lean PDE theorems. The complete original
coupled-family and arbitrary-data R3/T3 payments remain open.

The [joint transfer and original first-renewal price](labs/README.md#joint-component-transfer-changes-sign-original-diffusion-pays-its-first-renewal)
retains the full sixth family coefficients and canonical pressure. Equal
parents deplete the joint stock; a weak first parent renews it. The original
kinetic-square correction pays every compatible segment in the identified
first window, with no parent restart or fresh reserve. The actual local
transfer and payment are analytic with exact checks, not new Lean PDE
theorems or complete arbitrary-horizon continuation.

The [original transient and complete diffusion-paid tail](labs/README.md#an-original-transient-horizon-and-a-complete-diffusion-paid-tail)
reduces the remaining all-horizon history obligation to one original
transient interval. After small energy-enstrophy product entry, an analytic
reserve pays the entire later whole-fluid signed pressure/direction cost.
The original horizon and tail cap are explicit in both stated domains,
with a sharper mean-zero periodic clock. Existence through that horizon
remains the decisive open obligation. `DiffusiveTailReserve.lean` certifies
the stock calculus and conditional entry for literal whole-space NS
evolutions; it does not assume or prove arbitrary-data survival to entry.
The seven new audit reports use only the permitted standard axioms.
Complete physical tail transfer and periodic entry remain analytic.

The [convex joint receiver test](labs/README.md#convex-joint-receivers-deplete-first-but-the-complete-history-renews-the-stock)
retains the shared phases of `u1+u3` and `u1-u3`, with their full actual
pressure and nonnegative scalar diffusion. Its analytic original reserve
pays a common first window at every finite family amplitude. The same
fixed-price reserve subsequently fails on the enclosed original 3:1:1
history: its stock increases by more than `0.9` at time `45/64` and
viscosity `1/5000`. This refutes that payment law, while a finite original
allowance or an evolving correction remains open. Exact coefficients and
the inherited full-velocity enclosure are computational/analytic evidence;
no new Lean PDE theorem is claimed.

The [direct joint velocity payment](labs/README.md#direct-joint-velocity-stock-pays-the-complete-enclosed-prefix)
uses the same complete original history while measuring the quartic bill
directly. Continuous moment/diffusion polynomials and inherited full NS
errors give one original correction of `1/1000` through time `45/64` at
viscosity `1/5000`. Viscosity pays the integrated hidden second-derivative
error; H1 error alone is not used to assert a pointwise pressure sign.
The reserve carries its spent credit through every seam. Exact scaling
transports the payment to every finite positive amplitude at one fixed
amplitude/viscosity ratio. This is a paid finite periodic prefix, not
complete independent-parameter family closure or whole-space transfer.
The physical transfer remains analytic/computational, not newly
Lean-certified. Payment through the original transient is still open.
A separately specified smooth datum has exact positive joint-stock renewal
while kinetic energy decreases. Its actual local unforced transfer refutes
universal monotonicity of the direct stock, not a finite original payment
or reachability from the original seed.

The [initial family depletion and cumulative pressure payment](labs/README.md#initial-joint-family-depletion-and-cumulative-pressure-payment)
separates a positive local mechanism from the remaining whole-history
estimate. The complete joint velocity quartic initially lies below its
heat forecast at every nondegenerate original amplitude ratio and every
positive viscosity. A symbolic viscosity identity and independent full
derivative recurrences retain all generated geometry and pressure.
The conditional reserve pays later positive rates from earlier depletion
if one original constant bounds the stock change plus accumulated radial
diffusion before every same-datum smooth prefix. Its stochastic bill is
identified on the actual fluid's common backward viscous paths.
The uniform cumulative bound through the original transient remains open;
an initial sign or a finite numerical prefix does not supply it.
These physical implications remain analytic with exact checks, not new
Lean-certified PDE results.

The [compensated parent pressure payment](labs/README.md#an-original-kinetic-square-reserve-pays-compensated-parent-pressure)
retains the first generated parent's phase and every higher mode. An
original kinetic-square reserve pays the observed parents' compensated
pressure exchange on every actual smooth periodic prefix, at every finite
amplitude. Adding it to the complete quartic gives an exact evolution
identity with nonnegative diffusion and one explicit hidden-pressure defect.
An analytic positive-viscosity history from the original coupled family
refutes a zero allowance for that remaining defect, including the full
available diffusion. A finite full-datum signed allowance remains open.
The exact full-field checks support the analytic physical arguments;
no new Lean PDE result or complete family payment is claimed.

The [shared reserve across observed scales](labs/README.md#one-original-reserve-pays-compensated-parents-at-many-scales)
extends this payment to any finite set of the scaled parent frames, with
one original allowance independent of the number of scales. Smoothly
changing observation weights have an explicit cost in the same balance.
All cross-scale pressure and hidden feedback remain in its signed defect;
the complete continuation estimate is still open. The physical payment is
analytic with exact full-field checks, not a new Lean PDE theorem.

The [generated-energy correction and paid returns](labs/README.md#generated-energy-repairs-the-first-hidden-return-later-returns-can-be-paid)
adds the complete orthogonal remainder's kinetic energy to the parent
compensator. One original kinetic-square stock pays its expanded source
on every smooth periodic history. The corrected first hidden-pressure
return depletes at every nondegenerate original parent ratio and every
positive viscosity. An explicit stochastic shear history later returns
stock while staying within its original allowance over all time; a small
three-parent perturbation retains the return on a fixed interval. Equal
visible parents and hidden energy can still conceal opposite signed
pressure bills. These are analytic physical results with exact checks,
not new Lean PDE theorems. The uniform complete coupled-family history
payment remains open.

The [whole viscous-age pressure repair](labs/README.md#whole-viscous-age-payment-of-the-first-hidden-pressure-return)
extends the first-return calculation through its entire thermal lifetime.
One stronger original weight makes the cumulative amplitude-eight pressure
defect nonpositive at every viscous age and parent ratio. Exact comparison
cascades establish this continuum sign; later positive rates spend earlier
depletion. An original analytic remainder gives a complete carried reserve
for the specified small coupled flows. Actual coupled histories also expose
a positive original cumulative pressure defect for the earlier weight and
a delayed positive rate for the preferred weight. These are analytic
physical transfers with exact checks, not new Lean PDE certificates.
At large amplitudes the untruncated higher returns remain unpaid; finite
coefficient prices do not establish their convergence or family closure.

The [complete reference-pressure payment and reached self renewal](labs/README.md#complete-triangular-reference-pressure-payment-and-reached-self-renewal)
uses an independently known stochastic triangular NS reference and retains
the full nonlinear deviation from it. At every independent finite parent
amplitude, one original price pays all reference strain and mixed pressure;
the unknown deviation's own signed pressure history stays explicit.
On an actual original coupled history, its first self-pressure return is
positive. An analytic uniform local transfer at fixed positive viscosity
gives positive accumulated intrinsic work even against all quartic
diffusion. This refutes a zero intrinsic allowance, not finite original
payment or regularity. A common original bound on that self-history would
control the actual full quartic and the established continuation premise.
These physical results are analytic with exact checks, not new Lean PDE
theorems or complete family closure. Compatible segments retain the same
reference clock, complete deviation and spent resources.

The [canonical relative-pressure stock](labs/README.md#canonical-pressure-stock-has-a-complete-parent-price-but-retains-intrinsic-renewal)
adds the full canonical pressure variance to this evolving comparison.
Its nonlocal pressure-transport commutator and both parent coupling legs
have one finite original price at every independent amplitude. The
uniformly coercive scalar subtraction still has a positive intrinsic
burst on actual coupled histories, with its complete viscous term kept.
Cancelling the first burst requires a coefficient that makes the stock
negative on some smooth planar data. This limits that scalar correction;
it does not refute finite original payment, a stronger positivity law on
the reached family, or regularity. The estimates and actual local transfer
are analytic with exact checks, not new Lean PDE theorems. Complete
signed intrinsic payment remains the family obligation.

The [signed relative Bernoulli stock](labs/README.md#signed-pressure-speed-stock-pays-the-complete-first-coupled-return)
retains pressure-speed correlation in a universally positive square.
Its complete reference interaction has one original price. The first
intrinsic return depletes across the original parameter family; uniform
factored local remainders pay a complete initial window at every independent
finite amplitude, including arbitrarily small parent ratios. The next
generated coefficients compete with depletion, without by themselves
proving a later reversal. The actual-fluid stochastic generator retains
the signed material-pressure and gradient-tensor bill. A finite original
common-prefix bound on that bill would control the established continuation
premise; complete later history payment remains open. These are analytic
physical results with exact full-field checks, not new Lean PDE theorems.

The [later signed Bernoulli return](labs/README.md#viscosity-pays-a-later-signed-bernoulli-pressure-return)
occurs on the same original unforced coupled history. Its integrated
intrinsic pressure contribution becomes positive near time `2`, while
the complete viscous contribution covers it on the checked window.
One credit fixed in the original datum pays every positive weighted
cost there. The transfer retains the complete stochastic reference,
all pressure outputs and viscosity-paid hidden derivative errors.
Exact scaling transports this window to every finite amplitude at one
fixed amplitude/viscosity ratio. The entire intervening history and all
independent ratios remain open. This is analytic/computational evidence,
not a new Lean PDE theorem or a full-family continuation result.

The [complete Bernoulli source evolution](labs/README.md#evolving-the-complete-signed-bernoulli-return)
identifies how that return changes under viscosity, intrinsic motion and
the entire parent interaction. Intrinsic motion supplies three fifths
of its leading initial decrease; the parent interaction supplies two fifths.
The next generated corrections distinguish the parents' geometric roles.
Viscosity initially increases the negative return toward zero, while the
complete initial stock remains paid. Thus contraction of every derived
signed observer cannot replace payment of the joint physical bill.
These universal coefficient checks and analytic local transfers do not
bound renewal over the full original transient; that remains open.

The [renewed intrinsic source](labs/README.md#renewed-intrinsic-source-on-the-same-paid-unforced-history)
is enclosed on that same original history near time `2`. The complete
source gradient, every pressure output and higher comparison errors are
retained; original diffusion pays their hidden derivative norms.
The integrated intrinsic source exceeds `5e-7`, while the enclosing
visit retains its paid complete viscous bill and original credit.
Thus initial intrinsic depletion can renew without external forcing;
finite original payment survives this particular test. Complete
independent-parent, all-prefix payment remains open. The physical
transfer is analytic with exact/enclosed arithmetic, not a new Lean PDE theorem.

The [signed pressure-rate control](labs/README.md#signed-pressure-rate-control-and-the-cost-of-changing-its-direction)
tests a smooth evolving correction of that stock. A present-rate forecast
with fixed positive elapsed time can undo initial depletion on actual
unforced histories, including viscosity. A regularized signed scalar choice
retains quartic coercivity and gives additional initial intrinsic depletion
at every independent finite parent amplitude. Its complete physical rate
keeps the material pressure-direction work and all parent feedback.
The changed stock still needs its own original cumulative price; the earlier
parent discount cannot be inherited without an estimate. These local
physical comparisons are analytic with exact checks, not new Lean PDE
theorems, a dynamic HJB supersolution or complete family payment.

The [material parent pressure price](labs/README.md#material-parent-pressure-work-retains-a-derivative-viscosity-can-pay-it)
retains both parent legs and the nonlinear projection commutator. A fixed
slow observation can conceal a pressure-direction rate growing with hidden
frequency, even on globally regular actual histories of equal initial energy.
The complete commutator leaves one finer derivative. A critical Fourier
comparison based on Lei–Lin's method lets viscosity pay that derivative and
the changed scalar observer's entire parent work from one original reserve.
It retains all generated modes and all compatible segments. The initial
critical margin is explicit; arbitrary independent coupled-family amplitudes
and the remaining intrinsic/heat pressure history remain open. These physical
payments and continuation transfers are analytic with exact checks, not new
Lean PDE theorems or the universal official-statement bound.

The [pressure-control release and shared reserve](labs/README.md#heat-releases-a-pressure-control-discount-one-shared-reserve-pays-the-burst)
tests the complete signed parent/heat bill beyond that whole-receiver margin.
An actual globally regular family has vanishing fine energy but a finite
selected-stock increase on its fast viscous clock. Heat removes the packet
that supplied the prediction discount; the full kinetic energy decreases.
Retaining that discount in one nonnegative account pays its net release,
and an explicit thermal reserve covers the full gradient cost on each
prescribed short window. The analytic actual-flow transfer retains every
parent and generated mode. The window shrinks with the frequency; complete
independent-amplitude, all-prefix family payment remains open. Exact checks
support these arguments; no new Lean PDE theorem is asserted.

The [joint pressure/gradient control](labs/README.md#a-joint-pressuregradient-control-earns-a-carried-history-gain)
retains the gradient information needed to price that discount. Its earned
diffusion gain is nonnegative, and one carried account improves the complete
cumulative bill on every actual smooth history. The control has a nonzero
birth on the original coupled family; an explicit actual datum refutes
universal pressure/gradient agreement. The complete reference interaction
has an original integrable coefficient at every independent amplitude,
without the previous critical receiver margin. Changes in the actual
parents stay in the remaining nonlinear history. A signed bound on the intrinsic
and heat history would give the continuation premise. That bound is open;
the analytic control comparison is not a full-family regularity theorem.

The [later complete gradient payment](labs/README.md#viscosity-pays-a-later-renewal-with-the-complete-gradient-bill)
returns to that original unforced history. Its intrinsic renewal is positive,
but viscosity pays the complete signed bill even after all pressure and
direction gradients are retained. One original allowance pays every prefix
of the checked visit; the full visit has a strictly negative residual cost.
The control discount and original clock are carried through its seams.
Exact amplitude scaling transports this payment along the stated
amplitude/viscosity ray. The intervening history, independent parameter
ratios and complete original transient remain open. The physical transfer
is analytic with enclosed arithmetic, not a new Lean PDE theorem.

The [complete original-prefix reserve](labs/README.md#one-original-reserve-pays-a-complete-unequal-parent-prefix)
pays every prefix from time zero through `45/64` for
`u0=(3cos y+cos z,0,cos x)` at viscosity `1/5000`. One original allowance
of `1/500000` retains the complete intrinsic, heat and gradient costs,
all generated parents and the incoming comparison errors. The last slab
has a strictly positive intrinsic return, yet the complete final balance
is below `-1/25000`. Earlier depletion can pay later positive bursts
without restarting the account. Exact amplitude scaling transports this
finite-prefix payment along the stated viscosity ray. Every independent
parameter ratio, the complete original transient and general R3/T3 payment
remain open. The actual PDE transfer is analytic with enclosed arithmetic;
no new Lean declaration or axiom is introduced.

## Pinned dependencies

- OpenAI/NavierStokesAndEuler:
  `f9e8bc5b38b6e212696e8a30e3e91517af887bbd`.
- tristanbuckmaster/fluid_lean, package `euler-blowup`:
  `d0124689230b58b4f86e7b90ac59de06404b3b6b`.
- Mathlib `v4.36.0` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The shared project pins the Mathlib revision and transitive dependencies
in its Lake manifest.

Upstream sources remain in their original package with their original
attribution and licenses. `MettapediaNS.UpstreamAudit` imports the actual
pressure-commutator, viscous-propagator, and arbitrary-positive-viscosity
periodic uniqueness theorems and prints their axioms. It also imports the
existing coherent-pair estimate from the canonical MeTTapedia source tree.
It does not replace their analytic hypotheses with assumptions about the
desired global regularity conclusion.

### Paper and formal statement correspondence

The October 6 [Bastounis--Circelli--Hansen preprint](https://arxiv.org/abs/2610.08144)
identifies differences between OpenAI's manuscript and its formalization.
Direct comparison on October 15 with the pinned source confirms:

| Manuscript | Actual imported declaration |
| --- | --- |
| Lemma 8.6, (8.19): four additional input derivatives | `SmoothFamilyTorusInverse.norm_derivativeWord_inverse_le`: five |
| (10.19): localized pressure flux expressed using `B_R` | `NavierStokesR3.PressureFlux.exists_uniform_actual_pressure_flux_bound`: also uses the localized gradient norm `A_R` |

These declarations and the latter estimate's consumer,
`NavierStokesR3.WholeSpaceUniqueness.classical_uniqueness_on_Icc`, are in
`UpstreamAudit`. The consumer uses the formal estimate with its gradient
term. The comparison neither recovers the stronger manuscript estimates
nor refutes the forced comparator theorem. A kernel check certifies the
formal statements; it does not certify correspondence with every written
argument. No dependency revision is changed.

## Boundary reduction and hidden histories

The [positive accumulated finer cost](labs/README.md#a-complete-original-history-exceeds-the-finer-diffusion-allowance)
starts from `(3cos y+cos z,0,cos x)` with an empty finer field and exact
physical viscosity `1/5000`. Forty-five continuous reference intervals,
complete continuum residuals, rational time quadrature and a joint-source
`L2/H1` comparison enclose an actual unforced smooth prefix through `45/64`.
Its integrated signed cost is greater than `3.44e-7`. This refutes zero
allowance and permanent absorption by the selected diffusion share.
The older cost's lower-bound identity drops nonnegative diffusion; it
supplies no upper bound on that cost. The exact endpoint-plus-parent
expression also encloses the full-diffusion cost between `3.44e-7` and
`3.503e-7`. Finite full-datum payment remains open.
The enclosure and PDE comparison are analytic/computational under the
stated arithmetic model, not new Lean PDE theorems.

The [direction-diffusion and joint pressure history](labs/README.md#direction-diffusion-and-the-complete-joint-pressure-history)
keeps the finer velocity's regular direction-change dissipation after the
complete parent price. An exact geometric inequality links signed pressure
work to that dissipation and the joint pressure correlation. Its complete
evolution retains both parent legs, the transport commutator and mixed
diffusion. An actual all-time cellular calibration has nonzero pressure
variance but zero pressure work, so preserving signs can avoid unnecessary
cost. The signed original-history payment is open. These are analytic
physical derivations with exact checks, not new Lean PDE theorems or an
identification with vorticity-direction coherence.

The [intrinsic covariance feedback test](labs/README.md#intrinsic-pressure-covariance-can-grow-without-retained-parents)
constructs an actual smooth local unforced flow on a higher periodic
sublattice, so all retained parents remain absent. At positive viscosity,
pressure covariance and enstrophy initially grow while signed quartic
pressure work and the fourth moment decrease. The opposite phase reverses
those signs despite equal initial unsigned measurements. A complete
cellular calibration also prices its positive derived observer source from
one original reserve. Permanent covariance damping fails; a finite signed
history payment remains open. These are exact calculations and analytic
local PDE arguments, not new Lean PDE theorems or reachability from the
initially empty-tail three-parent family.

The [joint quartic-vorticity return](labs/README.md#a-joint-quartic-vorticity-stock-cancels-once-and-then-rebounds)
tests the entire original three-parent family. A coefficient fixed by the
original geometry cancels the first pressure/vorticity exchange at every
ratio. Complete exact fourth coefficients are strictly positive when all
three parents are present. A uniform local solution expansion retains
positive viscosity: sufficiently large finite amplitudes first improve the
heat forecast, then take this joint stock above its original value while
kinetic energy decreases. This refutes monotonicity of the specified stock,
not a finite original allowance or regularity. The field identities are
exact; the local PDE transfer is analytic, not newly Lean-certified.

The [reached finer joint reaction](labs/README.md#the-reached-finer-reaction-changes-sign-with-the-parent-ratio)
tests the remaining finer fluid directly. A correction fixed from its
actually generated seed balances the first pressure/vorticity exchange;
the next complete return changes sign at a parent-ratio threshold between
`1.09` and `1.10` in the `alpha:1:1` family. Actual positive-viscosity
prefixes at large finite amplitudes refute pointwise damping of this
correction even against its complete viscous loss. A complete all-amplitude
parent price gives a precise joint signed-history continuation contract.
It does not establish positive accumulated cost, failure of a finite
allowance or equivalence with the pure-pressure contract. The local PDE
transfer, parent comparison and continuation identification are analytic
with exact checks, not new Lean PDE certificates.

The [reachable finer pressure reversal](labs/README.md#generated-finer-pressure-reverses-along-one-actual-history)
follows the same coupled-parent datum with an initially empty finer field.
Its complete fourth coefficient changes geometry as its viscous lifetimes
evolve. Exact exponential bounds and an original analytic remainder give
negative early own-pressure work and a later positive value in one actual
global smooth unforced flow. The explicit seed is extremely small; this
does not leave the perturbative region or refute a full-datum allowance.
The actual combined parent has a complete all-amplitude source payment.
Its Bellman consumer isolates a signed finer pressure cost as an alternative
to the stronger resultant bound. Both complete finer contracts remain open.
The physical PDE construction and history estimates are analytic with exact
checks, not newly Lean-certified.

The [joint geometric pressure payment](labs/README.md#joint-geometry-reverses-while-its-complete-pressure-influence-is-paid)
retains the entire two-direction symmetry-compatible band three and a named
band-five shear. One original kinetic reserve pays its complete canonical
pressure influence on all remaining fluid at every amplitude, even when
that fluid changes its motion. Actual stochastic smoothing bounds the
total absolute impulse. Equal-energy data with the same benchmark symmetries
have opposite higher-fluid pressure returns; reachability from the original
three-mode datum is not asserted. The complete leading coefficient still
has a uniform depleting law at all parent ratios and viscous ages.
A separate near-shear construction shows that a zero visible-parent action
cannot price arbitrary higher pressure without an additional initial stock.
The remaining finer resultant and the arbitrary-data goal stay open.
The physical history payments and local PDE transfers are analytic with
exact checks, not new Lean theorems.

The [complete stochastic parent memory](labs/README.md#stochastic-viscosity-pays-the-complete-parent-memory)
uses actual kinetic dissipation to pay the entire source gradient, then
viscous smoothing to bound its complete expected absolute impulse on the
same fluid's backward trajectories. It retains generated parents and their
feedback at every finite amplitude. Its exponential moment identifies a
logarithmic/HJB potential and a nonnegative action reserve on the torus.
General fixed-interface payments apply in both domains, with prices growing
with resolution. The remaining signed higher-pressure resultant has a precise
continuation consumer; neither it nor domination by the HJB reserve is proved.
The first autonomous higher pressure return depletes uniformly in the
complete leading two-shape class, while changing parents drive the earliest
positive pressure concentration. The entire compatible band permits both
signs; a permanent favorable sign does not follow. The physical
history estimates and reconstruction remain analytic with exact checks.

The [complete material-parent payment](labs/README.md#the-complete-material-parent-is-paid-signed-pressure-renewal-remains)
retains the internally generated low source and both orthogonal parts of
the actual higher fluid's material equation. Original kinetic dissipation
pays their entire squared norm at every finite amplitude. An explicit
Bellman supersolution pays the resulting fourth-moment work without
resetting the original reserve or horizon at a seam. The unpaid cost is
signed higher self-pressure concentration against diffusion; one finite
allowance before all same-datum prefixes gives an order-one continuation
bound. Actual local positive-viscosity histories refute permanent favorable
pressure sign and zero allowance, even during vorticity depletion. They
do not refute a finite full-datum payment or construct blowup. The physical
estimates, stochastic identification and PDE transfers are analytic with
exact checks, not new Lean theorems or identification with frame energy.

The [moving-parent pressure payment](labs/README.md#the-complete-moving-parent-pressure-has-an-original-history-payment)
retains the entire actual parent, both mixed pressure directions and every
output. Incompressibility puts the mixed derivative on the parent; original
kinetic dissipation pays its full pressure-gradient history at every finite
amplitude. A common-noise stochastic flow observes exactly this spatial
cost. General fixed-frequency interfaces have explicit periodic and
whole-space prices that grow with resolution. The remaining higher
self-pressure is generated even during initial depletion. Its uniform
original-data payment, or the signed higher-stretching alternative, remains
open. The new estimates and continuation transfer are analytic with exact
checks, not new Lean PDE theorems or an identification with frame energy.

The [higher-tail renewal](labs/README.md#a-depleting-higher-tail-also-renews-stretching)
retains the entire actual first generated band. The next complete nonlinear
correction has positive accumulated work in each of its three parent
channels, with an explicit original-data payment. An analytic global
small-data comparison establishes positive correction work in actual
histories. For `(2cos y+cos z,0,cos x)` at viscosity `1/4`, forty-eight
continuous residual intervals and a derivative-error balance also enclose
a positive later higher-tail return after initial depletion, including
the original history weight. This rules out permanent higher-tail depletion;
the complete higher remainder and a scale-summable payment remain open.
The physical results are analytic/computational, not new Lean PDE theorems.

The [complete actual generated band](labs/README.md#the-entire-actual-generated-band-has-a-paid-joint-interaction)
retains all three symmetry-compatible shapes and their joint source,
including the internally generated band-six output. One original-data
reserve pays its entire interaction with the higher fluid at every finite
amplitude and on every available smooth prefix. Exact projection preserves
strict continuation dissipation. The higher tail's complete leading
coefficient is depleting for all time; the complete higher nonlinear
defect, scale-uniform prices and arbitrary-data payment remain open.
The physical estimates are analytic with exact checks, not new Lean PDE
theorems. Separate cancellation of each shape is insufficient.

The [later residual renewal](labs/README.md#a-depleting-residual-later-renews-stretching-in-actual-unforced-flows)
retains the same actual parents and child. Competing interactions with
different viscous lifetimes reverse the initial depleting sign; a global
analytic comparison establishes positive later and accumulated weighted
work in actual small-data unforced flows. An original-data reserve pays
the complete leading return at every finite amplitude, leaving the exact
higher nonlinear defect and its continuation contract open. These results
are analytic with exact checks, not new Lean PDE theorems or a refutation
of a finite history payment.

The [aligned-child payment](labs/README.md#an-aligned-child-has-a-complete-geometric-payment-and-a-depleting-residual-return)
retains the actual first-source history and pays its entire interaction
with remaining descendants from original kinetic dissipation at every
finite amplitude in the coupled family. The residual's first nonzero
self-stretching return is depleting. A separate dissipation transfer
preserves strict viscosity slack for the continuation consumer. Later
residual histories, changing scales and arbitrary-data payment remain
open. These are analytic estimates with exact checks, not new Lean PDE
theorems; the aligned linear response is not the whole generated fluid.

The [actual generated-parent estimate](labs/README.md#actual-generated-parents-have-paid-inputs-and-positive-self-stretching)
pays all original-parent inputs to the generated gradient energy at every
finite amplitude in the coupled family. It also pays the original-parent
motion in the full stretching-rate equation, retaining pressure and signed
mixed diffusion. Complete actual NS jets give positive generated
self-stretching across the amplitude family. Uniform local theory then
shows that a fixed viscous fraction alone cannot pay its burst, including
the actual history weight. A finite full-datum allowance for all later
generated-parent returns remains open. These are analytic results with
exact checks, not new Lean PDE theorems or an unforced blowup construction.

The [complete reciprocal history](labs/README.md#a-physical-bellman-reserve-pays-a-complete-reciprocal-history)
combines 266 enclosed physical intervals with an analytic viscous tail.
For its stated periodic datum and viscosity, the original stochastic
pressure fourth moment stays below 3.27 for all time, and one allowance
of 168 pays the ordinary signed stretching budget on every prefix.
The gradient reserve's exact defect retains both stretching and forcing
work. This is an analytic/computational result under the stated arithmetic
model, not a new Lean theorem or an arbitrary-data bound.

The [complete heat-remainder equation](labs/README.md#the-complete-heat-remainder-retains-pressure-parents-and-mixed-diffusion)
identifies the higher return requiring an all-amplitude payment in the
three-parent family below. It retains the full pressure Hessian, inherited-parent work and
mixed diffusion contractions. Exact Fourier fixtures check the equation;
they do not establish a sign or a complete history estimate.

The [surviving-parent history](labs/README.md#surviving-original-parents-determine-the-complete-viscous-return)
identifies the complete late coefficient from the joint change and
surviving phases of the original modes. Actual unforced projected balances
give a finite original-data payment for their total variation at every
finite amplitude. A continuous Fourier residual certificate also encloses
a phase reversal of the original vertical mode in a fully coupled datum.
For its unit-amplitude member at viscosity 1/4, 288 enclosed intervals
reach a viscous tail and pay the entire higher stretching return, with
one ordinary signed allowance of 63. The original-parent reserve proves
that the vertical reversal persists thereafter. The all-amplitude family
and generated-parent payment at arbitrary scales remain open. These are
analytic/computational results, not new Lean PDE theorems.

The [distinction-history application](labs/README.md#distinction-observers-separate-exact-history-cost-from-a-paid-upper-comparison)
connects a real-valued d-calculus observer to actual gradient energy and the
existing signed history reserve. Lean certifies that a datum-fixed uniform
margin below observer saturation implies whole-space continuation. A complete
coupled-parent calculation gives a strictly depleting next nonlinear correction
in every parent channel, while equal energy/source summaries conceal different
signed costs. The physical comparison is analytic with exact certificates;
the higher nonlinear remainder and arbitrary-history reserve remain open.

The [coupled caloric return](labs/README.md#a-non-self-interacting-heat-source-generates-a-paid-coupled-return)
follows a periodic family whose original heat source has zero
self-nonlinearity at every time. Actual pressure nevertheless generates
a transverse parent, and the full heat remainder develops positive
self-stretching at seventh order in time. Its complete leading joint
amplitude coefficient is positive over all time and has an exact finite
payment. A positive remaining tail augments the existing original-parent
reserve; the higher nonlinear return is retained as an explicit open
history estimate. These are exact coefficient calculations and analytic
PDE consequences, not arbitrary-data closure or new Lean theorems.

The [complete spherical-cutoff test](labs/README.md#complete-spherical-cutoffs-also-permit-amplifying-memory)
shows that derivative-weighted first memory can amplify even with an
ordinary frequency ball. An exact parameter family supplies a positive
return at every prescribed positive Sobolev order, with pressure and
all generated outputs retained in actual three-dimensional NS jets.
Its triangular member has an explicit all-time gradient payment; adding
the third-direction coupling creates a transverse parent that the
triangular payment does not control. This refutes a sign shortcut while
retaining the need for a finite full-history allowance. The results are
analytic with exact checks, not new Lean PDE theorems.

The [generated-memory payment](labs/README.md#kinetic-memory-is-passive-but-derivative-weighted-feedback-can-amplify)
separates kinetic passivity from the stronger observations needed for
continuation. An exact all-prefix kinetic balance pays the net feedback
from an initially empty component. A coherent three-dimensional example
nevertheless has positive feedback at every Sobolev order at or above the
critical half derivative. Its fixed finite frequency interface has one
omitted pair; that calculation alone does not refute a sign claim for a
pure spherical cutoff. The next test above supplies that missing case.
For every fixed bounded band, an explicit original-energy reserve pays
the absolute weighted feedback on both domains. The cost grows with
bandwidth, leaving the all-scale history estimate open. These results
are analytic with exact checks, not new Lean PDE theorems.

The [generated-mode return](labs/README.md#generated-modes-grow-while-their-first-parent-return-is-depleting)
follows the convex-completion datum through actual nonlinear generation.
The first feedback into its original modes depletes their kinetic,
gradient and quartic-gradient observations, while the newly generated
modes more than offset the gradient loss. A complete-residual computation
encloses a finite actual unforced prefix whose full gradient energy exceeds
its initial value even though the original modes' share has fallen.
The reference with generated modes deleted is explicitly a Galerkin model;
its discrepancy from the full flow is calculated, not assumed away.
These are analytic and computational results, not new Lean PDE theorems.
Repeated renewal and the arbitrary-history allowance remain open.

The [convex pressure completion](labs/README.md#convex-completion-pays-history-inputs-but-retains-self-amplification)
adds a positive quadratic/quartic stock to the joint cubic pressure correction.
Its complete diffusion and window aging are favorable, and all inherited
inputs have an explicit original-data history payment. The remaining signed
self-reaction and weighted pressure budget would imply continuation, but is
open. An actual unforced periodic flow increases every member of the tested
full-gradient completion family while both pressure and viscosity oppose
that growth. This rules out automatic monotonicity of that family, including
datum-selected parameters; it does not rule out a finite history allowance.
The derivation is analytic with exact checks, not a new Lean PDE theorem.

The [joint created-pressure estimate](labs/README.md#joint-strain-and-rotation-retain-a-classical-pressure-cancellation)
transfers a classical pressure homogeneity identity to the actual created
gradient, retaining its inherited-parent correction. It bounds the joint
strain-and-rotation pressure work by explicit gradient costs and a favorable
pressure square. Selecting a spatial region adds an exact boundary flux.
A complete NS example gives positive created-pressure work, so the inherited
correction cannot be discarded. The pressure-cancelling cubic combination
is a null integral for the full gradient and supplies no coercivity there.
The arbitrary-history geometry bound remains open; the new application is
analytic with exact checks, not a new Lean PDE theorem.

The [matched pressure-history test](labs/README.md#identical-local-fluid-and-pressure-can-hide-different-parent-decay)
constructs two compact unforced data with identical velocity and pressure
throughout a core region, and identical scalar integer isotropic Sobolev
norms, whose next pressure responses differ. Permuting the widths of
equal-energy remote vortices preserves their initial pressure footprint
while changing their viscous decay. The missing first-response information
is the parents' directional gradient-dissipation tensor. Its initial
pressure response has an explicit bound in terms of total parent
dissipation at fixed separation. Actual short-time vorticity comparisons
retain the full NS evolution; later geometry and repeated renewal remain
open. These are analytic results with exact algebraic checks.

The [local-gradient reserve obstruction](labs/README.md#internal-pressure-obstructs-a-universal-local-gradient-reserve)
uses actual compact unforced data to show that a fixed smooth function
of the current local velocity gradient, nonincreasing for every such
flow, must be constant. It reuses the exact internal-pressure response
of disjoint fluid packets. Two explicit data with the same local core,
energy and integer isotropic Sobolev norms have opposite initial strain
geometry changes; their created strain and complete cubic production
also have opposite leading signs. This rules out the stated local
monotonic shortcut, while leaving history reserves and finite full-datum
allowances open. The theorem is analytic with exact algebraic checks.

The [created-strain geometry estimate](labs/README.md#created-strain-geometry-with-its-full-history-correction)
transfers the created-gradient budget to a signed strain determinant,
paying the non-gradient correction from the inherited-history bounds.
It identifies a precise geometric regime in which diffusion and window
aging control every prefix. Propagating that regime for arbitrary data
remains open. A smooth cyclic NS example shows why the correction must
be retained: it cancels the apparent geometric production at leading
order. The complete geometry equation retains pressure, rotation,
parent interactions and signed spatial-derivative terms. These results
are analytic with exact checks, not new Lean PDE theorems.

The [created-gradient energy estimate](labs/README.md#the-created-gradient-energy-pays-inherited-parents-and-pressure)
pays the moving-window terms, mixed-parent interactions and pressure work
in one actual gradient-history energy balance. Drift-independent viscous
smoothing controls the averaged parent from the original energy, while
the exact full-gradient pressure cancellation transfers its work to that
average. The remaining signed budget concerns the created tensor's own
cubic reaction, with viscosity and window aging retained. Explicit actual
local histories give both signs of that reaction. Its arbitrary-history
allowance remains open; the new derivation is analytic with exact checks,
not a Lean PDE proof or a global regularity theorem.

The [shared gradient-history estimate](labs/README.md#shared-viscous-history-retains-the-creation-of-new-gradients)
uses the actual common transport-diffusion history to relate stress memory
to the velocity gradient. The relation must retain newly created gradients:
a cyclic unforced example defeats the source-free heat relation, both
periodically and after a controlled compact whole-space localization.
The exact repair separates an averaged-history cost paid by initial energy
from a weighted deformation-and-pressure source cost. A finite bound on
that remaining source cost would imply the memory-alignment continuation
criterion. It remains open. These are analytic results with exact checks;
no new Lean PDE theorem or arbitrary-data regularity claim is added.

The [memory-alignment stretching bound](labs/README.md#the-stress-memory-deficit-controls-actual-vorticity-stretching)
connects the actual viscous stress memory to ordinary vorticity stretching.
A smooth tensor reserve pays the time integral of a nonnegative deficit;
a bound on the time integral of its square would give the existing
continuation criteria on both domains. The full deficit evolution retains
pressure and mixed spatial derivatives. An explicit smooth unforced periodic
datum makes the deficit initially increase, ruling out automatic monotonicity
for the stated datum-fixed regularizer. The stronger time estimate remains
open. The derivation is analytic with exact checks, not a Lean PDE proof.

The [bounded-amplitude memory work estimate](labs/README.md#bounded-amplitude-memory-pressure-fits-the-joint-history-balance)
uses the stress-memory concentration bound to absorb part of the actual joint
memory-pressure work. For any original-data amplitude ceiling, this work
costs small fractions of the existing diffusion and joint stock plus an
explicit finite allowance. No minimum memory age or spatial wavelength
is assumed. The continuation implication now leaves the excess above
that ceiling together with fine-pressure generation and the full transport
commutator. Those terms remain open. The estimate is analytic with exact
constant checks; it adds no Lean certificate or global regularity claim.

The [stress-memory concentration bound](labs/README.md#the-full-stress-memory-has-an-original-energy-concentration-bound)
limits the space-time volume occupied by large viscous memory, including
arbitrarily recent memory, on every available smooth unforced prefix.
A capped tensor reserve retains changes of direction and gives weak
space-time bounds for both the full memory and its gradient. The bound
also controls the memory-pressure factor in a joint work pairing; the
required receiver norm remains unpaid. Actual NS scaling explains why
small occupied volume alone cannot supply the continuation estimate.
This reuses classical truncation estimates and is analytic with exact
checks, not a new Lean certificate or a global regularity result.

The [full enstrophy return](labs/README.md#parent-depletion-can-coexist-with-growing-full-enstrophy)
connects the swirl calculation to the ordinary stretching budget. For an
entire annular-profile family, the kinetic parent return is depleted but
the full enstrophy exceeds its original heat forecast. After scaling the
initial amplitude, an actual unforced periodic interval exceeds the
zero-allowance renewal budget and has increasing enstrophy. The parent
depletion and full-fluid growth can hold at the same endpoint, with all
pressure, viscosity and original-field feedback retained. Thus a favorable
parent sign alone does not pay the continuation observation. A finite
allowance depending on the full datum remains open. These are analytic
actual-history statements with exact checks, not new Lean certificates.

The [centrifugal parent-return law](labs/README.md#centrifugal-amplification-of-a-self-generated-parent)
constructs smooth unforced periodic data with no initial meridional
parent whose first complete nonlinear return amplifies the generated
parent's energy relative to its original caloric forecast. The sign is
the classical Rayleigh angular-momentum discriminant. Reflection parity
retains the complete viscous evolution in the short-time comparison,
and an explicit compact pressure reconstructs the actual initial parent.
This rules out universal first-return depletion for organized pure swirl
in the periodic setting. It leaves the previous radial whole-space
depletion theorem, a finite full-datum allowance, and the arbitrary-history
question intact. The derivation is analytic with exact algebraic checks;
it is not a new Lean certificate or a singularity construction.

The [local reserve classification](labs/README.md#classifying-local-convex-reserves-that-cancel-the-parent-reaction)
determines every smooth, convex, degree-one strain/swirl reserve that
exactly cancels the coupled reaction with the existing evolving density.
On the entire ratio line it recovers only the original joint perspective,
up to scale. Bounded ratio ranges permit concave reweightings and favorable
additional diffusion, but every member retains the same-sign pressure work.
An actual smooth datum defeats pointwise absorption of that work by the
chain-rule dissipation throughout this class. For any fixed reweighting,
the earlier integrated growth example also persists for sufficiently
large original density normalization. This leaves a datum-dependent
choice and a finite history allowance open. The classification and PDE
consequences are analytic with exact symbolic checks, not new Lean
certificates; a full-datum integrated pressure allowance remains open.

The [whole-space winding test](labs/README.md#whole-space-winding-retains-a-cost-beyond-affine-covariance)
identifies a limit of the affine curl bound: a nonlinear twist produces
arbitrarily large output from one fixed Schwartz input even with two
fixed positive heat windows. A corrected estimate retains the winding
angle together with the original circulation gradient. The same actual
NS datum generates meridional motion: its first winding correction
depletes the heat forecast at the equator and amplifies it at an explicit
off-axis label. Suppressing that parent requires a nonzero force even
when its direct kinetic work is zero. The map obstruction and actual
local calibration have distinct scopes. These are analytic results with exact checks, not a new Lean
certificate or an arbitrary-history bound.

The [affine curl-history bound](labs/README.md#diffusion-at-both-ends-controls-affine-curl-histories)
uses the joint Gaussian covariance to control arbitrary volume-preserving
linear deformation between two viscous windows on R3. It supplies a finite
history allowance for a prescribed affine response. The exact bridge to
NS retains a nonlinear spatial residual whose payment remains open.
An actual periodic shear also shows why shared parents matter: two
transported initial vorticity pieces each acquire positive stretching
work, while their cross terms cancel it completely in the physical total.
The operator bound is analytic with exact algebraic checks, not a new
Lean certificate or an arbitrary-flow continuation estimate.

The [sharp separation exponent](labs/README.md#the-sharp-separation-exponent-for-energy-only-viscous-absorption)
locates the limit of the existing energy-only absorption rule. Complete
triads with smallest frequency at most a small multiple of the middle
frequency to the power 4/5 are paid by viscosity. Any larger exponent
fails uniformly for unit-energy smooth data on R3 and the fixed T3:
concentration lets a parent strain stretch finer packets faster than that
credit pays. An exact calibration tracks equal and opposite energy
transfer from parent to receiver.
The construction and actual short-time consequence are analytic with
exact algebraic checks. They do not refute a full-datum history allowance
or establish a singularity, and they are not new Lean certificates.

The [phase-dependent second return](labs/README.md#a-phase-dependent-second-return-in-ordinary-stretching)
follows the generated waves into their complete next feedback. Two periodic
families have identical initial modal energies and identical first stretching
forecasts, but a shared phase determines whether the actual correction
depletes or amplifies stretching. The newer higher-derivative observer can
increase even in the depleting case. An amplifying member also exceeds
the full viscous credit over a controlled short interval. These analytic
results and exact polynomial checks preserve the open full-history target;
they are not new Lean certificates or a singularity construction.

The [balanced-shell return law](labs/README.md#balanced-shells-generate-positive-stretching-through-internal-transfer)
computes the complete first nonlinear feedback for an unbounded family
of periodic initial data. Initial stretching vanishes, but newly generated
shorter waves can make both stretching and the joint strain work positive.
Their energy comes from the original waves. An explicit genuinely 3D
example defeats zero-allowance integrated budgets on actual short viscous
intervals, including the initially favorable diffusion. A finite allowance
depending on the full datum remains possible. The shell law and interval
arguments are analytic with exact Fourier checks, not new Lean proofs.

The [joint strain-source estimate](labs/README.md#a-joint-strain-source-after-paying-complete-coarse-histories)
combines directional observations into one positive quadratic stock on
both R3 and T3. The original energy pays all coarse interactions, including
the coarse fluid's own nonlinear output, through an exponential reserve.
The remaining work is one explicit strain contraction; pressure and the
antisymmetric velocity gradient cancel in that pairing. An exact triad
still has positive work above its allotted diffusion. Its signed history
bound remains open, while the conditional continuation implication is
checked against the existing Lean consumers. The estimates are analytic
with exact algebraic fixtures, not new Lean certificates.

The [transverse-parent response test](labs/README.md#transverse-parents-create-an-exponential-receiver-response)
shows why polynomial responses for separate shear families cannot simply
be combined. Two transverse parents in an exact unforced periodic flow
produce receiver gradient growth exceeding every fixed polynomial in
amplitude times horizon, on suitable finite positive-viscosity intervals.
The example is globally smooth and paid by the existing exponential
planar-parent reserve. It identifies a necessary joint response cost;
it does not refute a full-datum allowance or the one-axis bound below.
The continuum argument is analytic with exact algebraic checks.

The [finite parent-response bound](labs/README.md#finite-response-to-a-changing-parent-with-the-nonlinear-input-retained)
controls the full response to a periodic first-harmonic parent whose
amplitude and orientation may change throughout the history. Retaining
neutral modes gives a positive reserve with cubic polynomial weights
fixed by the original energy and horizon. It applies to arbitrary smooth
periodic prefixes and retains all residual self-interaction as an explicit
signed input. A bound on that input would give order-one continuation;
its arbitrary-data payment remains open. Exact fixtures include parent
feedback, generated higher means and positive internal input. This is an
analytic result with rational checks, not a new Lean certificate or a
whole-space extension.

The [complete quotient-return test](labs/README.md#a-balanced-fluid-generates-positive-optimized-work-through-its-changing-dual)
retains the evolving optimizer when differentiating the cubic work. An
exact elliptic residual bounds its full response. A balanced periodic 3D
datum has zero initial work and zero viscous contribution to its first
work derivative, yet actual unforced evolution generates positive work
on a short interval. Freezing the optimizer predicts the wrong sign.
A first-order signed history forecast fails locally while remaining
positive. A coercive second-order completion repairs that balanced
example at every positive amplitude and viscosity, but a different
phase regenerates the completion itself and defeats its payment at
large amplitude. This concerns the chosen cubic observation, not a
blowup or a failure of every full-datum allowance. The results are
analytic with exact rational checks, not new Lean certificates.

The [quotient heat payment](labs/README.md#heat-dissipation-of-the-optimal-quotient-without-a-nondegenerate-gauge)
removes the smooth, nonvanishing optimizer assumption from the cubic
continuation observation on R3 and T3. A heat-semigroup comparison controls
its weighted spatial derivatives even at zeros. Every interaction with a
fixed-scale smoothed velocity factor is bounded by diffusion and linear
stock growth, with a coefficient fixed by the original energy. One signed
fine-history estimate remains.
Exact three-dimensional fixtures show that the remaining work can have
either sign, and its sign can change with the chosen smoothing scale.
The arbitrary-history allowance remains open. These are analytic results
with exact algebraic checks, not new Lean certificates.

The [optimal cubic gradient test](labs/README.md#optimal-gradient-removal-leaves-signed-physical-renewal)
removes the preceding covector overcharge by minimizing over every gradient
representative of the physical velocity. This correction succeeds on the
exact shear, but its minimum can increase on an actual smooth unforced 3D
history. Two explicit periodic families have the same optimized stock and
diffusion cost and opposite nonlinear feedback. A complete analytic
remainder bound fixes the initial parameters before the evolution. This
rules out automatic decrease under instantaneous gauge optimization;
finite full-datum history payment remains open. The new argument is
analytic with exact checks, not Lean-certified.

The [rotation-preserving covector calculation](labs/README.md#rotation-preserving-covector-histories-and-the-cost-of-a-gradient)
reuses the existing physical covector reconstruction and separates rotation
from strain without discarding either history. A scalar reserve pays the
coarse strain couplings in a continuation norm; the joint fine history
remains open. An exact identity shows that accumulated quadratic covector
strain input is gradient storage plus its diffusion. Even a pressure-free
decaying shear has positive such work, with an explicit finite allowance.
Thus auxiliary covector growth cannot be identified with dangerous fluid
stretching. The new estimates and actual-flow examples are analytic with
exact checks, not new Lean certificates.

The [pressure-deformation source payment](labs/README.md#pressure-deformation-has-a-finite-source-payment-but-a-critical-concentration-gap)
constructs a nonnegative original-energy reserve for the full space-time
L1 magnitude of the actual pressure-deformation source. It retains its
complete evolution, including the mixed diffusion term. That reserve also
pays every source coupling with at least one fixed-scale smoothed gradient
in the critical continuation norm, leaving an exact joint fine-gradient
interaction. A localized unforced swirl and exact NS scaling show why
that payment alone cannot
control the critical history observation, even at a fixed pressure cutoff.
The initially pressure-free cyclic datum generates a solenoidal pressure
return at third order. A stronger, precisely stated source norm would
suffice for continuation; its arbitrary-data payment remains open.
These are analytic results with exact checks, not new Lean certificates.

The [recent-pressure reconstruction](labs/README.md#recent-pressure-deformation-histories-reconstruct-the-actual-fluid)
bounds the transported incoming fluid and coarse-pressure history over a
fixed time window using original resources. The remaining divergence-free
pressure impulse is exactly an evolving pressure-deformation interaction,
with all propagators belonging to the same actual flow. A bound on its
accumulated L9 norm would give the existing continuation criterion.
Complete short-time jets exhibit a nonzero such return in unforced 3D
data: a transported pressure gradient need not stay a gradient. The
arbitrary-history allowance remains open; these analytic results and
exact checks are not new Lean certificates.

The [aged joint-memory estimate](labs/README.md#aged-stress-memory-is-absorbed-up-to-linear-joint-stock-growth)
controls old memory's fine pressure work and complete transport commutator,
plus coarse canonical-pressure generation, by one quarter of the joint
diffusion and a linear function of the joint stock. Its coefficients are
fixed by original resources and a prescribed positive memory age. A fixed
integrating factor leaves an explicit recent-memory/fine-pressure history
estimate sufficient for continuation. That estimate remains open: older
parents still influence the current velocity and generate new stress.
The argument is analytic with exact algebra and full Fourier jet checks;
it is not a new Lean certificate or an unconditional stock bound.

The [first nonlinear memory-pressure return](labs/README.md#the-first-nonlinear-memory-pressure-return-has-both-signs)
has opposite signs on two thin-parent families at the same fixed cutoff.
Both enlarged observations initially decrease, but one family subsequently
generates positive fine memory work. Exact limiting coefficients identify
the competing receiver and parent contributions. This refutes automatic
nonpositivity of that work, not a finite full-datum history allowance or
regularity. The actual-interval argument is analytic with exact Fourier
checks; no new Lean theorem is claimed.

The [stress-memory pressure payment](labs/README.md#stress-memory-pressure-has-an-age-dependent-original-energy-payment)
retains the actual positive tensor generated by viscous parent gradients.
Drift-independent smoothing bounds its pressure primitive over every
available unforced history from the original energy, on R3 and T3.
A nonnegative reserve retains the ages of past contributions across
segments. It pays the enlarged observation's complete coarse-pressure
work and repairs the initial growth in the unequal-decay test below.
Fine memory-pressure work and the nonlinear source history remain open.
The estimates and short-time repair are analytic with exact checks,
not new Lean certificates or an arbitrary-data regularity theorem.

The [unequal-decay pressure test](labs/README.md#unequal-parent-decay-can-overwhelm-joint-pressure-diffusion)
shows that the retained viscous pressure source cannot be absorbed by any
universal multiple of the joint diffusion. An explicit periodic datum
has source greater than three times that diffusion while kinetic energy
decreases. Opposing parent pressures lose their cancellation as their
viscous decay rates differ. The strict gap persists on an actual short
unforced NS interval; the full-datum history allowance remains open.
The proof is analytic with exact Fourier and rational checks, not Lean-certified.

The [convex joint pressure observation](labs/README.md#a-convex-pressure-observation-pays-diffusion-transfer-and-coarse-histories)
controls the explicit velocity/pressure diffusion transfer and pays all
coarse-pressure work from one original-energy reserve on R3 and the
zero-mean periodic domain. Its complete generated source still contains
pressure, transport and viscous stress production. A stated bound on that
signed history would give a general three-dimensional continuation
criterion. The bound remains open; the derivation is analytic with exact
symbolic checks, not a new Lean theorem.

The [validated pressure-regeneration sign](labs/README.md#a-validated-whole-space-sign-rejects-instantaneous-pressure-stock-monotonicity)
now encloses the whole-space initial coefficient between 0.0000213 and
0.0000404 for the fixed Gaussian observation. Every mixture, spatial,
density and rounding error is included, with an analytic bound at infinity.
Combined with exact amplitude homogeneity, this rejects universal
instantaneous monotonicity of the completed pressure/receiver stock on
unforced data. The finite full-datum history allowance remains open.
The result uses validated ball arithmetic and analytic arguments; it is
not a new Lean theorem.

The [whole-space regeneration calculation](labs/README.md#whole-space-pressure-regeneration-has-a-controlled-spatial-tail)
provides the exact Gaussian-mixture representation of pressure and its
complete nonlinear variation, together with the analytic tail estimate
used by that certificate.

The [full-tangent diagnostic](labs/README.md#full-initial-tangents-test-pressure-stock-regeneration)
tests the completed pressure/receiver stock using pressure variation from
the full NS velocity tangent. In two Gaussian families, diffusion reduces
the computed stock while nonlinear pressure production has opposite signs.
A large-amplitude case shows growth despite positive viscosity. Grid and
box refinements preserve the signs. The b^2=8 nonlinear coefficient now
has the separate whole-space certificate above; the other reported
coefficients and fixed-amplitude derivative remain numerical. These
results concern differential payment; the full-datum history allowance
remains open.

The [joint pressure/receiver correction](labs/README.md#a-joint-pressure-correction-needs-a-positive-completion)
identifies a pressure cancellation from diffusion of both interacting
factors. The signed correction alone can overwhelm the stock on actual
unforced Gaussian data. A positive cubic completion restores control of
the stock. Its added pressure component has nonnegative weighted diffusion;
the mixed viscous terms remain in the coupled source with pressure,
transport and receiver deformation. Its history payment is open. Exact
symbolic checks support the analytic argument; no new Lean certificate is claimed.

The [pressure-turnover test](labs/README.md#isotropic-energy-does-not-prevent-rapid-pressure-turnover)
constructs actual unforced data with the same initial pressure and isotropic
energy tensor but opposite directional pressure-transfer rates. At fixed
energy, concentration makes even a fixed-scale smoothed pressure change
arbitrarily fast compared with kinetic dissipation. The leading distant
parent is generated at second order in time. Its existing signed memory
allowance still pays it; a bound on instantaneous turnover does not follow.
The joint short-scale history remains open. These are analytic actual-flow
arguments with exact symbolic checks, not new Lean certificates.

The [pressure-channel payment](labs/README.md#coarse-pressure-is-paid-while-both-source-channels-can-increase-the-stock)
bounds the complete pressure smoothed at any fixed spatial scale from the
original kinetic energy. One remaining allowance pays both coarse source
contributions and the known smooth subtraction throughout the domain and
every available prefix. Exact spatial integrals show that swirl-generated and meridional
pressure have opposite signs on a coupled datum; either can increase the
regular stock. The short-scale remainder can exceed all diffusion while
kinetic energy decreases. Its full-datum history payment remains open.
These are analytic results with exact symbolic checks, not new Lean proofs.

The [paid smooth parent subtraction](labs/README.md#a-positive-circulation-weight-pays-the-complete-parent-subtraction)
adds a fixed positive floor to the observer's circulation weight while
retaining the original stochastic density. The resulting physical stock
is regular at the axis and at infinity. Every transport, viscous and
reaction term introduced by subtracting the known generated parent has
an explicit original-energy payment, without a smallness assumption.
The residual pressure has a finite, exact signed pairing and remains the
open history estimate. An isotropic initial energy tensor can conceal
positive local residual pressure work. The bounds and actual-flow tests
are analytic with exact symbolic checks, not new Lean certificates.

The [pressure-tail history](labs/README.md#the-generated-pressure-tail-has-a-finite-history-payment)
uses the established whole-space asymptotic profile to identify a generated
pressure component from the actual energy tensor. An explicit nonnegative
Bellman correction pays its complete signed history from the original
energy, retaining the accumulated tensor across every segment. The full
pressure remainder is still unpaid. The same analysis shows that the
squared pressure diagnostic can become infinite on a smooth unforced flow
while its original signed work stays finite. This failure concerns the
exponent-10/3 density; the original exponent-three choice avoids it.
The PDE arguments are analytic with exact algebraic checks, not new Lean
certificates or an arbitrary-data regularity theorem.

The [integrated pressure test](labs/README.md#whole-space-pressure-can-increase-the-joint-stock)
shows that the joint strain/swirl stock can increase on an actual unforced
history even after all viscous and axis losses, while kinetic energy falls.
The full canonical pressure integral is checked exactly. A complementary
estimate absorbs the derivatives of its observer into diffusion, retaining
a localized pressure-increment cost and the signed cost of the axis
subtraction. Paying that history from the original datum remains open.
The local PDE and limiting arguments are analytic, with exact symbolic
checks and no new Lean declarations.

The [joint strain/swirl perspective](labs/README.md#a-joint-strain-and-swirl-perspective-cancels-direct-amplification)
cancels direct quadratic amplification using a positive density transported
by the same actual axisymmetric fluid. Its physical-volume diffusion is
nonnegative, including an axis loss. Paying the remaining signed pressure
work would give an angular-velocity Serrin continuation bound. An exact
Gaussian test shows why the pressure needs retained orientation and hidden
parents: identical scalar measurements and energy can give opposite local
rates. The pressure-history payment remains open. These equations, tests
and conditional continuation arguments are analytic with exact checks,
not new Lean certificates or a general three-dimensional regularity proof.

The [generated core-inflow test](labs/README.md#generated-core-inflow-can-be-strong-while-its-signed-history-is-paid)
separates the pointwise inflow cap from the signed core cost it was meant
to control. An actual pure-swirl flow can generate arbitrarily strong
inward motion inside every radius permitted by the prescribed energy rule,
while its swirl-weighted core compression remains favorable. A uniform
local argument retains this favorable sign simultaneously for all radial
cutoffs. It extends the first-return sign for radially decreasing swirl
profiles to the actual joint-stock consumer. The interval is local in
rescaled time; later renewal and arbitrary-data continuation remain open.
The calculation and interval proof are analytic with exact checks.

The [critical circulation/swirl test](labs/README.md#coupled-circulation-and-swirl-stocks-can-grow-while-energy-falls)
shows both scale-invariant stocks increasing together on an actual unforced
axisymmetric history. No nonnegative constant weighting makes their sum
monotone on all such flows. A complementary estimate pays all meridional
compression outside a cylinder from the original circulation maximum and
kinetic energy. The cylinder may shrink with energy under an explicit rule;
one nonnegative reserve pays the complete exterior history. Compression
inside the core remains as a signed defect. These analytic results retain
the full coupled equations and have exact checks; neither propagation of
the core condition nor arbitrary-data continuation is established.

The [multiscale renewal test](labs/README.md#actual-multiscale-bursts-have-a-geometric-charge-that-energy-misses)
constructs any prescribed finite number of stretching episodes in one
globally regular unforced whole-space flow, with uniformly bounded initial
kinetic energy, which can be normalized to exactly one. The packets are
prepared in the initial datum, and finer packets act earlier; this is not
a dynamically generated infinite cascade.
An existing critical no-swirl circulation norm records their total initial
resource. Viscous loss across retained vorticity nodes charges every episode
by an amount independent of scale. This supplies an actual geometric
payment in that class and tests the weaker kinetic-energy toll. The argument
uses established no-swirl theory and finite-profile stability; its PDE
steps remain analytic, supported by exact Gaussian and scaling checks.

The [band-enclosure escape test](labs/README.md#a-paid-band-can-lose-its-geometric-enclosure-while-the-reserve-still-pays)
refutes automatic propagation from initial confinement under the specified
energy-priced widening rule. An actual smooth unforced history generates
two daughter directions which no affordable coordinate band and prescribed
single-axis core can jointly enclose. The daughters' first self-stretching
coefficient is positive; most comes from the pre-existing parents. Their
integrated work can exceed the full viscous cost, while the datum-dependent
linear allowance still pays it. The next target is the signed residual
(BE9)--(BE11), which allows temporary geometric failures. The interval
arguments are analytic with exact source checks, not new Lean certificates.

The [spectral-band geometric payment](labs/README.md#spectral-bands-pay-non-mean-daughters-before-the-geometric-remainder)
allows the entire low-vertical-frequency band, or the union of three coordinate
bands, to exchange energy at arbitrary amplitude. A cubic comparison pays
its contribution from full kinetic dissipation on both R3 and T3. The spectral
geometry condition is imposed only on the remaining field. An actual local
history produces a large non-mean daughter while this new remainder stays
controlled. Band width may also grow under an explicit energy-dependent
ceiling whose cost has a finite original-data payment. Proving the remaining
geometry under this paid rule remains open. These are analytic arguments
with exact source checks, not new Lean certificates.

The [pancake estimate with an evolving mean](labs/README.md#large-generated-means-fit-a-geometric-history-payment)
removes the small-exterior requirement from the actual vertical average of
a periodic flow. Its complete internal forcing and reciprocal interactions
have an original-energy payment already established in the library. Applying
the spectral condition only to the oscillatory remainder gives an explicit
nonnegative reserve for signed stretching and a Bellman supersolution.
A genuinely three-dimensional local history generates a large mean while
its oscillatory exterior remains small. Propagating the latter condition
through arbitrary histories remains open. These results are analytic with
exact source checks; the periodic average is not transferred to whole space.

The [quantitative pancake estimate](labs/README.md#spectral-pancake-width-and-a-critical-leakage-payment)
pays stretching on every smooth unforced prefix if the transverse spectral
width grows slower than the three-quarter power of frequency and the complete
exterior stays small in L3. The common spectral axis may change with time.
The bound retains all mixed interactions and gives an explicit gradient-energy
continuation bound. Increasingly thin, energy-normalized whole-space data
show why unrestricted sideways concentration defeats the corresponding
pointwise absorption estimate. Another exact source immediately creates
motion outside its initial spectral region. Propagating the width and leakage
conditions from arbitrary data remains open. The physical estimates and
localization are analytic with exact Fourier checks, not new Lean certificates.

The [actual-return energy test](labs/README.md#actual-pattern-returns-have-no-uniform-fractional-energy-toll)
shows that genuine three-dimensional unforced pattern cycles can lose an
arbitrarily small fraction of their initial kinetic energy while accumulating
a fixed positive maximum-vorticity cost. The three patterns remain separated
modulo every rigid motion of the fixed torus. Initial amplitude grows across
this family; absolute energy loss need not vanish. A uniform fractional-energy
charge per return therefore fails, while the existing parent-history reserve
still pays these regular cycles. The analytic result retains the complete
nonlinear perturbation and does not refute a full-datum allowance or the
signed-renewal target.

The [moving-frame escape bound](labs/README.md#generated-motion-forces-shape-change-even-in-a-moving-rigid-frame)
extends the generated-packet test to a neighborhood of an entire translated
and rotated whole-space shape family. The frame follows the actual fluid;
all coordinate terms are retained and bounded through its matching equations.
A nonnegative local reserve pays the accumulated maximum vorticity during
each continuous visit, uniformly over physical amplitude and scale when
the normalized viscosity is at most one. Later returns can restore the
reserve and still need a payment from the original datum. The slice and
physical bound are analytic, supported by exact symmetry checks; no new
Lean certificate or arbitrary-history bound is claimed.

The [two-observer Bellman obstruction](labs/README.md#two-scalar-observations-admit-a-forced-concentration-history)
shows why matching kinetic energy, the velocity fourth moment and their
genuine instantaneous unforced rates is insufficient for composing fluid
histories. This relaxation admits finite-time concentration and has no
smooth coercive reserve satisfying the stated all-state inequality.
The full velocity lift requires a nonzero force which cancels generated
modes while doing zero net work in both observed budgets. Its integrated
L2 force norm diverges. Retaining a generated packet also bounds how long
an actual unforced history can remain near that normalized shape, in
nonlinear turnover time. Later returns remain open. These whole-space
arguments are analytic with exact Fourier and scaling checks; they are
not an unforced singularity and do not exclude full-state or
compatible-history reserves.

The [adaptive heat-reserve obstruction](labs/README.md#a-later-return-defeats-both-heat-window-and-weight-controls)
allows the initial window to be selected from the complete datum and both
window and weight to change throughout the history. One smooth periodic
datum has zero initial heat-work and intrinsic capacities at every heat
age. Its fourth moment nevertheless exceeds its initial value along an
actual unforced viscous solution. Every nonnegative correction in the tested
family therefore fails to make the reserve nonincreasing. The complete
later return and viscous loss are retained. This is an analytic local
result with exact Fourier checks; an independent initial-data allowance
and arbitrary-history regularity remain open.

The [zero intrinsic-capacity test](labs/README.md#a-zero-intrinsic-capacity-cannot-be-repaired-by-changing-its-weight)
rules out adaptive scalar weights for the latest correction on a prescribed
heat window. Three equal-wavelength input waves have negative intrinsic
work at every heat age, yet their complete generated source renews the
pressure-work reserve. An actual positive-viscosity solution keeps the
added capacity zero while the original reserve increases. No finite scalar
weight can change this. The source's competing decay rates must be retained;
other reserves, datum-selected windows and integrated allowances remain open.
The local PDE argument is analytic with exact Fourier checks, not a new
Lean certificate.

The [intrinsic pressure-work capacity](labs/README.md#a-reserve-for-the-next-pressure-interaction-repairs-the-first-return-but-rebounds)
stores the next nonlinear interaction and repairs the entire oblique
family's initial reserve growth, at arbitrary amplitude. The complete
next return nevertheless makes this corrected reserve rebound along the
same unforced viscous history. The moving heat window and the initial
viscous loss are retained. One explicit state rules out every constant
nonnegative weight, including a datum-selected weight; a full-datum integrated
allowance remains open. Exact arithmetic supports the local analytic
argument; no new Lean certificate is claimed.

The [oblique cyclic renewal law](labs/README.md#oblique-cyclic-geometry-renews-both-intrinsic-and-covariance-work)
separates two parts of the remaining short-age problem. An unbounded
family starts with zero pressure at every heat age, but its complete
three-parent cycle immediately creates pressure. Both intrinsic and
covariance contributions renew the heat-work reserve; the intrinsic
term has the leading short-age order. Thus a bounded covariance-only
payment misses that term. Exact family formulas retain the physical
metric, all generated modes and positive viscosity. The actual local
interval argument remains analytic; no arbitrary-history bound follows.

The [finite heat-window renewal payment](labs/README.md#resolved-nonlinear-renewal-has-an-original-energy-payment)
pays the absolute self-renewal at all auxiliary diffusion ages beyond any
fixed positive cutoff, on every available unforced history. It also pays
the pressure work entering a truncated reserve through that cutoff.
A backward-moving heat window cancels the crossing term exactly. The
remaining short-age nonlinear budget has a continuation consumer and is
still open; shortening the window alone does not prove its payment.
The physical estimates are analytic with exact Fourier and clock checks.

The [evolving filtered-parent payment](labs/README.md#evolving-filtered-parents-have-one-full-energy-payment)
extracts the current coarse parent from the actual full fluid. At any
fixed positive scale, its complete source and mixed interactions have a
payment from one decreasing full-energy reserve and a datum-controlled
Gronwall factor, without smallness or a favorable transfer sign. The
nonorthogonal cross energy and covariance feedback are retained. The
remaining self-renewal of the unresolved fluid has an explicit
continuation consumer, but its all-prefix bound is open. Refining the
scale has an additional cost. The physical estimates are analytic with
exact Fourier checks, not new Lean certificates.

The [Gaussian covariance renewal test](labs/README.md#gaussian-covariance-can-add-to-nonlinear-heat-history-renewal)
retains the exact difference between heating a nonlinear source and
interacting heated fields. On a complete shape interval, this covariance
adds a strictly positive amount to the reserve's renewal; an analytic
transfer realizes it in actual generated unforced motion. A cyclic family
instead loses exactly one seventh of its positive intrinsic comparison.
The work depends on the alignment of anisotropic covariance with the full
pressure response. Its physical evolution retains diffusion and nonlinear
regeneration; arbitrary-history payment remains open. These are analytic
results with exact Fourier checks, not new Lean certificates.

The [heat-work parent payment](labs/README.md#original-heat-parents-have-a-payment-in-the-heat-work-reserve)
controls the original source and every mixed parent contribution to the
new reserve, on both whole space and the mean-zero torus. It retains the
transport-pressure and heat commutators. Heat smoothing, the original
kinetic-energy bound and a fraction of quartic diffusion pay these terms
on every available prefix, without smallness. A finite-horizon allowance
for nonlinear renewal by the generated motion remains open. The general
estimates are analytic, supported by exact identities, not new Lean
certificates.

The [joint cyclic cancellation](labs/README.md#complete-cyclic-parents-deplete-the-first-generated-heat-work)
retains the full evolving parents in an arbitrary-strength three-shear
family. Their complete first pressure-work response is strictly depleting,
even where the isolated generated motion has positive self-renewal.
A datum-controlled local remainder covers every auxiliary heat age and
bounds the generated heat-work capacity by a constant times t^(29/3).
This is an analytic local result with exact polynomial certificates;
later renewal and arbitrary-horizon payment remain open. No new Lean
certificate or amplitude-smallness assumption is used.

The [heat-work reserve](labs/README.md#a-heat-work-reserve-can-be-rebuilt-by-unforced-motion)
stores all positive fourth-moment pressure work along a field's complete
free-diffusion history. Diffusion spends it exactly, but unforced motion
can rebuild it while losing kinetic energy. An exact family and an analytic
transfer to actually generated motion refute automatic viscous payment of
that replenishment. Joint parent contributions remain essential. These
are analytic results with exact Fourier checks, not new Lean certificates.

The [signed generated-velocity fourth moment](labs/README.md#signed-fourth-moment-work-retains-a-weaker-physical-payment-target)
pays all original heat couplings at arbitrary amplitude and leaves a
signed self-pressure budget with a direct continuation consumer. Earlier
pressure-gradient examples initially deplete this signed work. A separate
mean-zero shear and fast receiver generate the opposite sign; a viscous
interval argument refutes zero payment for the specified weight. The
full-datum allowance remains open. These are analytic results supported
by exact complete Fourier calculations, not new Lean certificates.

The [complete scalar-control envelope](labs/README.md#an-exact-control-envelope-rules-out-every-scalar-schedule-in-the-unit-interval)
rules out the tested leading pressure allowance for every measurable
weight in[0,1], including feedback with access to the future. Exact
positive convolution kernels bound all possible benefit from early
negative work. A uniform analytic remainder gives one finite violating
time for all those choices on an actual regular flow. This closes a
control loophole in that allowance; the nonlinear source-work payment
for a larger reserve remains open. No new Lean certificate is claimed.

The [joint generated-pressure test](labs/README.md#retaining-mixed-pressure-does-not-universally-repair-the-original-stock)
retains a controllable fraction of the mixed pressure in the generated
pressure observation. It repairs one shape's leading allowance on a whole
interval of weights, while two other actual regular-flow families defeat
every constant real weight, including a weight chosen from the datum.
Sixteen prescribed time schedules also fail their respective leading
allowances. The complete pressure evolution identifies the observer-change
cost and gives it a separate original-data payment; the nonlinear source
work remains open. These are analytic results with exact checks, not new
Lean certificates or singularity constructions.

The [original-heat pressure separation](labs/README.md#original-heat-interactions-have-an-arbitrary-data-payment)
pays the heat pressure and every mixed pressure interaction with the generated
motion from the full initial datum, on each prescribed horizon and without
smallness. The solenoidal Lie-bracket identity already present in the Lean
library removes a derivative from the mixed term. Pressure produced by the
generated motion itself remains unpaid. Its first complete feedback exceeds
the allowance predicted from the first generated parents, even though their
return is depleting. A uniform small-data remainder turns this into failure
of that particular stock on actual regular flows. The general payment,
stock failure and continuation connection are analytic, not new Lean certificates.
A [short pressure-cost enclosure](labs/README.md#enclosing-a-finite-amplitude-pressure-prefix)
uses the same cancellation and retains the complete nonlinear residual.

The [finite-amplitude pressure-gradient test](labs/README.md#finite-amplitude-histories-of-the-joint-pressure-gradient-stock)
retains the same original allowance while increasing the strength of the
three interacting parents. A bounded numerical sweep preserves the observed
saving through a computed tail-entry point, with separate grid/time checks
of the early pressure-producing interval.
An analytic comparison connects the pressure-cost error to the existing
velocity-error and viscous-dissipation controls. The numerical prefixes are
not yet continuum enclosures; arbitrary-data payment remains open.

The [joint pressure-gradient stock](labs/README.md#whole-history-pressure-payment-depends-on-the-joint-parent-strengths)
integrates through the entire viscous decay, including source creation and
the return into the original parents. An initially favorable example later
exceeds its cubic forecast's total allowance. A different joint balance of
the same three parents gives an all-time original-stock payment, with a
uniform analytic remainder in a small-data neighborhood. This pressure clock
feeds the existing stochastic continuation consumer. The result tests actual
complete histories, but does not leave the small-data regime or provide a
new Lean certificate.

The [pressure-source return test](labs/README.md#pressure-producing-capacity-can-renew-before-its-original-modes-recover)
follows the resource suggested by the preceding pressure-storage obstruction.
Generated source modes can outweigh a depleting return into the original
source. Including material transport reverses some comparisons, but an
explicit oblique example remains adverse at every positive viscosity.
A separate analytic estimate connects an accumulated source bound to the
existing pressure-clock continuation criterion. That original-data payment
remains open. Exact NS coefficients support the short physical comparisons;
these are not new Lean certificates or singularity constructions.

The [adaptive pressure-subtraction test](labs/README.md#bounded-adaptive-pressure-subtraction-cannot-pay-the-oblique-return)
tests an evolving signed correction whose spatial integral remains
coercive. Actual unforced flows starting with zero pressure defeat every
weight in the proposed range on a positive-viscosity interval, even if
the weight has access to the future. Exact generated-pressure coefficients
and a uniform local Taylor argument retain the initial viscous loss.
The failure concerns this bounded correction and its original allowance;
a larger full-datum reserve remains open. The physical interval argument
is analytic, not a new Lean certificate or a numerical PDE enclosure.

The [quadratic pressure-storage test](labs/README.md#pressure-and-speed-grow-in-every-positive-quadratic-observation)
gives an explicit family of actual unforced NS initial states for which
every fixed positive quadratic form in squared speed and canonical
pressure increases, including coefficients selected from that datum.
The complete derivative retains viscosity and all generated pressure.
Opposite velocities have the same initial pressure and speed but reverse
the nonlinear feedback. The planar member has an independent all-time
vorticity reserve for the pressure-amplitude clock; the corresponding
arbitrary 3D payment remains open. These are analytic conclusions with
exact polynomial checks, not new Lean certificates.

The [time-reversal pressure estimate](labs/README.md#time-reversal-removes-a-derivative-from-the-pressure-history-bill)
reuses the classical forward/backward martingale argument on the same
incompressible stochastic history. It replaces a pressure-gradient cost
by a pressure-amplitude clock, retaining the correlation of the two
martingales and the full evolving source. Its full 3D comparison consumer
needs fewer spatial derivatives of the velocity error. The clock's
original-data payment remains open; the stochastic theorem and consumer
are analytic, with exact algebraic checks, not new Lean certificates.

The [interacting planar pressure reserve](labs/README.md#an-interacting-planar-reserve-pays-adverse-pressure-sampling)
pays the entire stochastic pressure history of arbitrary smooth planar
parents and passive vertical receivers, with no smallness assumption.
Its original allowance is a fixed torus constant times the initial
vorticity L-infinity norm times its L2 norm, divided by viscosity.
An exact example has adverse fluid-versus-Brownian sampling while still
satisfying that all-time payment. The full 3D extension retains three
unpaid contributions: parent replenishment, Reynolds pressure and
fluctuating pressure. This is an analytic consumer of classical planar
estimates with exact algebraic checks, not a new Lean regularity theorem.

The [same-pressure sampling comparison](labs/README.md#pressure-production-and-stochastic-sampling-have-distinct-signs)
separates evolving pressure production from the paths that sample it.
On actual smooth, zero-mean unforced flows, fluid drift can either increase
or decrease the fourth pressure-impulse moment relative to drift-free
Brownian sampling of that identical pressure. Exact viscosity-polynomial
jets identify the competing terms: a positive mixing form and a signed
correlation with the changing pressure source. Thus Brownian-only
domination cannot replace the actual history target. The local physical
comparison is analytic, supported by exact checks, not Lean-certified.

The [finite-amplitude pressure test](labs/README.md#finite-amplitude-tests-of-the-original-oblique-pressure-stock)
keeps one original parent geometry and increases its strength. Numerical
histories through time one half remain below the original leading stock;
the strongest tested amplitude has a substantially larger relative saving.
Grid refinement supports this observation but does not give a continuum
enclosure. The existing analytic pressure-impulse criterion makes this a
direct continuation target: an original-data fourth-moment bound uniform
over all available prefixes would control velocity in L4 and hence
enstrophy. Arbitrary-data payment and formalization of that stochastic
bridge remain open.

The [complete cancellation boundary](labs/README.md#the-complete-cancellation-boundary-retains-the-original-payment)
now has a strictly negative next pressure correction for every ratio of
the remaining two parents. The preceding correction also has a negative
late tail throughout that boundary. A uniform analytic remainder then
pays the original cubic-pressure stock for every time, for each fixed
shape at sufficiently small amplitude. Together with the strict-sign
cases, this classifies the leading stock throughout the three-parent
family in the small-amplitude regime. Exact full-history coefficients
support the analytic result; it is not a new Lean theorem or an
arbitrary-data continuation bound.

The [stronger oblique prefix](labs/README.md#arithmetic-enclosure-of-the-stronger-oblique-prefix)
now has a positive generated velocity receiver and paid pressure history
through time 1/64 at amplitude eight and viscosity one. Two consecutive
intervals retain all sixteen fields, exact shared endpoints and accumulated
errors. This is an analytic/computational enclosure under the stated
arithmetic model, not a Lean certificate. Later returns, the global tail
and arbitrary-data payment remain open.

The [relative-vorticity comparison](labs/README.md#relative-vorticity-controls-a-retained-pressure-history)
retains an exact curl/transport cancellation and lowers the growth loss
available to the existing physical error bound. Its full curvature work
and dissipation feed the same inherited pressure history. Exact algebra
and outward scalar checks support the analytic estimate. Replaying the
stronger oblique history improves the comparison substantially. The earlier
coarse spatial residual obstruction led to the refined finite prefix above;
the later sign-return history remains unenclosed. This is not a fluid
counterexample or an arbitrary-data reserve.

The [slow-parent calculation](labs/README.md#a-fast-receiver-leaves-a-slower-pressure-parent)
identifies a four-step transfer from an oblique receiver into a slowly
decaying mode. On actual sufficiently small unforced flows, its new
pressure tail eventually exceeds every fixed multiple of the original
cubic pressure forecast. The integrated corrected stock above that
forecast still pays these small flows. This separates failure of a decay
profile from failure of an accumulated allowance. Stronger-amplitude
numerical histories test the latter without resetting their moments;
they remain unenclosed. The arbitrary-data payment is open.

The [complete oblique stock calculation](labs/README.md#an-adverse-return-consumes-additional-original-pressure-stock)
shows that the adverse correction persists over the whole viscous clock.
For actual sufficiently small flows, the exact cubic forecast's total
stock is eventually exceeded. A larger stock, containing the full first
nonlinear correction and a controlled remainder margin, pays all times.
Exact differential certificates and independent Brownian integration
support the analytic result. The small-amplitude restriction remains;
the coarser Wiener allowance and arbitrary-data payment are not refuted.

The [oblique-parent test](labs/README.md#oblique-parents-reverse-the-pressure-history-correction)
shows where the orthogonal return law stops applying. An explicit sheared
cyclic datum has a favorable signed contribution, but its two positive
costs exceed that payment. The complete pressure history exceeds its
correctly matched cubic heat forecast on an actual initial interval at
every positive viscosity. Scaled copies satisfy an explicit global
diffusion payment, so this comparison failure also occurs in globally
regular flows. A larger full-datum allowance remains possible.

The [unequal-scale pressure return](labs/README.md#a-complete-pressure-return-depletes-across-unequal-scales)
proves a favorable initial comparison for an unbounded cyclic family,
with arbitrary independent parent strengths and positive viscosity.
The complete pressure-impulse correction has an explicit negative sign
even at the scale ratios where the earlier pressure-parent energy reserve
increases. Equal strengths admit a uniform signed margin for this return.
The actual local interval is analytic; later returns and arbitrary-horizon
payment remain open.

The [complete pressure-history comparison](labs/README.md#enclosed-pressure-controls-with-inherited-history)
now combines complete residuals, field majorants and outward scalar controls
for one shared reference. Two consecutive reciprocal-flow intervals pass
with identical shared endpoints and inherited moments and trajectory error.
This certifies a finite physical prefix under the analytic comparison and
stated arithmetic model. The full prefix through a small-gradient tail
is still under test; the arbitrary-data payment remains open.

The [complete pressure operator enclosure](labs/README.md#full-operator-balls-for-shared-pressure-histories)
retains every generated Fourier mode and encloses reconstruction, transforms,
pressure and all conditional-moment sources for the same shared reference.
Independent rational checks cover all sixteen time coefficients. On the
first grid-40 reciprocal interval, the largest relative arithmetic allowance
is 4.73 percent, in the velocity H1 residual. The complete history consumer
above adds field majorants and scalar controls to those residuals.

The [correlated residual arithmetic](labs/README.md#outward-arithmetic-for-correlated-pressure-residuals)
encloses signed inner products and complete time-polynomial norm bounds
with explicit rounding errors. Its first reciprocal-flow interval loses
less than seven parts per billion to this scalar arithmetic. A shared
Bernstein reference preserves exact interval seams and inherited moment
means. The physical operator's coefficient errors and complete pressure
controls remain separate obligations; no stronger prefix is certified.

The [complete-time residual test](labs/README.md#a-pressure-history-residual-needs-its-complete-time-polynomial)
exhibits an exact decaying NS shear whose inaccurate quintic reference
has zero residual at both endpoints and the midpoint, even with matching
endpoint equation jets. The repair retains the complete time polynomial
and its signed coefficient correlations. Four interval probes of the
reciprocal flow support the resulting bounds; full-history and arithmetic
enclosures remain separate obligations.

The [pressure-history comparison](labs/README.md#pressure-history-comparison-from-velocity-error-dissipation)
connects velocity-error dissipation to the original stochastic pressure
impulse. A coupling with shared Brownian noise accounts separately for
changed pressure and changed trajectories; the retained conditional moments
have a triangular residual estimate. The existing small-gradient tail also
pays the future pressure impulse, including its mixed costs with the past.
This is an analytic sufficient condition with exact algebraic checks.
Its stronger-amplitude numerical tests sample time residuals and do not
certify an actual prefix. The arbitrary-data payment remains open.

The [reciprocal heat-payment test](labs/README.md#whole-time-heat-payment-for-reciprocal-parents)
proves that the complete first nonlinear pressure correction stays favorable
for every time and every ratio of two interacting parents. Exact differential
cascades certify the coefficient signs. A uniform analytic remainder gives an
actual all-time comparison with the original Brownian heat forecast in a small
two-amplitude disk, with a finite stock determined by the original data.
Separating the coefficient into pressure-source and transport contributions
exhibits a positive shared cost that must remain in their joint payment.
The stronger-amplitude comparison remains open. A conditional finite-time
handoff pays its tail while retaining the accumulated impulse; numerical
prefixes do not certify that handoff. The physical identification and remainder
are analytic, not new Lean certificates.

The [joint renewal test](labs/README.md#balanced-reciprocal-parents-defeat-the-joint-rational-allowance)
finds a whole-fluid failure of the two-coefficient rational pressure allowance.
For an interval of balanced three-dimensional parent ratios, the first complete
correction is favorable but the next complete return exceeds the predicted
saving. The comparison fails on an actual short unforced interval at every
positive viscosity. Nonconstant original labels related by physical symmetry
have equal costs, so summing their allowances gives the same failure with zero
pooling loss. Exact full-output jets and a separate viscous moment recurrence
are checked; the actual interval and symmetry identification remain analytic.
This refutes the specific rational payment, not the coarser heat forecast or
the existence of a larger full-datum history bound.

The [labelled later-return test](labs/README.md#a-retained-label-can-pass-its-initial-payment-and-fail-later)
shows why retaining component labels does not finish the pressure payment.
On one actual unforced positive-viscosity history, the complete two-coefficient
component allowance is initially favorable and is later exceeded. The strict
crossing persists for genuinely three-dimensional perturbations with generated
reciprocal parents and positive initial growth of integrated vortex stretching.
The reference crossing and full NS jets have exact algebraic checks; smooth
labels, viscous persistence and the fixed-interval perturbation argument remain
analytic. This refutes the componentwise extension, not the total sum of all
component allowances or a larger full-datum reserve. The explicit planar
reference still has a finite all-time pressure allowance.

The [rotating-core pooling test](labs/README.md#a-rational-pressure-allowance-is-not-preserved-by-pooling-rotating-cores)
refutes a universal extension of the first-two-coefficient rational pressure
allowance. Each isolated smooth core passes its local comparison; combining
two cores at different rotation scales reverses it on an actual unforced
positive-viscosity interval. The first two Euler time coefficients stay fixed
while the next one grows. These planar flows have zero vortex stretching.
An exact mixture identity identifies the cost lost by pooling; labelled
moments restore a valid initial comparison on the same actual fluid history.
Their subsequent coupled payment remains open. The result is analytic with
exact algebraic checks, not a new Lean certificate or a refutation of the equal-scale cyclic
envelope or of arbitrary-data regularity.

The [complete cyclic history certificate](labs/README.md#complete-time-slabs-and-rounding-in-a-cyclic-history-certificate)
closes an all-time signed-renewal budget for the actual unforced periodic
datum `(sin y,sin z,sin x)` at viscosity 1/4. Its allowance is 132.
The same comparison accepts every smooth mean-zero solenoidal perturbation
with gradient L2 norm at most `2^(-28)`, retaining the additional original-datum
term `2H|g(u0)|`. Entire time slabs, generated modes and rounding errors
are enclosed before a small-gradient tail proves global continuation.
This is an analytic/computational certificate under an explicit IEEE
arithmetic model, not a new Lean certificate. The arbitrary-data history
bound and the sharper pressure-moment comparison remain open.

The [preceding prefix calibration](labs/README.md#prefix-validation-with-transport-cancellation)
explains the choice of control: an unsigned Fourier estimate can grow
enormously between two exact decaying unforced flows. The coupled energy
and gradient comparison retains transport cancellation, strain, Hessian
and viscous costs. Its complete-time validation is the certificate above.

The [pressure-history handoff](labs/README.md#a-finite-pressure-history-handoff-and-a-projection-blind-spot)
gives an explicit future reserve once an actual mean-zero periodic flow has
velocity Fourier norm below viscosity, in period-2pi units. It pays the full
remaining pressure impulse while preserving the original accumulated impulse
and its mixed fourth-moment costs. Entry and the preceding history still need
certified bounds. A separate exact cellular example exposes a measurement
failure: a projection can reproduce the velocity exactly while deleting its
entire pressure history. The new full spatial residual checks those hidden
channels. The physical reserve is analytic; the algebraic fixtures and
numerical discovery prefixes are not new Lean certificates.

The [pressure-parent renewal test](labs/README.md#renewal-beyond-the-first-pressure-generating-parent)
finds the limit of that extra reserve. Across an unbounded cyclic frequency
family, the first return into the original pressure-generating field is
depleting. Newly generated Fourier components nevertheless outweigh it from
frequency six onward. On one actual viscous interval both retained-energy
concentration and the full pressure-generation norm increase, defeating
every nonnegative weighting of those two norms. The old-direction return
pays only three quarters of the generated square in the high-frequency
limit. This is an analytic obstruction to the monotone reserve, with exact
symbolic checks; a larger original-data history allowance remains open.

The [joint pressure correction test](labs/README.md#joint-pressure-corrections-and-a-paid-generating-parent)
rules out every fixed positive quadratic combination of retained energy and
pressure as a universally decreasing reserve. One actual coupled flow defeats
all such weights on the same positive-viscosity interval, including weights
chosen from its original datum. Remembering the pressure-generating parent
repairs that interval: its initial squared size pays the signed concentration
work while retaining half the diffusion. The amplitude-scaled allowance is
explicit, but the conservative time window is not numerically evaluated.
Later renewal of that parent remains unpaid. These are analytic interval
results with exact full Fourier checks, not new Lean certificates or a
counterexample to global regularity.

The [retained-energy alignment test](labs/README.md#retained-energy-concentration-and-pressure-alignment)
removes part of the stochastic fourth-moment overcharge while keeping a
sufficient continuation norm. For arbitrary-amplitude ABC histories, the
retained energy follows the heat equation even when the fourth moment grows.
General single-shell Beltrami histories have an explicit all-time payment for
their alignment defect. Changing cyclic parents can nevertheless make the
weaker concentration first decrease and then exceed its initial value.
The complete pressure defect and its signed work remain the arbitrary-history
obligation. These are analytic results with exact algebraic checks, not new
Lean certificates or a proof of arbitrary-data global regularity.

The [combined pressure envelope](labs/README.md#a-combined-pressure-bound-beyond-the-first-return)
pays the favorable and adverse feedback terms together. It gives an analytic
all-time comparison at small amplitude and a uniform initial interval on the
nonlinear clock for strong amplitudes. An actual small-amplitude history
nevertheless violates instantaneous domination of its cost rate by the
envelope's rate: earlier savings must remain available to later intervals.
The full value bound at arbitrary amplitudes and horizons remains open.
Exact sign certificates and numerical discovery prefixes accompany the
analytic arguments; none is a new Lean certificate.

The [complete cyclic pressure payment](labs/README.md#whole-time-cyclic-pressure-depletion-and-a-funded-continuation)
extends the favorable local return to an all-time comparison for sufficiently
small, independently varying cyclic parent amplitudes in two frequency
patterns. Exact exponential-polynomial certificates prove the sign throughout
time; an analytic remainder estimate then controls the actual nonlinear
flows. Their pressure-impulse allowance is proportional to the fourth power
of the product of all three parent amplitudes. The signed reserve keeps the
existing moments across continuation seams. The smallness condition remains
essential to the proof, and its conservative radius is not numerically
evaluated. The next nonlinear correction is strictly positive throughout
time, so successive feedback terms do not all deplete the observation.
These are analytic physical results with exact algebraic checks,
not new Lean certificates or an arbitrary-data bound.

The [pressure-impulse return test](labs/README.md#pressure-impulse-returns-and-the-failure-of-local-funding)
retains the complete stochastic fourth moment on two cyclic flow families.
Their first correction beyond a matched generated-pressure forecast is
strictly depleting for every positive viscosity, including the mixed-scale
datum that defeated an earlier entropy sign rule. Separately, one fixed
smooth three-dimensional datum generates pressure acceleration where its
initial velocity vanishes to high order. Neither its velocity fourth moment
nor its pressure-impulse fourth moment can be bounded pointwise by any finite
multiple of the passively transported initial fourth moment. This rules
out that local funding rule; a global reserve with spatial exchange remains
possible. The actual short-time arguments are analytic with exact checks,
not a global history bound or new Lean certificates.

The [physical Bellman payment](labs/README.md#a-bellman-payment-for-complete-stochastic-pressure-histories)
bounds the full stochastic pressure history for steady Euler Laplace
eigenparents, including genuinely three-dimensional ABC flows of arbitrary
amplitude and common wave number. Its initial allowance is independent of
viscosity and that wave number. A second application allows an arbitrary
smooth passive vertical component; the stronger entropy can increase there
while its entire history remains paid. The Bellman state retains both the
accumulated martingale and its unspent variation. For arbitrary flows,
the exact remaining target is an initial-data bound on the fourth moment
of the actual pressure impulse. Energy already pays its second moment.
These stochastic and PDE results are analytic with exact checks, not new
Lean certificates or a bound for mutually regenerating parents.

The [stochastic pressure-history entropy test](labs/README.md#stochastic-pressure-histories-entropy-and-a-coercive-moment)
identifies an auxiliary velocity distribution whose mean is the actual fluid.
Gaussian relative entropy pays its full spatial Fisher dissipation from the
original kinetic energy, but cannot control concentration. Quartic Gibbs
entropy controls a sufficient continuation norm; its pressure work remains
unpaid. An actual unforced positive-viscosity history makes this stronger
entropy first decrease and then exceed its initial value. Even an exact
decaying shear generates a nonzero third central moment, ruling out an
automatic Gaussian closure. The density, entropy and interval arguments are
analytic, supported by exact moment and complete Fourier-jet checks; they
are periodic statements, not new Lean certificates or a blowup construction.

The [cyclic entropy law and its scale boundary](labs/README.md#cyclic-entropy-depletion-and-its-scale-boundary)
proves a negative first nonlinear velocity-moment return for every positive
choice of three cyclic parent amplitudes at a common spatial scale. Changing
one parent's spatial frequency from one to four reverses that sign. A uniform
local comparison gives actual unforced positive-viscosity histories whose
regularized cubic velocity moment first decreases and then exceeds its initial
value, while kinetic energy decreases. These analytic results retain every
generated mode; the algebra and weighted enclosures are exact. They distinguish
a valid family depletion law from a false extension across scales. Payment
for repeated arbitrary histories remains open; no blowup is constructed.

The [complete Bernoulli return test](labs/README.md#pressure-storage-and-the-complete-bernoulli-return)
separates an observer cost from physical amplification. On one actual
three-dimensional unforced viscous history, two positive pressure completions
increase while a regularized cubic velocity moment lies below its heat
forecast. Removing the initial pressure-variance term cancels the second
return but leaves an adverse fourth return. Exact weighted enclosures and
a uniform smooth inviscid comparison establish the signs on an actual
positive-viscosity interval. These analytic results rule out the stated
monotone reserves; they do not refute a full-data allowance or regularity.

The [cubic pressure reserve](labs/README.md#cubic-velocity-pressure-work-and-a-bernoulli-reserve)
uses a critical quantity preserved by incompressible material pullback.
A nonnegative pressure correction pays its full signed history, including
half the viscous cost, for the stated cellular flows with an arbitrary smooth
vertical component. The cubic quantity itself can grow on these actual viscous
flows. A separate genuinely three-dimensional datum generates pressure from
zero and violates the proposed automatic sign of the correction's defect.
The exact arbitrary-flow defect and its enstrophy-continuation consumer are
identified; a full-data payment for that defect remains open. These are
analytic arguments with exact checks, not new Lean certificates. The imported
forced construction has finite direct cubic force work but must violate
this signed pressure budget, providing a separate adversarial test.

The [material critical-history test](labs/README.md#material-coordinates-critical-diffusion-and-a-paid-physical-metric)
shows why following the actual fluid does not remove the geometric cost:
an unforced positive-viscosity flow can increase its critical norm measured
in fixed material labels, even with zero pressure. Retaining the evolving
physical metric restores the negative diffusion term. For arbitrary smooth
profiles transported by the stated shear, its deformation has an explicit
original-data payment for the complete continuation criterion. The exact
metric identity also holds along arbitrary smooth NS prefixes; paying its
deformation under unrestricted interacting parents remains open. These are
analytic statements with exact checks, not new Lean certificates.

The [relative self-work history test](labs/README.md#a-change-of-self-interaction-sign-with-finite-history-payment)
finds a sign reversal on an actual unforced viscous history: an initially
Beltrami perturbation first depletes, then produces, critical difference
mass through its own nonlinear term. An explicit commutator bound nevertheless
pays its absolute self-work over all time, for arbitrary smooth passive
profiles in the specified shear class. The payment uses original directional
variation and the parent's finite lifetime. Small genuine 3D feedback retains
the sign reversal and a full-history allowance; unrestricted parent renewal
remains open. These are analytic arguments with exact polynomial and rational
checks, not new Lean certificates.

The [critical shear-mixing test](labs/README.md#critical-amplification-in-a-paid-unforced-mixing-history)
shows that a fixed multiple of the initial critical mass is also insufficient.
Actual globally regular periodic flows can amplify that mass by an arbitrarily
large factor. A stochastic representation nevertheless gives an explicit
nonlinear initial-data allowance for the entire triangular reference history.
The amplification persists in genuinely three-dimensional, globally regular
perturbations with nonzero feedback into the original shear. A more
conservative allowance pays their complete coupled histories under the
explicit stability condition, which can require a very small perturbation.
No arbitrary-coupling payment is asserted. These are analytic PDE arguments
with exact checks, not new Lean certificates.

The [critical-history concentration test](labs/README.md#fixed-energy-concentration-of-the-actual-critical-history)
limits what energy-funded boundary observations can establish. On both R3
and the fixed torus, actual smooth unforced solutions with unit initial
kinetic energy can have arbitrarily large short bursts in the critical
history cost (494). Their kinetic energy loss tends to zero along this
family. Therefore a uniformly finite energy-only sum of quartet payments
cannot dominate that cost. An allowance from the full initial datum remains
open; these examples require a payment comparable to its initial critical
mass. The PDE interval and periodization arguments are analytic, supported
by exact source, viscosity-polynomial and scaling checks, not Lean-certified.

The [quartet phase-history bound](labs/README.md#actual-quartet-phase-dynamics-and-a-paid-observation-history)
derives the actual phase torque, shows uniform initial depletion of the
higher-frequency original parents, and tests the proposed angular alignment.
The angular feedback can point toward greater production. For any smooth
unforced periodic history, however, a fixed quartet's weighted rotation and
viscous maintenance have a finite allowance from the full initial energy.
The source includes every surrounding mode. This supplies a concrete paid
joint observation; it does not control the critical cost at arbitrary scales.
The physical results are analytic with exact algebra checks.

The [phase-sensitive second return](labs/README.md#phase-sensitive-second-return-of-the-complete-helical-flow)
compares actual 3D unforced evolution with its first Picard forecast. Two
families have identical initial spectral energies and helicity: one has a
strictly depleting fourth-order correction to negative-helicity mass, while
the other has a strictly amplifying correction. Both retain every generated
mode and pressure, at arbitrary fixed amplitudes and positive viscosity.
The sign depends on a joint parent phase. Negative mixed feedback alone
does not settle it, because the new second-generation square also contributes.
These are analytic short-time comparisons with exact polynomial checks;
the complete-history continuation allowance remains open.

The [complete-source helicity test](labs/README.md#complete-source-helicity-and-a-paid-changing-geometry)
shows that the full generated field can favor the opposite helicity even
when every initial mode has positive helicity. An explicit 3D periodic
datum and a whole-space localization retain all outputs and pressure.
The two-coordinate calibration nevertheless has an explicit all-time
allowance for the same signed production, at arbitrary amplitude. Thus
the failed source-sign rule does not prevent a complete history payment.
General 3D feedback remains unpaid. These are analytic results with exact
checks, not new Lean certificates.

The [helical renewal test](labs/README.md#helical-geometry-coherent-children-and-a-critical-history-reserve)
uses the classical helical decomposition while retaining the full NS equation.
Two same-sign parent pairs each produce a child with negative-helicity fraction
1/37, but their coherent sum produces an entirely negative-helicity child.
Complete return jets show positive critical storage above the heat forecast.
The exact signed production term has an explicit continuation consumer; its
arbitrary-data history payment is open. The physical arguments are analytic
with exact checks, and no decimated-model theorem is substituted for full NS.

The [fixed-band renewal calculation](labs/README.md#fixed-spectral-bands-and-coherent-generation-of-stretching)
absorbs any fixed finite band of vertical frequencies using the full energy
reserve, while retaining all interactions. Two elliptically polarized
parents generate positive signed stretching in an initially empty tail;
their shared cross term reverses the separate polarization signs. Actual
short unforced histories refute automatic pointwise viscous payment of
that tail. A two-coordinate version nevertheless has an explicit full-data
finite-horizon allowance. The genuinely 3D history payment remains open.
These are analytic results with exact checks, not new Lean certificates.

The [solenoidal geometric observation](labs/README.md#solenoidal-geometric-observations-and-a-complete-two-coordinate-payment)
discards gradients and nonpositive stretching directions before charging
the joint geometry. It has an explicit all-time payment for arbitrary
amplitudes of the known three-component, two-coordinate class, including
positive stretching. Actual 3D hidden modes introduce retained Reynolds
sources; an exact example makes the averaged parent's energy and enstrophy
grow. A logarithmic Fourier estimate nevertheless absorbs the actual
coordinate average using the full energy reserve. The remaining fluctuation
cost retains the full vorticity and curl; its original-data payment is open.
These are analytic arguments with exact checks, reusing the existing
certified Fourier inequality; no new Lean theorem is asserted.

The [physical enstrophy receiver](labs/README.md#physical-enstrophy-receiver-and-a-diffusion-feedback-budget)
retains the actual vorticity weighting in the geometric continuation
estimate. A finite original-data allowance for its cost, even with feedback
below the full normalized dissipation, would close the existing criterion.
The receiver's exact reaction and its concentration/direction costs are
retained. Known decaying eigenflow families have an explicit all-time
payment; the imported forced candidate violates the proposed allowance.
The arbitrary-data unforced payment remains open. These are analytic
arguments with exact checks, not new Lean-certified regularity results.

The [viscous geometric-cost test](labs/README.md#viscous-creation-of-signed-geometric-cost)
shows that diffusion can increase the signed directional observation on
an exact unforced cellular flow with zero actual stretching. The failure
holds at every amplitude and positive viscosity, and persists after
smooth regularization. A complete joint square pays one derivative term
from the existing initial-energy reserve; its angular and pressure
sources remain unpaid. This distinguishes a local diffusion-sign
shortcut from the open arbitrary-history estimate. The new results are
analytic with exact checks, not new Lean-certified physical bounds.

The [signed impulse geometry calculation](labs/README.md#signed-impulse-geometry-and-a-physical-continuation-allowance)
adapts the Chae--Lee geometric energy criterion to the original passive
parent and pressure impulse. A datum-controlled time integral of one
positive signed triple product would give an explicit nonnegative
reserve and the existing signed-renewal continuation allowance on both
domains. The complete pressure and mixed-diffusion sources are retained.
Exact decaying eigenflow families pass the test; actual unforced data
can create positive cost from zero initial impulse; the imported forced
candidate has infinite total cost. The arbitrary-data unforced payment
remains open. These are analytic arguments with exact checks, not new
Lean-certified physical estimates.

The [physical forcing test](labs/README.md#physical-forcing-defects-and-compatible-internal-sources)
shows analytically that the imported whole-space forced candidate defeats
the exact remaining exponential pressure-history bound, although its
direct normalized curl-force contribution has a finite allowance. The
complete reserve acquires an explicit orientation and impulse correction.
For an unforced flow, a fixed Fourier split instead produces two coupled
vorticity equations with opposite internal sources; their cross correlation
is necessary to recover the full squared-vorticity equation. Exact NS jets
and a smooth rotating forced shear check these identities. This identifies
constraints a history payment must use; it does not bound arbitrary
unforced histories or certify a new Lean theorem.

The [original-data boundary estimate](labs/README.md#original-data-boundary-smoothing-and-unrestricted-controls)
pays the endpoint score of every complete backward sampling history
using only the short regular interval guaranteed by the original datum.
A capped age weight gives a uniform payment for all bounded sampling
controls on both R3 and T3, with no controlled-density ratio assumption.
On the torus, kernel composition also pays the uncapped conditional
exponential at this boundary. The revised pressure reserve retains the
cap's derivative and all compatible squares. These analytic results
remove an endpoint cost; the interior pressure-connected stretching
source remains open. The kernel argument itself also allows forcing
outside the certified initial interval, so it cannot alone establish
the unforced regularity conclusion. Exact symbolic checks accompany
the derivation; no new Lean declarations are added.

The [conditional deformation payment](labs/README.md#conditional-deformation-and-an-original-energy-payment)
removes precisely the part of stochastic deformation invisible to all
endpoint observations. On the fixed torus, incompressibility and
drift-independent mixing bound the retained noise's second moment by
the original kinetic energy and viscosity, uniformly over sampling
duration on every available smooth prefix. A whole-space counterpart
uses the existing divergence-free kernel bound. These estimates pay a
terminal directional-score cost for sampling controls whose terminal
density ratio has a prescribed bound. They impose no small-data
restriction on the fluid, but do not pay arbitrarily concentrated
controls or the full integrated stretching source. The elliptic,
stochastic and PDE arguments are analytic with exact algebra checks;
no new Lean declarations are added.

The [projected-noise test](labs/README.md#projected-score-noise-and-conditioning-on-the-endpoint)
retains the complete joint evolution of vorticity direction and score
noise. Its proposed unconditioned exponential moment is infinite on an
explicit, globally smooth, decaying 3D Beltrami flow, while the actual
terminal score remains bounded. A change-of-measure argument identifies
the repeated sampling loops responsible for the failure. An exact
linear density equation retains the endpoint-conditional memory and
gives a sharper replacement for the failed bound. A rotating helical
shear supplies a positive calibration: the controlled directional-score
payment stays finite despite spatially varying vorticity direction.
These results are analytic with exact checks; they refute the tested
stronger noise-moment relaxation,
not the arbitrary-data continuation target.

The [compatible score-control calculation](labs/README.md#compatible-score-controls-and-stochastic-pressure-history)
combines the receiver reserve with relative entropy without spending the
sampling penalty twice. An exact unforced shear shows that the formal
pointwise maximizer need not be the gradient of any density; a retained
projection square measures this incompatibility. A stochastic
integration-by-parts formula identifies the actual score as Brownian
motion, a bounded original passive contribution, and pressure/rotation
noise along the same history. It also gives a finite entrance allowance
for the joint reserve on arbitrary smooth prefixes. Brownian and passive
terms have explicit payments; the remaining exponential noise moment and
the complete stretching history are open. The arguments are analytic
with exact algebra checks, not new Lean theorems.

The [normalized pressure-score calculation](labs/README.md#normalized-pressure-score-histories-and-the-point-kernel-endpoint)
derives the complete directional and mixed pressure equations, retaining
their spatial flux under controlled sampling. Normalization restores a
vorticity-growth factor beside the signed geometric diffusion. An actual
point-source kernel in an exact decaying unforced shear defeats a family
of positive quadratic pointwise Bellman certificates: their source grows
like inverse sampling time, although the pressure impulse vanishes.
The same candidate's terminal cost nevertheless has a finite payment for
every controlled sampling history of that shear, using half the control
penalty. Its stochastic entrance cost is also finite and nonzero. These
results distinguish local certificates from complete history payments;
the general full-datum allowance remains open. They are analytic with
exact algebra checks; no new Lean declarations are added.

The [physical kernel-score budget](labs/README.md#physical-kernel-entropy-and-the-joint-vorticity-score)
pays time-weighted Fisher information for point-source sampling along
arbitrary available smooth prefixes. Its allowance uses viscosity and
the original energy on whole space, and only viscosity and the fixed
domain on the torus. It also pays the time-weighted, uncontrolled
pressure-score observation. A joint vorticity-score equation cancels
explicit strain but retains an adverse geometric diffusion term. An
exact decaying unforced shear increases Fisher information for a smooth
receiver while its pressure impulse stays zero. Removing the time weight
and controlling the full Bellman histories remain open. These results
are analytic with exact algebra checks; no new Lean declarations are added.

The [pressure-impulse receiver calculation](labs/README.md#pressure-impulse-flux-and-the-receivers-entropy)
retains the exact spatial flux of the remaining stretching. Its bulk
derivative terms combine with diffusion into squares; a controlled
receiver retains an additional entropy cost and an orientation-weighted
impulse magnitude. An actual unforced history defeats paying its
remaining exponential moment solely from sampled impulse magnitude:
the former starts at order t^2, the latter at order t^4. Point-receiver
concentration and the full-datum allowance remain open. These are
analytic identities and interval arguments with exact checks; no new
Lean declarations are added.

The [passive-parent Bellman payment](labs/README.md#passive-parent-gradient-payment-and-the-pressure-impulse-remainder)
pays the gradient of the original velocity transported passively along
the actual fluid, including its sampling-control cost. Its allowance
depends on the original velocity maximum, viscosity and horizon, with
no smallness or unknown future norm. It leaves an explicit signed
pressure-impulse reaction, whose exponential history bound would imply
continuation. An actual unforced example makes this remainder positive
immediately. Four Lean inequalities certify the potential and squares;
the PDE comparison, stochastic integration and continuation reduction
remain analytic. The remainder is still open for arbitrary data.

The [signed-reaction calculation](labs/README.md#signed-reaction-renewal-and-gradient-correction)
retains the complete pressure and diffusion in the remaining stretching
reward. A positive gradient correction reverses the highest-derivative
diffusion term and cancels one strain contraction. A universal bound by
the original maximum fails: a family of smooth unforced data exceeds its
initial global corrected maximum for every fixed coefficient. A second
family isolates genuine pressure-driven creation of stretching, with zero initial stretching and
vorticity gradient at the receiver. Lean certifies six scalar ingredients
of the first family's whole-domain bound. Physical identification and
positive-time evolution remain analytic; a full-datum renewal allowance
is not refuted or established by these finite bursts.

The [joint sampling law](labs/README.md#joint-history-change-of-measure-and-velocity-payment)
keeps the metric loss and its sampling drift together. An exact change
of control removes both at the cost of one bounded endpoint term,
preserving the full control penalty. It strengthens the separate payment
below. Initial kinetic energy also pays accumulated velocity magnitude
under these controlled sampling laws. Ordinary stretching remains open;
an actual smooth datum increases its global vorticity maximum immediately.
Lean certifies the two control-shift identities. Path-measure, occupation
and positive-time arguments remain analytic, with exact physical fixtures.

The [metric-loss Bellman estimate](labs/README.md#metric-loss-bellman-payment-and-the-actual-sampling-density)
pays the transported-metric part of directional conversion along every
available smooth unforced history, using an original-data regularizer.
It leaves a quarter of the sampling-control penalty for the ordinary
stretching reaction. An exact density transformation also bounds the
uncontrolled receiver by a killed incompressible diffusion; the whole-space
estimate reuses Hess-Childs--Raquepas--Rowan's concentration theorem.
The remaining stretching and terminal concentration are not paid by these
results. The physical and stochastic arguments are analytic, supported
by exact fixtures; no new Lean theorem or arbitrary-data bound is claimed.

The [vorticity-direction payment](labs/README.md#vorticity-direction-payment-and-the-concentration-obstruction)
reuses Qian's classical vorticity--energy reserve, retaining its geometric
diffusion and nonnegative strain remainder. It pays spatial variation of
vorticity direction along every smooth unforced history, without a frame
normalization. Its local balance retains the actual boundary pressure
flux, whose total absolute cost is bounded at each fixed observation
scale. The directional-conversion equation still retains strain and mixed
frame derivatives. An actual concentrated whole-space family
rules out a universal linear conversion payment from this reserve alone.
The general estimates and positive-time argument are analytic, with exact
fixtures; no new Lean theorem or arbitrary-data bound is claimed.

The [joint covariance reserve](labs/README.md#a-joint-reserve-with-the-evolving-memory-retained)
uses incompressibility and the classical div--curl estimate to retain
pressure without losing derivatives. Mean-frame diffusion pays its gradient
product. Normalizing by the largest frame size reached so far gives a
nonnegative original-data reserve for weighted observations along every
smooth periodic history. The weights weaken as that frame size grows;
controlling this conversion remains open. These are analytic estimates,
supported by exact fixtures, with no new Lean regularity theorem.

The [evolving covariance calculation](labs/README.md#evolving-covariance-compatibility-and-its-pressure-cost)
derives the actual velocity–covariance discrepancy equation and its signed
work identity. Covariance gives a favorable anisotropic diffusion term;
a four-wave family makes the associated pressure-Hessian work larger.
An original background realizes the same pressure excess while enstrophy
increases. This rules out that isolated absorption, while retaining the
full-datum history estimate as the open target. Exact Fourier checks
support the analytic physical arguments; no new Lean theorem is claimed.

The [joint-parent boundary law](labs/README.md#joint-parent-covariance-and-ordered-release-histories)
retains the correlations that jointly determine the released fluid and its
frame memory. It allows an incoming frame and gives a finite strain price
for each actual fast release. A prescribed finite sequence can be realized
with all parents present in the original datum. Changing the release order
can leave the same limiting velocity but different inherited frame tensors
and different ordinary-vorticity conversion. These are analytic physical
limits with exact coefficient and pressure checks. Paying arbitrary later
parents generated by the fluid remains open.

The [inherited-frame calculation](labs/README.md#the-frame-inherited-from-an-oscillatory-parent)
tracks the original transported frame through an actual parent release.
Its mean tends to the identity, but its covariance retains a nonzero
tensor determined by the parent envelope. The release has a finite
integrated strain allowance uniform in the carrier frequency. An explicit
descendant then has decreasing weighted vorticity and increasing ordinary
vorticity along the fluid: the conversion factor worsens. Thus the frame
must retain both its parent history and the later cost of that conversion.
The profile and physical derivatives have exact checks; uniform release
and solution-interval arguments are analytic, not new Lean proofs.

The [source-direction reserve test](labs/README.md#source-direction-reserves-transport-and-schur-elimination)
adds the source's physical time derivative and also tests its transport
adjustment. A positive square locally pays the capacity-return example
below. Another actual released descendant makes every constant positive
quadratic form in either pair grow while core stretching remains costly.
Even minimizing the integrated square over its mixing coefficient at
each time leaves a growing Schur complement. The calculation identifies
the additional work that changing observation weights would have to pay.
These are analytic physical-interval results with exact matrix checks;
the full-datum history allowance and arbitrary-data regularity remain open.

The [source-capacity return](labs/README.md#an-actual-source-capacity-return-with-positive-core-cost)
gives an actual unforced periodic history on which the generated remainder's
source capacity returns to its earlier value while its enstrophy increases
and its remaining stretching cost is positive. The construction retains
the original heat reference and uses the oscillatory-parent release below.
It rules out paying every core-cost interval from a time-independent
function of this scalar capacity alone, even with parameters chosen from
the original datum. The full fluid does not return to its previous state;
its kinetic energy decreases. The interval and release arguments are
analytic, with exact Fourier jets and return brackets, not new Lean proofs.
Reserves retaining additional state or history and the full-datum allowance
remain open.

The [descendant geometry and all-scale absorption](labs/README.md#descendant-source-geometry-and-all-scale-separated-absorption)
identify source deformation as the main positive renewal in the released
adverse phase; covariance reinforces it, and the complete capacity growth
initially accelerates. Separately, an original-data frequency rule absorbs
an unbounded family of sufficiently separated interactions into one eighth
of the remainder's viscous dissipation. It combines disjointly with the
fixed-band payment below and leaves an explicit, smaller core-history
estimate for the same continuation theorem. The released adverse examples
remain in that core. These results are analytic with exact algebra checks;
no arbitrary-data regularity or new Lean certification is claimed.

The [descendant-capacity test and fixed-band payment](labs/README.md#descendant-capacity-renewal-and-a-fixed-band-force-payment)
show that one input phase reversal, preserving every modal energy, can
reverse a released descendant's stretching and capacity-renewal signs.
An actual unforced history defeats every constant normalization beta>=8
and every added nonnegative constant multiple of the source capacity,
at a fixed original-parent parameter. Separately, kinetic dissipation
pays the total low-band force supplied by all high-frequency parents
on every smooth prefix, with a finite original-energy reserve. Using
the full fluid and its original heat reference together also pays a
named portion of the generated-stretching target. The cost of following
finer receiving scales remains explicit and unpaid.
These physical results are analytic with exact algebra checks; the
arbitrary-data continuation estimate remains open.

The [oscillatory-parent release](labs/README.md#an-oscillatory-parent-releases-a-self-stretching-descendant)
constructs actual smooth unforced periodic histories whose fast initial
motion leaves a slower, self-stretching descendant. The initial-layer
analysis retains the pressure-generated vertical velocity and its return
into the carrier, then uses local stability to control the actual flow.
It refutes the current normalized reserve's universal pointwise payment
at each fixed parameter; the integrated full-datum allowance remains open.
The original parents' decay does not erase their surviving descendants.
The PDE realization is analytic, with exact Fourier checks, not a new
Lean-certified theorem or an unforced blowup construction.

The [finite heat-parent lifetime](labs/README.md#a-single-original-heat-reserve-for-all-time)
replaces the horizon-growing weight by one finite original-data allowance
for the original heat source and all mixed interactions. It applies on
every available smooth prefix on either domain; generated self-stretching
remains open. An exact triangular example starts with zero projected
nonlinearity, but unequal heat rates generate a later source. Its entire
remainder history is paid explicitly for arbitrary amplitudes. The reserve
therefore measures the original heat history, not just its initial source.
These PDE results are analytic with exact Fourier fixtures, not new Lean
declarations or an arbitrary-data regularity proof.

The [original-heat remainder estimate](labs/README.md#original-heat-parents-and-the-generated-remainders-critical-cost)
pays the original heat field and its cross-interactions over any prescribed
finite horizon, using only the full initial datum and viscosity. It applies
to every available smooth unforced prefix without a smallness assumption.
The remaining sufficient estimate concerns weighted self-stretching of
the actual nonlinear remainder, which starts at zero. Exact smooth seeds
give both signs for its first generated self-stretching, so that term
cannot simply be discarded. This reuses the classical heat-flow/remainder
decomposition; the physical estimates and continuation implication are
analytic, with exact Fourier checks, not new Lean-certified theorems.

The [normalized-storage history test](labs/README.md#normalized-storage-and-an-actual-first-generation-obstruction)
starts with zero stretching and strict initial payment, then follows the
stretching generated by the actual unforced flow. A common weight repairs
the initial payment for an entire amplitude, viscosity and dilation family,
but every fixed member of this normalized-storage family fails on a short
whole-space history after concentration. The initial source capacity remains
large enough to supply a separate reserve: the original heat trajectory's
source capacity pays this first burst without replenishment. Extending that
payment beyond the controlled local interval remains open. This distinguishes
payment at the initial state from payment preserved by evolving geometry.
The solution-history arguments are analytic; their Fourier fixtures
and complete observer derivatives have exact checks, not new Lean proofs.

The [concentrated receiver test](labs/README.md#concentration-and-the-limits-of-kinetic-energy-corrections)
shows that the joint source storage cannot satisfy its proposed universal
differential payment after adding any fixed continuously differentiable
function of kinetic energy alone. Smooth unit-energy concentrating data
have positive quintic renewal of order lambda^(11/2), exceeding the lower
orders of viscosity, source loss and the energy correction. The construction
retains pressure and generated mean outputs, and applies to actual short
unforced histories. It leaves full-initial-datum allowances open: the
initial source capacity itself grows with concentration. Localization and
PDE claims are analytic; the accompanying Fourier checks are exact.

The [filtered-source history payment](labs/README.md#filtered-source-histories-paid-from-full-energy)
pays the complete nonlinear renewal above any fixed positive heat cutoff,
through every smooth unforced periodic history, without a perturbative
smallness assumption. Its nonnegative reserve is an explicit multiple of
the fifth power of the full velocity's L2 norm. The evolving source adjoint
retains pressure, covariance and surrounding parents; its norm growth also
has an original-energy bound at fixed resolution. Refining the resolution
has two additional positive costs. The resulting estimate removes the
coarse part of the quintic defect in (214), while the small-heat-time part
remains open. These are analytic bounds with exact Fourier fixtures, not
new Lean-certified physical theorems.

The [covariance--Poisson correction test](labs/README.md#a-covariance-poisson-correction-and-its-complete-physical-defect)
derives a signed correction whose two principal diffusion terms cancel
the covariance work exactly. Its remaining covariance and observer
derivatives do not have a universal favorable sign. Explicit horizontal
input data in a frequency belt of relative width at most `1/16` violate
the corrected half-dissipation payment while the total trial reserve is
strictly positive. The original reserve pays at those initial states.
This rejects the proposed unit correction with the stated energy-cube
coefficient; it does not alter the earlier controlled-history result.
The full derivative and strict margins have exact rational fixtures;
their smooth-interval interpretation remains analytic.

The [source-transport and covariance decomposition](labs/README.md#source-transport-cancellation-and-the-evolving-covariance-interface)
identifies the signed terms left in the receiver reserve's highest nonlinear
derivative. Source transport cancels exactly; source deformation, heat
covariance work and surrounding-parent work remain. Only the anisotropic
covariance contributes to the projected force. Its physical-time equation
retains both viscous loss and the full nonlinear parents. Exact smooth
initial data show that covariance can reverse a depleting source-deformation
sign, even with zero initial mean. The calculation reuses Gaussian-filter
stress identities and tests the complete pressure projection. The PDE and
stochastic interpretations are analytic; no new Lean declarations are
asserted. Paying this combined work over arbitrary histories remains open.

The [receiver-history payment](labs/README.md#source-square-payment-through-an-actual-refeeding-history)
now carries the same energy-cube reserve through the entire constructed
feed--return--feed interval, including the generated mean. It also pays
through any prescribed finite number of the constructed approximate pattern
cycles after strengthening the original perturbation threshold. A quantitative
H3 estimate controls the complete reserve derivative, and the allowance is
fixed from the original data. Eight theorems in
`MettapediaNS.EnergyCubeReceiverReserve` certify the scalar payment,
interval composition and actual whole-space energy-cube derivative.
The periodic Sobolev identification and cycle application remain analytic.
The controlled neighborhood is essential; its replacement for arbitrary
interacting flows remains open.

The [source-square receiver test](labs/README.md#nonnegative-source-storage-and-an-energy-cube-repair)
completes the signed heat correction to a globally nonnegative storage.
The storage still fails its proposed universal payment: exact hidden-phase
data give positive nonlinear production exceeding the half-dissipation
allowance. Adding a fixed multiple of the full kinetic energy cubed repairs
both tested phases at every amplitude and integer harmonic dilation,
giving a short payment interval of each actual smooth NS solution.
This uses the leading-term design principle from polynomial fluid
Lyapunov methods. Controlling the reserve after the geometry changes
remains open. The heat identities and interval arguments are analytic,
with exact rational Fourier checks, not new Lean declarations.

The [receiver heat-correction test](labs/README.md#heat-lifetime-corrections-and-the-next-receiver-generation)
now gives an explicit signed correction and a quartic initial allowance
for generated stretching. The allowance pays the first return on a short
interval of the actual three-dimensional seed flow. It does not give a
universal history certificate: two smooth data with equal energy,
enstrophy, current stretching, signed heat forecast and quartic stock
have opposite next renewal costs. A scaled member violates the proposed
differential payment while its reserve is strictly positive. The full
evolving-mean defect is retained. These conclusions are analytic with
exact Fourier checks; no new Lean declarations are asserted.

The [fixed-parent feedback payment](labs/README.md#paying-the-weighted-feedback-into-a-fixed-smooth-parent)
now covers repeated nonlinear replenishment of an observed parent in an
arbitrary smooth unforced history. For a fixed smooth solenoidal test field,
its full internal source is bounded by kinetic energy. The square of that
energy pays the source multiplied by enstrophy and the bounded exponential
weight of the parent reserve. Eleven theorems in
`MettapediaNS.WholeSpaceParentFeedback` include the actual whole-space
source equation and interval payment. The periodic realization and its
combination with the preceding shear reserve are analytic.
Unobserved stretching and changing-observer costs remain open; this payment
does not exclude the imported forced construction or prove global regularity.

The [parent-weighted fluctuation reserve](labs/README.md#a-joint-parent-weight-pays-transfers-that-fixed-quadratic-weights-cannot)
tests a concrete certificate for the remaining signed stretching.
A fixed nonnegative quadratic Fourier storage cannot pay its universal
differential budget: exact shear transfers force a lowest-mode weight
of at least `2N(N+1)` across N receiver steps. This does not exclude
datum-dependent or nonlinear history certificates.
On the full triangular shear/passive-scalar class, the joint weight
`(exp(2|a|/nu)-1)Z` instead pays fluctuation stretching on every interval,
without a bandwidth restriction or resetting its allowance. Its derivative
retains both parent-renewal and receiver defects in a generalization.
Eight scalar/sequence theorems are kernel-certified in
`MettapediaNS.ShearFluctuationReserve`; the physical realization and
interval estimates remain analytic. Mutual renewal in arbitrary flows
is still open.

### Mathematical sources and concrete reuse

The cycle and history work uses established fluid dynamics and model
reduction alongside the existing formal library. The following are
mathematical sources, not additional Lean axioms or automatically imported
formal proofs.

| Source | Reused idea and present consumer | Scope still requiring proof |
| --- | --- | --- |
| [Gibson, Halcrow and Cvitanovic, *Visualizing the geometry of state space in plane Couette flow*](https://arxiv.org/abs/0705.3957) | Describe dynamics using coherent states and actual connecting trajectories. The [reciprocal cycle construction](labs/README.md#actual-three-dimensional-pattern-cycles-with-reciprocal-feedback) uses separated pattern observations with full-history tracking. | Their Couette setting has moving walls and energy input. Its recurrent solutions are not unforced periodic-torus examples; the local construction has approximate finite returns. |
| [*Exterior and vector calculus views of incompressible Navier-Stokes port-Hamiltonian models*](https://doi.org/10.1016/j.ifacol.2021.11.074) | Make energy exchange and viscous loss explicit at an interface. Equation (127) in the reciprocal-cycle lab identifies equal and opposite powers for an actual modal parent and its full remainder. | The modal split is derived directly; a spatial traction/velocity port realization or a complete port-Hamiltonian formalization is not supplied. Energy exchange alone does not control stretching. |
| [Lohmayer and Leyendecker, *Exergetic Port-Hamiltonian Systems: Navier-Stokes-Fourier Fluid*](https://arxiv.org/abs/2204.05135) | Typed graphical interfaces and composition with energy accounting inform the organization of solution components. Existing `BoundaryBellman` composition retains the intermediate witness and spent reserve. | This thermodynamic model includes additional state variables. Its full semantics is not identified with the incompressible NS history category here. |
| [Chorin, Hald and Kupferman, *Optimal prediction and the Mori-Zwanzig representation of irreversible processes*](https://math.huji.ac.il/~razk/Publications/PDF/CHK00.pdf) | Eliminating hidden variables leaves memory and an initial hidden-state contribution. Equation (131) retains these through an exact nonlinear Duhamel constraint. | This is not a closed Mori-Zwanzig memory kernel or an imported orthogonal-dynamics theorem; kernel construction, approximation error and any statistical assumptions remain separate. |
| [Germano, *Turbulence: the filtering approach*](https://doi.org/10.1017/S0022112092001733) | Compare filtered representations while retaining the nonlinear discrepancy. The selective heat reserve identifies complete intrinsic and both-parent cooling commutators. | A cooled snapshot is an observer, not an autonomous NS state. Its internally generated comparison terms and their original history payment remain necessary. |
| [Constantin and Iyer, *A stochastic Lagrangian representation of the 3-dimensional incompressible Navier-Stokes equations*](https://arxiv.org/abs/math/0511067) | Stochastic trajectories and covector reconstruction connect viscous dynamics to physical velocity. The existing `CovectorFluidBridge` treats its projected equation under explicit hypotheses. | The complete probabilistic construction and arbitrary-data stretching payment are not consequences of the reconstruction algebra alone. |
| [Morosi and Pizzocchero, *On approximate solutions of the incompressible Euler and Navier-Stokes equations*](https://arxiv.org/abs/1104.3832) | A posteriori residual and norm estimates connect approximations to actual solutions. The transfer-reversal examples use this validation principle with an explicitly derived nonlinear L2 comparison. | Their Sobolev control inequalities include an existence conclusion under their hypotheses. The local L2 transfer certificate instead uses the separately established global stability neighborhood; it does not establish arbitrary-data regularity or import their norm constants. |
| [Bardos, Lopes Filho, Nussenzveig Lopes, Niu and Titi, *Stability of Two-dimensional Viscous Incompressible Flows Under Three-dimensional Perturbations and Inviscid Symmetry Breaking*](https://arxiv.org/abs/1201.2742) | Relative kinetic energy compares a full flow with a known symmetry-preserving reference. The [reference-stretching reserve](labs/README.md#reference-stretching-paid-without-perturbative-smallness) couples that energy to a negative-Sobolev observation of generated feedback. | Their cylinder boundary hypotheses and constants are not imported unchanged. The new smooth comparison is derived on the stated torus/whole-space domains and leaves pure perturbation self-stretching unpaid. |
| [Goulart and Chernyshenko, *Global Stability Analysis of Fluid Flows using Sum-of-Squares*](https://arxiv.org/abs/1101.1043) | Use an inviscid invariant for the highest polynomial degree, and signed lower-degree corrections. The [energy-cube repair](labs/README.md#nonnegative-source-storage-and-an-energy-cube-repair) applies this design to receiver storage and certifies a scalar quadratic sign by its exact discriminant. | Their result concerns stability relative to a reference flow. Here only the stated initial-data families and short actual intervals are paid; arbitrary-history stretching control and unresolved-mode estimates remain open. |
| [Johnson, *On the role of vorticity stretching and strain self-amplification in the turbulence energy cascade*](https://arxiv.org/abs/2102.06844) | Equations (2.44)--(2.46) identify Gaussian-filter covariance through a heat equation and filtered gradient products. The [source-covariance interface](labs/README.md#source-transport-cancellation-and-the-evolving-covariance-interface) uses that identity with filter variance `2nu s`, then pairs its anisotropic stress with the receiver reserve's actual observer. | The borrowed filtering identity is kinematic. The new signed observer work and physical-time covariance equation do not supply a closed memory model, stochastic-control identification or arbitrary-history payment. |

The operative interface is a compatible history, not just a named flow
pattern. For the new cellular family, the observed parent coefficient
alpha and hidden field h obey the full NS equations together; the powers
`alpha F` and `-alpha F` cancel, and one original reserve pays every
later interval of `|F|`. Opposite hidden phases give the same observed
initial parent and energy but opposite transfer. Thus a reduced model
must retain joint information or prove an upper bound valid for every
compatible hidden history.

This already has concrete formal support: `FilteredHistory` retains
hidden coefficient histories for diagonal Fourier multipliers;
`LinearBoundaryReduction.System.feedback_elimination` preserves an
internally generated load after linear elimination;
`BoundaryBellman.CostedRelation.Bounds.comp` and `Bounds.iterate`
compose certified costs; and `WholeSpaceHistoryBridge.Segment.comp`
glues actual whole-space solutions with matching full endpoint data.
None of these is a nonlinear Schur inverse, a closed fluid memory kernel,
or an identification of the new periodic rank-one projection with the
existing diagonal Fourier theorem. Those mathematical distinctions remain
part of the interface specification.

### Existing formal reduction

The imported [linear Schur reduction](../mettapedia/Mettapedia/GSLT/Dynamics/README.md)
retains the affine contribution of internal forcing. Its constrained extension
also retains the equation generating that forcing from the reconstructed
interior. It provides no nonlinear Navier–Stokes inverse or stability bound.

`MettapediaNS.FilteredHistory` uses `InfiniteFilteredEquation` and
`FourierRelaxation` to derive the following identities from the existing
`LocalInfiniteVelocitySolution`. For a static bounded Fourier multiplier `P`,
write `v = P u`, `w = u-v`, and let `R` be the full viscous coefficient RHS:

```text
v' = R(v) + F_P(u)      F_P is the actual pressure-corrected subgrid force
w' = (I-P) R(u)         the hidden modes obey the same unforced evolution
```

`forcing_eq_subgrid` proves that any claimed force in the first equation
equals `F_P(u)`. `reconstructs_unforced_coefficient` proves the converse
coefficient equation when that equality, `P(v+w)=v`, absolute convergence of
the convolution, and the hidden evolution hold. It asserts no existence of
such hidden modes, spatial smoothness, or whole-space realization.

`hidden_mode_history` additionally retains the complete signed history:

```text
exp(d_q t) w_q(t)
  = w_q(0) + (1-P_q) integral_0^t exp(d_q s) N_q(u(s)) ds,
d_q = 4 pi^2 nu |q|^2.
```

Here `N` uses every nonlinear parent and the Leray projection. Time is
physical time. The complex phases, the original hidden datum, and the
coupling to the full field remain. Moving filters would add their time
derivative. Constructing a Schur inverse on a suitable space of these
histories and bounding repeated regeneration remain open.

This distinguishes three embedding questions. Reproducing an exact velocity
on an open region requires matching its differential equation, up to a
pressure gradient; reproducing an angular mean or Fourier observation permits
an effective Reynolds/subgrid force; reproducing an approximate singular
mechanism needs quantitative control of the approximation and its history.
These are different claims.

The revised [Constantin--Ignatova--Vicol paper](https://arxiv.org/abs/2609.20803v2)
supplies a geometric exclusion under its precise hypotheses; see the
[living overview](../../papers/benxiv/goertzel_ns.pdf),
"Anisotropic rigidity, circulation and the scope of forced constructions".
`MettapediaNS.AnalyticCoreObstruction.no_exact_axial_replica` now checks the
identity-principle component: an analytic axial velocity cannot agree on a
connected region with a profile that vanishes on an open patch and is
nonzero elsewhere. It imposes no exterior conditions. Spatial analyticity
of the actual PDE solution and the upstream profile's two observed values
remain separate obligations; the paper's full PDE exclusion is not
Lean-certified here. Approximate and filtered reproduction remain distinct.

For the parent/complement programme, the next applicable literature contract
must retain the angular complement's derivatives and its quadratic Reynolds
force. A bound on total energy or an exact-core identity alone supplies no
uniform bound on those derivatives along arbitrary histories.

The full proof map in the living overview also retains CIV's Proposition 1.5
and Lemma 5.1. The four controlled meridional quantities omit the potentially
larger derivative `∂r uz`; its stretching term is paid by integrating
`ωr = -∂z uθ` by parts and retaining vorticity diffusion. No small supremum
bound on the full strain is assumed. The regular-annulus constants and
the time at which meridional smallness holds are solution-dependent in
the cited compactness argument; the paper does not supply our desired
uniform original-data allowance. The angular projection is distinct from
the preceding thin-domain vertical projection. Moving the axis adds work
which the fixed-axis theorem does not estimate.

The geometric route continues to target the interaction between a coherent
part and its complement. The common-axis estimate and mixed-axis obstruction
in `papers/ns_forced_tail_budget.tex` must be read together: coherent depletion
is controlled for the stated class; a full-datum bound on signed regeneration
through the complement is still required. Boundary elimination must preserve
the stretching observable and its resource accounting, not only velocity.

## Bellman certificates on actual fluid histories

`MettapediaNS.WholeSpaceHistoryBridge` instantiates
`GSLT.Dynamics.BoundaryBellman` with actual smooth, unforced `NSEvolution`
segments on `ℝ³`. Each segment retains its full initial and final velocities,
positive physical duration, and viscosity. Compatible segments concatenate
to another actual evolution. The window state also retains elapsed time.

For each derivative order `n`, `production_integral` identifies the signed
cost with the literal PDE energy production:

```text
cost_n(segment) = integral_segment production_n dt = E_n(end) - E_n(start).
cost_n(segment) + R(end) <= R(start).
```

The second line is the certificate obligation. Composition cancels the
intermediate reserves, without granting a new initial allowance at each seam.
The kinetic case `n = 0` has the proved certificate `R = 0`, by the unforced
energy inequality (`kinetic_bounds`, `kinetic_history_cost_nonpos`).

For `n = 1`, `orderEnergy_le_of_reserve` derives a gradient-energy bound at
every time from a nonnegative reserve certificate for all admissible segments
in the finite window. `hasNSEvolution_of_bellman` then applies the existing
whole-space continuation theorem. Its hypothesis requires such a real-valued
reserve for each horizon, over all full velocity states. The initial value
depends on the full datum. Existence of this stronger certificate is open;
it is not established by the composition theorem or the kinetic-energy case.
A more restricted certificate may instead use a proved reachable-state space.

This cost is ordinary signed order-energy production including full viscous
dissipation. It is not identified with the auxiliary caloric renewal or the
transported-frame energy. Those observables need their own production and
comparison theorems. Likewise, no identification with a Schrödinger bridge
optimizer is asserted. The framework permits such a later consumer while
keeping its fluid realization and analytic bound as explicit obligations.

The next concrete geometric observable is recorded in
[`labs/transported_frame_metric.py`](labs/transported_frame_metric.py) and
`StochasticLagrangian.TransportedFrameMetric`. A transported vector and its
positive frame tensor have an inverse-metric quadratic form whose explicit
strain terms cancel, leaving a nonpositive diffusion square and the exact
forcing term. Its regularized negative logarithm satisfies a drifted HJB
identity with a nonnegative geometric source. The Lean module proves the
finite matrix algebra; the stochastic realization and parabolic comparison
are analytic. Exact unforced shear and Beltrami tests retain the physical
equation and pressure. A bound on the changing metric in the actual
vorticity direction remains open, so this observable is not yet a reserve
for the ordinary order-one production.

`StochasticLagrangian.TransportedFrameDirection` checks the scalar quotient
and HJB algebra needed for that comparison. The metric diffusion loss enters
the physical-to-metric ratio with a positive sign. A logarithmic scalar
renormalization cancels this term from both sides of the corresponding HJB
barrier, leaving the ordinary physical stretching obligation. The exact lab
`transported_frame_direction.py` supplies smooth periodic unforced initial
data with positive stretching and pressure-driven stretching production at
a point where the metric diffusion cost is zero. This excludes a proposed
local payment by that cost alone; full-datum reserves and joint tensor,
pressure and history corrections remain open. The existing
`LocalMaterialStretching.hasDerivAt_stretchingAlong` supplies an actual
material-evolution identity for this retained stretching variable.

`StochasticLagrangian.PressureBoundaryResponse` gives an energy-paid part
of that pressure history. It proves sharp bounds for the explicit fourth
Newtonian angular kernel, its spatial integral away from a fixed radius,
and the time-integrated response under a common energy bound. Directions
and integration regions may change with time. Analytic identification
with the actual whole-space far-pressure Hessian gives
`||P_far|| <= 6 ||u0||_2^2/(pi R^5)`. The identification with the physical
pressure and its operator norm is not yet a Lean theorem in this module.

For the joint quantity `|omega|^2+tau^2|(grad u)omega|^2`, a bounded
far-pressure contribution is absorbed with coefficient `1/tau+tau K`.
The signed near-pressure work and viscous cross-gradient term remain
uncontrolled. The companion `labs/pressure_boundary_response.py` derives
the exact exterior pressure of a compact radial swirl and checks two
whole-space initial-data constructions with the same local core and
energy but opposite pressure-driven second directional growth. These are
analytic local unforced-flow tests, not recurrent-growth or singularity
results. Their derivation and formal scope are in the labs README.

`StochasticLagrangian.SwirlPressureHistory` continues this test to the
first pressure-response derivative. The analytic calculation uses actual
local unforced evolutions of a radial core and counter-rotating remote
swirl pairs. Their initial pressure-excess tensor can point in any
trace-free symmetric direction. With a common remote radial profile and
radius, its initial rate consists of viscous decay plus a rotation
commutator with zero quadratic work. Different widths can instead cause
the combined pressure norm to grow as cancellation between individually
decaying parents is lost; the module certifies an explicit example.
The radial geometry immediately develops meridional motion, so this is
an initial law, not an invariant class of solutions.

The Lean module proves the nonnegative energy allocation in an eigenvector
frame and an interval certificate for symmetric matrix histories with an
explicit geometry defect: the final squared pressure norm plus the
integrated damping cost is at most the initial squared norm plus the
integrated defect cost. Bounding that defect for arbitrary physical
histories, and connecting this pressure reserve to directional vorticity,
remain open. The physical first derivative is analytic; the companion
`labs/swirl_pressure_history.py` checks its algebra and independently
cross-checks its pressure-source integral numerically.
These fixed-distance tests specify necessary history information; they
do not supply the open estimate for nearby parents at changing scales.

`StochasticLagrangian.AlignedPressureReserve` supplies a candidate that
jointly retains directional strain, vorticity and incoming pressure.
The analytic test in `labs/compressed_parent.py` places remote swirl
packets inside a compact axial straining flow. Their initial pressure
rate includes changing separation, deformation, reaction of the
surrounding fluid and the exact finite-background correction. The
resulting aligned feedback has a positive polynomial reserve controlling
physical vorticity. Lean proves its signed defect identity and interval
balance, including the terminal reserve. The geometry is not invariant,
and no arbitrary-flow defect allowance is proved.

`StochasticLagrangian.LocalDirectionalPressure` identifies the strain
slot with the actual local unforced periodic solution along material
paths, away from vorticity zeros. The rate keeps the nonalignment square,
the actual directional pressure Hessian and both viscous Laplacians.
The physical pressure expression and a retained pressure summary may
differ; their difference enters the strain defect explicitly. Initial
agreement with a remote excess does not identify their later histories.

The lab checks that spatial diffusion requires additional cross-gradient
terms, and that actual planar-flow correlations make those terms
dissipative. The earlier mixed-parent flow already makes the observed
joint reserve increase initially. A separate compact compression test
shows why replacing the retained pressure history by an instantaneous
pressure expression can also cause initial growth. These facts leave
the signed full-datum history budget open; they are not singular flows.

`MettapediaNS.WholeSpacePressureHistory` pays one actual pressure-history
source from the kinetic energy that viscosity consumes. For a smooth
unforced whole-space evolution, let `Fν,R` be the separated fourth
Newtonian kernel applied to `-2ν Σj ∂j u ⊗ ∂j u`, sampled at any moving
receiver and unit direction. The checked estimate retains the terminal
energy:

```text
integral_0^t R(s)^5 |Fν,R(s)(s)| ds + (6/pi) E(t) <= (6/pi) E(0).
```

Here `E=||u||_2^2` and every sampled radius is positive; it may shrink.
In a nonnegative regime of the joint reserve, choosing
`R^5 |omega|^2 >= Λ > 0` bounds this pressure-slot work by
`[1995/(77 pi Λ)] (2ν ||grad u||_2^2) reserve`. This supplies the concrete
correction `reserve * exp([1995/(77 pi Λ)] E(t))` for this channel.
The radius choice does not remove the near field, moving-cutoff terms,
or the other geometric and viscous defects.

The accompanying exact Fourier checker `labs/pressure_history_source.py`
retains the full generated source and verifies two forms of the actual
pressure evolution, directional cancellation and the instantaneous
pressure-input defect. The general PDE identification of the kernel
source is analytic; the source bound and its actual energy payment are
Lean-certified. Nonlinear transport and pressure-velocity reaction,
nearby interactions, and a nonnegative physical reserve remain the main
unpaid obligations. The whole-space kernel estimate is not asserted for
the periodic Green function.

The analytic calculation in `labs/transverse_strain_history.py` now
retains arbitrary transverse strain and changing vorticity direction.
A compact smooth whole-space datum realizes the complete pressure
comparison at its initial core. For `Omega=|omega|>0`, the nonnegative
transverse quantity `K=delta^2+(19/4)|Sxi-(xi·Sxi)xi|^2` has an exact
actual-flow evolution with the physical pressure and both viscous
Laplacians retained. In the comparison dynamics its normalization
`kappa=K Omega^(-10/7)` decreases during extension, giving an explicit
vorticity bound for one such episode from its incoming state.

Compression with a turning direction can replenish this resource:
the compact unforced test has `L kappa=171/7>0` while its initial
pressure and viscous defects vanish. This rules out global monotonicity
of that candidate, not a full-datum history allowance. The next physical
obligation includes compression-to-extension cycles, their pressure
defects and the cost of crossing low-vorticity regions. The general
identities and compact local-flow argument are analytic, checked by
exact angular integration and complete Fourier tangents; no new Lean
certification or arbitrary-data bound is asserted for this extension.

`StochasticLagrangian.StrainCycleReserve` supplies a nonnegative
sixth-order polynomial of strain and vorticity that is conserved by
the complete compact-core comparison, including turning and anisotropy.
Its eigenframe certificate and signed moment-defect production are
Lean-certified. It is not itself coercive in vorticity. An analytic
quantitative estimate uses it to bound the intrinsic compression/turning
cost whenever the strain spectral diameter satisfies
`diam(S)^2 <= (63/190)|omega|^2`. The resulting comparison-history
allowance is `(684/7)(1+J6_initial) times elapsed time`, with no restart
after individual episodes. The normalized scalar payment is also
Lean-certified; the spectral estimate and physical moment identification
remain analytic.

The accompanying `labs/strain_cycle_reserve.py` retains actual pressure
and viscosity in the invariant's evolution. A positive-viscosity Fourier
datum increases it, so its comparison conservation cannot be used for
unforced NS without paying those defects. A compact actual unforced
family makes a short compression-and-return cycle strictly inside the
spectral regime. This is a finite-cycle construction, not repeated
unbounded renewal. The remaining obligations are the invariant's signed
physical production, the other transverse-resource defects and entry
or exit through the complementary strain-dominated regime.

`StochasticLagrangian.StrainCycleDiffusion` and the accompanying exact
lab test the stochastic extension on compatible incompressible spatial
jets. A complete periodic unforced family has positive parabolic
production of `J6` at zero spatial gradient, including its actual
pressure contribution. The old instantaneous pressure-strain weight
also has an unfavorable quartic diffusion term. Changing its vorticity
weight to `|omega|^2` cancels that term in the family and pays the initial
`J6` diffusion source. The resulting quartic expression is
`5(omega.Somega)^2/|omega|^2 +(63/95)|omega|^4 -2 omega.Pomega`.
Its positive core is explicit; the directional pressure mismatch can
destroy positivity. A rotated parent packet does so, and a separate
positive-viscosity datum has positive parabolic production. The Lean
certificates cover the jet expansion and rate comparisons; the full
physical equation and Fourier realizations remain analytic. None of
these initial-time tests establishes an arbitrary-history allowance.
Under its stated coercivity and separation-scale hypotheses,
`WholeSpacePressureHistory.quartic_viscous_source_le` transfers the
existing kinetic-loss payment to this corrected quantity, with the same
coefficient `1995/(77 pi Lambda)`. The other physical defects remain open.

`StochasticLagrangian.PressureCoreEnvelope` removes that pressure-sign
condition by smoothly taking the maximum of the regularized pressure
expression and its nonnegative core, with a positive offset. The resulting
`Y` satisfies `Y >= 1+(44/95)|omega|^4` without a pressure hypothesis and
has an explicit upper bound from the initial strain, vorticity and pressure
Hessian. Fixed positive regularizers make it smooth at vorticity zeros.
The smooth-switch derivatives are Lean-certified; its parabolic switching
term is favorable. The complete branch equations remain analytic, with
independent exact Fourier checks in `labs/pressure_core_envelope.py`.
The earlier packet tests now have positive reserve and nonpositive
production, while a general unforced datum still has positive production.
`WholeSpacePressureHistory.reserve_viscous_source_le` pays the separated
viscous pressure channel at any fixed radius `R>0`, including zero
vorticity, with coefficient `9/(pi R^5)` times actual kinetic-energy loss.
The correction `Y exp(9 E(t)/(pi R^5))` absorbs this channel over the full
history. The remaining normalized signed production, not positivity,
is the open Bellman-history estimate for this candidate.

`MettapediaNS.WholeSpaceCubicHistory` pays a further physical channel over
entire unforced histories: cubic stress transport at fixed separation.
The common flux envelope `B=||u||_2 ||u||_4^2` is at most actual kinetic
loss plus `a=27 S^6 E0^3/(32 nu^3)`, where `S` is the imported Sobolev
constant. Its history allowance retains terminal kinetic energy.
The full stress identity also gives an analytic signed bound `E0` on
pressure transfer into any fixed global unit direction. A moving or
spatially weighted observer adds explicit transport, rotation, diffusion
and pressure boundary work; the corresponding endpoint certificate is
Lean-checked, while its actual-fluid identification is analytic.
The exact lab `pressure_stress_transport.py` retains every one of those
terms. The remaining geometry question is the cost of tracking a small,
rotating, possibly shrinking dangerous region. Fixed-scale signed bounds
do not supply the required uniform allowance for such histories.

`MettapediaNS.WholeSpacePressureObserver` bounds a smooth separated
pressure observation with the reserve's actual normalized weight by
`9 E(t)/(pi R^5)`. Its complete signed generator can consequently be
paid by endpoints. The same certified bound controls the change in the
logarithmic reserve when that separated pressure is removed from its
observation; the nearby dynamics still retain all physical pressure.
The analytic identification uses a receiver and its
parents driven by the same backward Brownian displacement: the kernel
sees only their relative fluid velocity, while the shared diffusion
retains mixed gradients of the fields. The exact lab
`synchronous_pressure_history.py` recovers the actual pressure evolution
after parent integration and includes the evolving reserve weight.
The stochastic identification and endpoint expectation are analytic;
the spatial primitive bound is Lean-certified. Mixed gradients can have
either sign, and the individual weight and near-field costs remain open.

`MettapediaNS.PressureCoreReaction` pays the direct distant-pressure
reaction that remains in the strain after changing that observation.
Its normalized size is at most `(9/4) ||P_far||_F`, uniformly in strain,
vorticity, nearby pressure and the positive regularizers. The analytic
separated-kernel bound gives the actual fixed-radius history allowance
`27 E0 H/(pi R^5)`, along any receiver history on a horizon `H`.
The scalar sensitivity and its conversion are Lean-certified; the
actual tensor/PDE identification is analytic. The exact companion lab
`near_pressure_reaction.py` keeps the full pressure in the nearby parent
equation and retains its singular-kernel commutator and all gradient
terms. Its Fourier splits check the identity, not a spatial cutoff.
The corrected reserve still has positive production on smooth unforced
data. Nearby parent histories and shrinking scales remain unpaid.

`MettapediaNS.PressureViscousMemory` isolates why receiver diffusion alone
cannot pay every pressure source. A smooth two-wave periodic family has
mean squared speed four and zero receiver first gradients, but a positive
parabolic viscosity contribution to `Y`, with normalized rate at least
`(16/55) nu n^2`. This is an instantaneous obstruction; the temporal heat
derivative is a different quantity. The scalar family bounds are
Lean-certified, and its full Fourier realization is exact-symbolically
checked in `labs/viscous_parent_memory.py`.

The same lab develops an analytic correction on actual smooth prefixes:
retain the positive matrix `C` solving `D C=2nu sum_j partial_j u tensor
partial_j u`, `C(0)=0`. Its trace mass is exactly `E0-E(t)`. The augmented
stress `u tensor u+C` has fixed trace mass and retains the full signed
pressure work while its explicit viscous source cancels. The backward
stochastic representation identifies `C` as expected accumulated velocity
quadratic variation, generally not terminal velocity covariance. This
state composes through the actual advection-diffusion propagator without
restarting its resource. Its pressure correction cancels the identified
initial defect. The construction and identification are analytic; full
NS time jets check the equations and trace conservation through two time
derivatives. Nearby memory pressure, the transport commutator, and the
remaining geometric gradients still require a signed history bound.

`MettapediaNS.ViscousMemoryEntropy` supplies scalar certificates for a
nonnegative reserve on those actual memory histories. For fixed `eta>0`,
add `integral [tr C-eta log det(I+C/eta)]` to kinetic energy. The analytic
PDE balance shows that its decrease pays both
`2nu eta tr((eta I+C)^(-1) G)` and the nonnegative matrix gradient cost
`nu eta sum_j ||(eta I+C)^(-1/2) (partial_j C) (eta I+C)^(-1/2)||_F^2`.
The total payment plus the terminal reserve is exactly the initial
kinetic energy, so this resource is not reset at history boundaries.

Where the largest regularized memory eigenvalue is at least twice the
second, the same cost controls the principal-direction projector's
spatial gradients and complete backward stochastic drift, including
diffusion. The corresponding analytic spacetime bounds have constants
`4E0/eta` for its noise quadratic variation and `48E0/eta` for its
parabolic drift. These are integrated over space; they do not bound
arbitrary individual or controlled receivers. The memory direction is
also not identified with the vorticity direction. The exact lab
`viscous_memory_entropy.py` checks the entropy balance, pressure and
projector formulas on complete unforced shear histories. Scalar entropy
and orientation coefficients are Lean-certified; the actual matrix/PDE
history theorem is analytic. Its remaining consumer is the signed
nearby-pressure/vorticity estimate, with receiver concentration retained.

`MettapediaNS.ViscousMemoryPressure` now bounds the action of the memory
stress divergence using that paid matrix metric. Analytically, for a
smooth receiver tensor `M` with pressure `q_M`, the signed memory-pressure
pairing is bounded by `alpha E0` plus
`integral tr(H) grad(q_M).H grad(q_M)/(4 alpha nu eta)`, where
`H=eta I+C` and `alpha>0`. The second term is an explicit unpaid receiver
cost. Six finite-dimensional statements certify the weighted divergence,
pairing and rank-one defect bounds. The pressure integration and actual
history application remain analytic.

The exact `viscous_memory_pressure.py` test also shows why directions alone
do not close this estimate. Complete unforced Taylor--Green histories
retain a constant memory eigenframe, yet transport generates memory
pressure at second order in time and a positive direct contribution to
the current reserve over a short interval. This refutes a turning-only
payment with no further allowance, not a full-datum history budget.
The full entropy metric still charges amplitude changes. A whole-space
heat-kernel check shows that the displayed receiver norm diverges in
the unsmoothed point-receiver limit even with zero memory. It therefore
cannot be inserted directly into the Bellman target; physical pressure
cancellations and concentration control remain necessary.

`MettapediaNS.ViscousMemoryNormalization` supplies a more direct candidate:
divide the joint envelope by `h=det(I+C/eta)^(1/3)`. Analytically,
`1<=h<=1+tr C/(3eta)`, and the actual memory equation gives
`D h=h Q_geom`, with `Q_geom` a nonnegative source-plus-shape cost.
The nonnegative resource
`integral [|u|^2+tr C-3eta(h-1)]` pays `3eta integral h Q_geom`.
The normalized logarithm has auxiliary sampling drift
`-u+2nu grad(log h)` and remaining source `B_near-Q_geom`.
A Doob density identifies this law with a reweighting of actual viscous
paths; it does not change the fluid equation. Memory is retained at seams.

A uniform full-datum bound on `Y_hat/h` would suffice for continuation
in both settings: it bounds `|omega|^4` by a constant times `1+tr C`.
Splitting low and high vorticity avoids integrating the constant over
whole space. `WholeSpaceMemoryEnvelope` now certifies the connection to
the actual unforced PDE and the official whole-space continuation theorem:
the literal production obeys `W'<=W+integral |omega|^4`, and a finite-mass
majorant turns this into a linear inequality for `W=integral |omega|^2`.
The proof uses Betchov's identity and a finite sum of squares; it requires
no pressure singular-integral estimate or interpolation inequality.
The determinant/PDE memory construction and stochastic identification
remain analytic. Exact matrix jets and complete shear histories check
those formulas. The periodic continuation application remains analytic.

`WholeSpaceMemoryExcess` further permits the spatial mass bound to vary
in time, requiring only a uniform bound on its time integral. Consequently
it suffices analytically to bound the space-time excess
`integral integral (exp(-kappa t)Y_hat-b h)_+`, for a fixed initial-data
threshold `b`. Here `kappa` pays the already controlled separated reaction.
This allows pointwise peaks and places the remaining estimate in the same
spatially integrated setting as the paid geometric cost. The lab derives
its exact signed pressure/parent-production target, retaining changing
geometry, all nearby terms and accumulated memory.

Both modules also certify failure of their respective mass criteria for
the actual imported forced singularity. They retain its smooth compact
forcing and bounded derivative norms; no hypothetical surrogate is used.
Analytically, its accumulated memory and geometric payment still have
finite spatial budgets, but its space-time envelope excess is unbounded.
This excludes a proof based only on those finite budgets. It does not
refute an estimate using the exact unforced parent equations, nor identify
which separate term of the new reserve carries the forced divergence.
The signed excess bound and the stronger controlled-history bound remain
open; neither is supplied by the normalization alone.

For pressure estimates, `ViscousMemorySoftExcess` supplies the differentiable
alternative `F=(X-b h)_+^2/X`. It obeys `X<=2b h+F`, so its time-integrated
mass also supplies the actual continuation hypothesis. Its convex
perspective Hessian pays the gradient of its continuous threshold weight.
The lab identifies why this matters on a complete unforced mixing family:
a sharp region selector gives an infinite derivative-based pressure norm
even when actual memory-pressure work is zero. The differentiable weight
removes that interface defect. This does not control the remaining tensor
derivatives or the nonlocal weighted receiver cost.

The same family has genuine vortex stretching and an explicit stochastic
parent-history bound, yielding a finite all-time excess allowance. The
horizontal parent decays by the heat equation and drives a passive vertical
component. The PDE and full-history estimate are analytic; exact algebra
checks the reduction and the limiting interface. Extending the payment to
mutually amplifying NS parents remains open. These periodic examples are
not finite-energy whole-space fields or arbitrary-flow estimates.

`PressureDiffusionCompletion` supplies scalar certificates for a repair of
the remaining tensor derivative. The exact lab first exhibits genuinely
three-dimensional unforced data whose canonical pressure and retained-memory
correction leave a positive quadratic viscosity contribution to the preceding
envelope. This excludes an automatic nonnegative-diffusion comparison, not a
finite history allowance. Its datum-fixed excess is initially inactive.

The analytic repair keeps both pressure and core branches and completes them
by `48 (||grad u||_F^2+sqrt(sigma^2+||P_hat||_F^2))^2`, for fixed positive
`sigma`. Taking the Euclidean norm of these two positive completed branches
gives a smooth convex observable `Psi>=12|omega|^4`. Its diffusion pays the
entire strain-receiver derivative, with the explicit local weight `1/Q`,
where `Q=||grad u||_F^2+sqrt(sigma^2+||P_hat||_F^2)`. The existing soft-excess
continuation bridge can consume its coercivity; the already controlled
stochastic mixing family also retains a finite all-time allowance.

Nine Lean statements certify scalar curvature, branch and receiver-payment
steps. The uniform matrix differentiation and physical PDE application are
analytic, with exact algebra checks in `labs/pressure_diffusion_completion.py`.
The completion adds genuine reaction terms, which remain in the signed
history obligation. Its local weighted gradient payment does not bound the
anisotropic nonlocal memory-pressure norm. Neither arbitrary-data continuation
nor the repeated renewal estimate is established by this repair.

`WholeSpacePressureDiffusion` now ties a new pressure cost to the actual
constructed Helmholtz pressure of arbitrary smooth solenoidal whole-space
velocity. Two integrations by parts give
`integral |P|^2 = integral tr((grad u)^2)^2` and
`integral |grad P|^2 <= 4 integral |grad u|^2 |grad^2 u|^2`.
These are spatial identities and estimates for actual fluid pressure,
without a prescribed pressure matrix or future-solution bound.

Consequently the difference `P_C=P_hat-P` obeys
`nu integral |grad P_C|^2 <= (33/56) integral D_Psi`, provided the
completed diffusion supplies its displayed physical Hessian lower bound.
The strict coefficient follows from a weighted square, not an assumption
that memory pressure has a favorable sign. The pressure identities and
this conditional diffusion adapter are Lean-certified; construction of
the evolving memory and the full matrix Hessian remain analytic.

Analytically, fixed low frequencies of `P_C` are bounded by the finite
positive memory mass, and high frequencies by this derivative payment.
This yields a full-horizon unweighted pressure-square allowance plus an
arbitrarily small multiple of the full diffusion. The soft excess pays
`a_b D_Psi`, so transferring the estimate to its varying active weight
is a separate open obligation. The joint strain/pressure memory reaction
also retains the pressure transport commutator: the lab verifies its
exact compensation under a constant-velocity shift. A sign change of
an isolated boost-dependent fragment is not a physical history obstruction.

`WholeSpacePressureLocalization` identifies the exact signed correction
for a varying spatial weight on actual canonical fluid pressure. For
`P=Hess p`, the full pressure flux is
`P grad(Delta p)-(1/2)grad|P|^2`. For a nonnegative smooth weight `a`
with all jets in L²,
the completed memory-pressure payment becomes

```text
nu integral a |grad P_C|^2
  <= (33/56) integral a D_Psi
     +(33/28)nu integral grad a.[P grad(Delta p)-(1/2)grad|P|^2].
```

Twelve declarations certify the weighted identities, the literal flux
formula and this conditional payment. Approximation extends the identity
analytically to the actual continuous soft-excess selector on a smooth
prefix with decaying memory jets and a threshold above the far-field
offset. Its signed flux still requires payment, together with the joint
pressure/strain reactions and transport commutator, over arbitrary histories.

The companion [cellular parent history](labs/cellular_parent_history.py)
provides a pressure-bearing stochastic example beyond the zero-pressure
triangular shear. A horizontal streamfunction in one Laplacian eigenshell
has a heat-decaying unforced NS evolution and drives an arbitrary smooth
vertical component independent of the vertical coordinate. Its remaining
parent reserve `A1 exp(-nu lambda t)/nu`, with `A1` the sum of streamfunction
amplitudes, pays every accumulated parent-shear segment without refilling
at seams. Stochastic characteristics bound the vertical gradient; an
explicit finite allowance also controls the retained horizontal memory
derivatives and hence the memory pressure. This analytically bounds the
completed envelope on every prescribed horizon for this periodic class.
The exact PDE reduction and coefficients are checked; the stochastic and
memory estimates are not new Lean theorems. Resolved-prefix diagnostics use
the actual varying selector and complete memory. The horizontal parents
decay autonomously, so the class does not establish a payment for mutually
regenerating arbitrary three-dimensional parents.

`CellularParentRenewal` now tests that restriction against genuine internal
feedback. Two transverse modes with vertical dependence feed an existing
cellular parent through the complete infinite NS coefficient equation.
Reversing one hidden cosine phase reverses the parent's energy transfer
while preserving the full initial energy. The receiving-pair rate includes
viscosity and the exact unit-torus normalization. The complete kinetic
balance still dissipates energy: the receiving gain is supplied internally.
The apparent force on the receiving plane wave is identified with the
existing pressure-corrected subgrid force, not an independently prescribed
fluid force. These source, energy and derivative-consumer statements are
Lean-certified; construction of their short-time history is not newly
formalized here.

The [reciprocal parent lab](labs/reciprocal_parent_history.py) retains every
generated output in its exact initial calculation. For its stated data,
the projected heat-style parent reserve initially increases despite zero
external forcing. Resolved short prefixes retain all velocity components,
all six memory entries, canonical pressure and the signed parent-transfer
ledger. This refutes autonomous decay of that projected reserve outside
the restricted cellular class. It does not refute a corrected full-datum
reserve or establish recurrent unbounded renewal. Paying the signed
pressure flux and joint reaction over arbitrary interacting histories
remains the continuation obligation.

`WholeSpacePressureAugmentation` supplies an alternative spatial payment
for a stronger sufficient observable. Add the square of the actual
canonical pressure Hessian to the completed joint observer:

```text
Phi=Psi+|P|^2,       D_Phi=D_Psi+2nu|grad P|^2,
nu a|grad P_C|^2 <= (33/56)a D_Phi.
```

This payment is pointwise for every nonnegative selector. Its integrated
consumer accepts any bounded measurable selector, including the continuous
soft-excess weight, with no localization flux or weight-derivative estimate.
The completed observer-Hessian lower bound is an explicit application
obligation. The literal square diffusion identity uses the constructed
whole-fluid pressure; it does not introduce an independently chosen matrix.
The additional initial mass is at most `integral |grad u0|^4`, and the
augmented soft-excess bound still implies the actual vorticity criterion.
Nineteen public definitions and theorems certify these spatial statements
and the conditional continuation adapter.

The stronger candidate has an additional signed pressure-production term.
Writing `K` for the pressure-Hessian observer and
`D=partial_t+u.grad-nu Delta`, the physical equation is

```text
D P = -K(u tensor grad p+grad p tensor u)
       +[u.grad,K](u tensor u)-2nu K(grad u (grad u)^T).
```

The complete extra production `2P:D P` remains in the history obligation.
The [pressure-square lab](labs/pressure_square_augmentation.py) checks this
equation against the full exact initial NS operator and retains every
Fourier output. Its equal-energy phase pair has opposite signed additional
production. This does not refute the candidate's integrated history bound,
and the new diffusion payment does not establish that bound. Time evolution,
memory construction and the full physical matrix Hessian remain analytic.

`WholeSpacePressureReceiver` pays the full spatial derivative of the added
canonical receiver `N=2aP`, including the derivative of its selector. For
`z=Phi/h`, `a=(1-b^2/z^2)_+` and active curvature `c=2b^2/z^3`, it proves

```text
partial_k N = 2a partial_k P + 2P c partial_k z       almost everywhere,
nu integral |grad N|^2 <=8nu integral a|grad P|^2+16 integral J,
J=nu h c|grad z|^2.
```

The weight has a globally Lipschitz extension. Its minimum at zero handles
the cutoff level without assuming that level set has measure zero. The
actual receiver is locally Lipschitz and belongs to `L²`; the derivative
integrability is concluded from the native diffusion payment. Ratio
regularity, `|P|²<=hz` and instantaneous integrability of `J` are explicit.
The ratio's Lipschitz modulus does not enter the payment, and there is no
division by the selector. Retaining the canonical pressure square supplies
`|P|²<=Phi` when the previous observable is nonnegative.

The module also constructs the actual `L²` Helmholtz pressure component of
the receiver divergence and proves

```text
nu ||grad q_N||_2^2 <=24nu integral a|grad P|^2+48 integral J.
```

Its sign agrees with `-Delta q_N=div div N`. The estimate is **unweighted**;
it does not pay the anisotropic memory-weighted pressure norm. Identification
with the weak Poisson potential uses the locally Lipschitz weak derivative
interpretation, which is analytic here; the Lean theorem constructs the
pressure component directly from the literal almost-everywhere divergence.
The weak/time PDE chain rule and the signed allowance for arbitrary parent
histories remain open. This is a further spatial payment for the stronger
sufficient observable, not a global reserve certificate.

`MemoryAgePressure` separates old memory from newly generated parent memory.
For a prescribed age `delta>0`, scalar incompressible diffusion gives the
analytic whole-space estimate

```text
||U(s,t)||_(L1->Linfinity) <=(sqrt(3)/pi^2)[nu(t-s)]^(-3/2).
```

Positivity, the original source-mass payment and composition then bound
`C_old=U(t-delta,t)C(t-delta)` by `L_delta I`, with
`L_delta=E0 sqrt(3)/(pi^2 (nu delta)^(3/2))`. For `t<delta`, old memory is
zero. The rest is the actual positive recent source integral; no account is
reset. The normalized periodic estimate has a separate explicit constant.
The propagator and age identification are analytic, not Lean-certified.

For `K=eta+L_delta`, `c=tr C_recent`, and any receiver pressure gradient `v`,
the module certifies the directional comparison

```text
tr(H) v.Hv <=3K^2|v|^2+K c|v|^2+(3K+c)v.C_recent v,
H=eta I+C_old+C_recent.
```

It retains turning, anisotropy and the isotropic trace term without a
common eigenframe. The simpler trace consequence is
`tr(H)v.Hv<=5K^2|v|^2+3c^2|v|^2`. Its literal spatial consumer uses the
constructed canonical receiver pressure, positivity, the displayed old
bound and an explicit integrable recent remainder. Combined with the
analytic entropy pairing, an already native-paid receiver admits a finite
datum-fixed old-memory allowance and a still unpaid recent-memory cost.
This does not identify the canonical component with the full joint effective
receiver or pay the complete signed pressure production and commutator.

The [age-splitting lab](labs/memory_age_pressure.py) also exhibits a measuring
defect exactly: projecting the gradient square of a smooth unforced shear
to the same Fourier band can make its auxiliary memory source negative.
The real stochastic memory remains positive. The scalar negative certificate
is Lean-checked; the Fourier identification is checked by exact arithmetic.
An age-split numerical prefix failing positivity is excluded from physical
payment evidence. Ordinary spectral compression needs an additional
positivity argument before it represents this memory reserve.

### Complete pressure-source evolution and a local viscous payment

`WholeSpacePressureProduction` differentiates the actual canonical pressure
source at every interior time of a smooth whole-space NS evolution. With
`B=grad u`, `s=tr(B²)`, `P=Hess p` and
`D=partial_t+u.grad-nu Delta`, the kernel-certified law is

```text
D s=-2tr(B³)-2tr(BP)-2nu sum_j tr((partial_j B)²),
D(s²)=-4s tr(B³)-4s tr(BP)-4nu s sum_j tr((partial_j B)²)
       -2nu|grad s|².
```

The pressure source is identified from the evolution's solenoidal velocity
and canonical pressure. The crossed viscous term can be positive, but its
absolute value is bounded pointwise and in the genuine spatial integral:

```text
|4nu s sum_j tr((partial_j B)²)|
  <=4nu|B|² sum_j|partial_j B|²,
```

for `nu>=0`. This is half the local strain-gradient density in the completed
diffusion lower bound, and the pointwise comparison retains any common
nonnegative selector. Identification of that full candidate matrix Hessian
is still an analytic application obligation.

The [exact checker](labs/pressure_source_production.py) retains all Fourier
outputs, including a resonant pair with crossed viscous productions
`+48/175` and `-48/175`, interacting parents, constant drift, and nonzero
external forcing at a tested state. It identifies the complete unweighted
pressure-square production with the source-square production. That integrated
time identification is analytic, not an additional Lean theorem here.
A variable weight adds a nonzero differentiated localization flux in these
fixtures. The selected canonical pressure square cannot be replaced by the
local source square without it. The cubic, pressure, flux and fresh-memory
history payments remain open.

### Selected pressure cotangent on actual evolving parents

`SelectedPressureCotangent` reconstructs the first variation of the
canonical pressure from both velocity parents. Its finite increment is
the actual pressure gradient of `u+c v`, with the linear cross interaction and
quadratic `c²` remainder retained. Along an actual whole-space NS
evolution, every pressure-Hessian entry has this time derivative with
the complete viscous right-hand side.

For the receiver `N=2aP`, let `V=-Pi_gradient div N`. Incompressibility
makes `(u.grad)v-(v.grad)u` solenoidal. The complete divergence-form
pressure work therefore equals the work of the local velocity cotangent

```text
ell=-2(grad u)^T V,
integral ell.v=-<div N, pressureVariation(u,v)>.
```

The identity is kernel-certified for compatible smooth velocity directions
and for the actual NS time derivative. The receiver is the constructed
negative Helmholtz projection, including its selector derivative. The
weak integration-by-parts identification with `integral 2aP:partial_t P`
remains a separate analytic obligation for the Lipschitz selector.

No bound on the future strain is needed for the kernel-certified spatial
comparison and its integrability:

```text
|ell|²/(1+|grad u|²)<=4|V|²,
nu integral |ell|²/(1+|grad u|²)<=192 Q_native,
Q_native=sum_k(2nu integral a|partial_k P|²+integral J_k).
```

The literal receiver consumer retains the existing positivity, Lipschitz,
pressure/ratio and selection-diffusion integrability hypotheses. This is
a component norm payment, not a bound on its nonlinear time work or on
the remaining joint strain/pressure/memory cotangents.

The [exact selected-pressure checker](labs/pressure_selected_cotangent.py)
retains all Fourier outputs on interacting 3D states and their complete
NS tangents. Replacing `chi=(-Delta)^-1 divdiv(aP)` by `a tr((grad u)²)`
gives nonzero erroneous work. Constant drift changes a fixed Eulerian
selected derivative, with exact compensation by transport. The selector's
own time derivative is kept separately from its pressure-variation leg.

### Complete joint receiver: local payments and signed work

The completed observable uses the full velocity gradient `B`, including
its antisymmetric part. Write `q=sqrt(sigma²+|P_hat|²)`, `Q=|B|²+q`,
`Phi=Psi(B,P_hat)+|P|²`, and `R_native=J+a D_Phi`. Uniform analytic
matrix estimates and kernel-certified scalar combinations give

```text
nu |grad(a Psi_B)|²/Q <=15000 R_native,
nu (q/Q) |grad(a Psi_Phat+2aP)|² <=3500 R_native.
```

Both spatial slots vary together. The second payment retains `q/Q`;
the existing unweighted canonical `2aP` estimate does not pay the full
pressure receiver. Matrix differentiation and weak receiver construction
are analytic application obligations, stated in the
[complete derivation](labs/README.md#complete-joint-receiver-payments-and-an-actual-parent-obstruction).

`JointReceiverDiffusion` also proves the signed divergence-form velocity
work on the actual whole-space NS tangent, with both `L²` receiver
divergences retained. It identifies the pressure derivative from that
evolution. The interpretation of those divergences as the completed
matrix observable remains an explicit weak-calculus obligation.

An analytic actual-state family shows why a uniform instantaneous payment
of the full projected receiver norm cannot replace its signed work:

```text
u_n=(n sin y, n^-2 sin(n x),0), C_0=0,
p_n=2 cos y cos(n x)/(n²+1).
```

For the test threshold `b=1`, the complete normalized velocity-cotangent
cost grows as `n^6`, while native diffusion grows as `n^4`. The full
nonlinear work has zero spatial mean at this state, and diffusion and the
capacity source make the initial excess mass decrease. Pressure, both
parents and actual positive memory generation are retained. These are
smooth divergence-free planar data embedded in three dimensions.

The threshold is not the route's above-initial-supremum choice. The result
refutes the specified uniform spatial norm comparison, not a finite
full-datum history allowance or arbitrary-data regularity. The asymptotic
argument is analytic; the exact checker verifies the canonical fields,
full tangents and phase parity. Optional independent quadratures are
spatial diagnostics, not time evolutions or continuum enclosures.

## Checked applications and semantic interfaces

### Signed viscous pressure source and a finite-initial-resource correction

`SignedViscousPressure` constructs the actual tensor rows of
`G=(grad u)(grad u)^T` and certifies their divergence and canonical source
pressure from all three derivative parents. An ordinary unweighted
projection and local Cauchy--Schwarz give

```text
||grad q_G||_2^2 <= integral |grad u|^2 sum_k |partial_k grad u|^2,
nu ||grad q_G||_2^2 <= (1/8) integral D_Phi.
```

The second statement retains the completed matrix diffusion lower bound
as an explicit analytic input. No weighted projection contraction is used.
The canonical pressure trace also certifies the flux matrix square
`|P+sI|^2=|P|^2+s^2`, with `s=tr((grad u)^2)`.

The analytic bilinear Hessian identity retains the moving-selector flux
in the canonical viscous pressure work. A candidate correction
`F_b+8(Phi-Phi_infinity)` supplies its unselected diffusion from one finite
initial resource. It pays the complete explicit viscous pressure term
while leaving at least one quarter of the total diffusion:

```text
R_b'+D_total/4 <= integral (a+8)R_NL - C_capacity.
```

Here `R_NL` is the FULL unforced strain, pressure and transported-memory
reaction, including its transport commutator; it is not bounded by this
result. The correction is nonnegative, dominates the earlier soft excess
and retains its actual whole-space continuation adapter in Lean. Its
analytic initial bound depends on the full datum rather than energy alone.
Neither the matrix/time application nor a uniform signed history allowance
is kernel-certified. The same spatial estimates hold at forced states,
where the generator has an additional force-production leg.

The [signed source checker](labs/signed_viscous_pressure.py) retains every
3D Fourier parent/output and a nonzero selector flux. Optional independent
quadratures use the actual soft selector and full initial PDE generator,
with an optional datum-fixed threshold above the initial envelope. They
do not construct a time history or a continuum enclosure. See the
[complete derivation](labs/README.md#signed-viscous-pressure-flux-and-a-reserve-financed-by-the-full-datum)
for the precise costs, finite initial deposit and remaining signed estimate.

### A paid pressure-impulse history on the actual fluid drift

`PressureImpulseHistory` uses an actual unforced whole-space `NSEvolution`
and a componentwise passive history `H` transported and diffused by that
velocity, with `H(0)=u_0`. The auxiliary structure contains its literal PDE
and smoothness, without an assumed energy estimate. For `I=H-u`, Lean proves

```text
(partial_t+u.grad-nu Delta)I=grad p,      I(0)=0,
spent(t)=||I(t)||_2^2+2nu integral_0^t ||grad I||_2^2
        =2 integral_0^t <I,grad p>,
0<=spent(t)<=4||u_0||_2^2.
```

The nonnegative reserve `4||u_0||_2^2-spent(t)` pays the signed work on
each later interval, retaining `H`, `I` and the original initial label.
Signed payments may decrease; positive variations are not controlled.
Construction of this auxiliary PDE history and its stochastic realization
are analytic, not kernel-certified existence results.

The analytic backward stochastic formula identifies the transported
memory `C` with covariance of the PRESSURE-COMPENSATED terminal velocity.
Covariance of the raw terminal velocity is different. The joint summary
retains the cross moment between the initial velocity and its pressure
impulse, as checked on full evolving 3D NS time jets. For forced flow the
compensation contains `grad p-f`; the force impulse cannot be erased even
when its instantaneous kinetic work vanishes.

This supplies a paid physical history channel, rather than a bound on
critical stretching. Its named geometric consumer is the response of a
changing pressure-Hessian receiver `N`: with `A=grad I`, the analytic identity
`P=(partial_t+u.grad-nu Delta)A+AB` retains the full adjoint response
`N B^T-(partial_t+u.grad+nu Delta)N` and its endpoints. Controlling that
response from the original full datum remains open. Neither a
Schrodinger-bridge optimizer nor the full nonlinear reserve is identified
with the paid impulse alone. See the
[history derivation and bounded tests](labs/README.md#pressure-compensated-history-a-paid-channel-and-its-geometric-consumer).

### Actual vorticity geometry with both retained parents

`RetainedParentCompletion` keeps the original fluid gradient
`B=B_H-A`, where `B_H=grad H` and `A=grad I`. Its literal whole-space
field reconstruction, actual-vorticity comparison and actual derivative-parent
source payment are kernel-certified. The companion analytic completion keeps
the original vorticity/strain branches evaluated at B, and uses

```text
R=|B_H|^2+|A|^2,      Q=R+sqrt(sigma^2+|P_hat|^2),
Psi_joint=1+sqrt((p0(B,P_hat)+192Q^2)^2+(c0(B)+192Q^2)^2),
Phi_joint=Psi_joint+|P|^2.
```

It controls the ACTUAL vorticity and retains sufficient mixed diffusion
to pay the same full derivative-parent viscous pressure source. The scalar
curvature certificates retain the physical matrix lower bounds as inputs;
the full matrix and evolving PDE identification remain analytic.

The actual parent equations are `D B_H=-B_H B`, `D A=P-AB`. Only the
radial completion's direct pressure injection is transferred at `A(0)=0`;
the vorticity geometry, pressure commutators and later impulse-pressure
work remain. This does not remove parent deformation or prove a signed
renewal allowance. Exact Fourier tests retain both signs of that deformation
and a favorable direct pressure contribution. See the
[joint derivation and tests](labs/README.md#retained-parent-completion-with-the-actual-vorticity-geometry).

### A paid covector-parent channel and its physical conversion

The retained gradients transport as covectors. `CovectorParentHistory`
certifies their literal whole-space gradient rates and applies the existing
inverse-frame cancellation to the original passive and pressure-impulse
rows, retaining the canonical pressure Hessian and every derivative.

The analytic inverse-flow coframe obeys `D N=-B^T N-NB`, `N(0)=I`.
For `Q=N^-1`, the normalized passive-parent gradient has negative-square
production and a finite payment from the original gradient datum. The
impulse gradient additionally retains the signed work `2tr(A Q P^T)`.
Construction of N, inverse differentiation and physical-time comparison
remain analytic; the weighted impulse work and ordinary-vorticity
conversion are not bounded by the certified algebra.

An analytic integration-by-parts transfer expresses the impulse-pressure
receiver through that same covariant derivative. Diffusion absorbs it,
leaving `nu^-1 integral tr(Q)|grad p|^2`. Exact evolving Fourier jets
retain the pressure and metric derivatives in this transfer. A finite
original-datum bound on the remaining weighted pressure-force history
is still required; it is not an assumed continuation resource.

Using the forward frame instead leaves an indefinite diffusion term.
A compact central swirl and a distant disjoint swirl give an analytic
unforced short-history counterexample to its proposed nonpositive
generator. Exact canonical-pressure and parent/frame time jets verify
the positive fourth-order coefficient; the correct inverse coframe has
a negative coefficient. This rejects only the forward-frame shortcut.
Neither a full-datum history allowance nor unforced regularity is refuted.
See the [covector derivation and tests](labs/README.md#covector-parent-history-and-pressure-generated-frame-diffusion).

### Joint reconstruction isolates the changing-metric pressure work

`JointCoframePressure` reconstructs the actual fluid gradient before
estimating the two parents separately. Its metric square retains their
signed cross moment. The literal canonical NS gradient production is
`-2tr(B Q P^T)-2nu F_B`, with the same complete covariant diffusion.

For solenoidal whole-space smooth L² fields, pressure-Hessian symmetry
and integration by parts give
`integral tr(B Q P^T)=-integral sum B_ik (partial_i Q_kj) (grad p)_j`.
The certified spatial class is a constant matrix plus a smooth L² matrix
correction; the scalar pressure need not be L². Every spatially constant
matrix cancels, including anisotropic ones. No evolving coframe
construction or physical-time allowance is assumed by this identity.

The companion exact test retains full unforced pressure, coframe and
cross-moment time jets. The integrated pressure work starts at zero but
has a strictly negative first derivative on genuine 3D data, while the
initial total production retains negative diffusion. A universally
dissipative pressure sign therefore fails, conditional on the analytic
short-prefix identification. A finite original-datum signed commutator
payment and conversion to physical vorticity remain open. See the
[joint derivation and complete tests](labs/README.md#joint-coframe-pressure-and-the-retained-cross-moment).

The companion `JointCoframeCompletion` certifies a nonnegative completion
`Z=B+A^T`. The actual canonical Hessian cancels from its rate, leaving
`D Z=-Z B+(A^T B-B^T A^T)`. Its full supplied-coframe production retains
that original impulse deformation and negative covariant diffusion.
The actual antisymmetric gradient is reconstructed jointly from B_H and Z.
Exact unforced time jets give a positive first derivative of the retained
source work. Thus cancelling the explicit pressure does not make the new
source dissipative. A coupled history payment and physical conversion
remain open; see the [completion test](labs/README.md#nonnegative-pressure-endpoint-completion).

### Stochastic velocity covectors reconstruct the actual fluid

`CovectorFluidBridge` certifies the nonlinear reconstruction in the
[Constantin--Iyer representation](https://arxiv.org/abs/math/0511067):
for a smooth velocity covector m, set u to its actual Helmholtz projection.
The complete covector RHS `D m=-(grad u)^T m` projects exactly to
`nsProjectedRhs`, and `curl m=curl u`. The gradient difference is retained;
it is not an independently selected force. The literal whole-space field
reconstruction and supplied-coframe rate algebra are kernel-certified.

Analytically, m starts at u_0 and is the expectation of the inverse-flow
pullback of that same datum. The same inverse-flow moment N and Q=N^-1
give `D(m^T Q m)=-2nu F_m`, where
`F_m=sum_j |partial_j m-(partial_j N)Qm|_Q^2`.
This yields a normalized channel paid by the original velocity energy.
The stochastic construction and physical-time comparison are not yet
kernel-certified. Nor does this identify a Schrodinger-bridge optimizer.

Ordinary vorticity additionally retains the curl of the connection
`(partial_j N)Qm`. Lean certifies its exact reconstruction and a pointwise
conversion exposing both metric coercivity and that extra curl. Exact
full unforced time jets show initial signed transport cancellation but
positive later connection work. A finite original-datum history bound
and control strong enough for continuation remain open. See the
[physical bridge and curl-conversion test](labs/README.md#actual-covector-reconstruction-and-the-retained-curl).

### Retaining the joint original parent pays a geometric source error

`CovectorJointParent` certifies the literal parent RHS
`g_t=nu Delta g-(u.grad)g+(g.grad)u`; that RHS is solenoidal when u and g
are solenoidal whole-space smooth L² fields. Analytically, the same stochastic flow
has `g=E[J u_0(A)]`, where J is the inverse of the inverse-flow frame F.
This original forward parent differs from the moment quotient `a=N^-1m`.
Complete unforced time jets show that a can acquire nonzero divergence
while g remains solenoidal. Neither auxiliary parent replaces fluid velocity.

For a normalized finite joint law, Lean proves
`V=E|v-Fa|^2=h-a.m`, `0<=V<=h`, and `g-a=E[J(v-Fa)]`,
when `Na=m`. Every receiver z satisfies
`|z.(g-a)|^2<=V(z^T M z)`, with `M=E[J J^T]`.
The frames and original terminal parents share each sample. Independently
recombining them changes the response and the reserve.

The concrete consumer is the complete covariant-gradient source
`N (partial_j B) a`. Its combined receiver is
`z=sum_j (partial_j B)^T r_j`. One variance pays its entire error:
`2 sum_j r_j.(partial_j B)a <= 2 sum_j r_j.(partial_j B)g+V+z^T M z`.
This finite transfer is kernel-certified. Under the continuous stochastic
identification, `D V=2nu F_m` and spatial `integral V<=||u_0||_2^2`.
The stochastic construction and time comparison remain analytic. The
retained parent work, receiver cost, other full gradient-production terms,
and a conversion strong enough for continuation are still open. See the
[joint parent derivation and full rate tests](labs/README.md#joint-original-parent-variance-and-the-geometric-source).

### The current-gradient receiver cancels; its history defect remains

`CovectorReceiverGeometry` identifies the previous source receiver with
literal whole-space smooth fields. At every current velocity,
`sum_j (partial_j B)^T partial_j u=grad(|B|^2/2)`. Its Helmholtz
projection and integrated work against any solenoidal parent vanish.
Thus the projected receiver and parent work depend only on
`E_j=r_j-partial_j u`. These are kernel-certified current-field statements;
they do not assert that the evolving defect stays zero.

Retaining the original passive parent H gives `Y=R-grad H`, where R has
columns r_j. Lean certifies `E=grad(H-u)+Y` on the actual fields and
the supplied full-rate cancellation
`D Y=-B^T Y-YB-B^T grad H+S`, with the original Hessian/connection
source S retained. The physical-time rate and its signed payment remain
analytic/open; removing the explicit pressure Hessian is not a bound.

Volume preservation identifies the joint forward moment as
`M=E[adj(F^T F)]`, rather than `adj(E[F^T F])`. Lean certifies that
finite joint identity and the algebraic rate of
`Gamma=M-adj(N)`. Analytically its full parabolic equation is
`D Gamma=B Gamma+Gamma B^T+2nu sum_k adj(partial_k N)`.
The signed source has no universal favorable matrix sign. Complete
unforced initial PDE jets and a compactly localized straining core
reject the shortcut `M<=adj(N)`, including the full receiver cost's
actual direction. Localization, stochastic construction and the
positive-time passage are analytic, not Lean-certified. No full-datum
history allowance or global-regularity claim is refuted. See the
[receiver, pressure-completion and area-memory tests](labs/README.md#actual-receiver-cancellation-and-signed-area-memory).

### A transported original-gradient tensor retains physical curl

`JointReceiverTensor` lifts both covariant indices on the same original
stochastic path. Write `alpha=X^-1`, `F=grad alpha`, `G=F^T F`, and
`C=E[G tensor G]`. The finite normalized joint law gives a positive
definite C and certifies

```text
A=E[F^T (grad u_0)(alpha) F],
vec(A)^T C^-1 vec(A)<=E|grad u_0(alpha)|_F^2.
```

Analytically, `D A=-B^T A-AB`, where `D=partial_t+u.grad-nu Delta`
and `B=grad u`. Its inverse joint metric cancels both strains, leaving
the complete nonnegative diffusion cost. This payment uses the original
gradient energy, with no allowance reset at history boundaries.
Differentiating the Constantin--Iyer velocity covector produces
`grad m=A+E[sum_a u_0,a(alpha) Hess(alpha_a)]`. The second tensor is
symmetric, so the physical curl is exactly A's antisymmetric part.
Lean certifies this actual smooth-field curl reconstruction with the
symmetry identification explicit, and proves the finite original-label
bound and supplied full production identity. Continuous stochastic
construction, differentiation and physical-time comparison remain
analytic, rather than consequences of finite samples.

The changing metric still needs a datum-fixed conversion controlling
physical vorticity over every admissible continuation. That is the
missing arbitrary-history estimate. A finite normalized payment alone
does not bound the ordinary gradient energy. The earlier completed
receiver Y retains its separate, generally nonzero internal source;
the source-free original tensor does not erase that source.

Independent averaging cannot replace C by `N tensor N`, with `N=E G`:
the parabolic product rule adds a signed cross-diffusion term. Exact
canonical unforced jets retain it and the joint area's covariance.
A force also adds curl absent from the original-data tensor, even when
its initial kinetic work is zero. The forced representation requires
the accumulated pulled-back source. See the
[joint tensor, original payment and curl tests](labs/README.md#joint-two-index-metric-and-original-gradient-payment).

### Physical curl needs only its actual direction's frame budget

`JointCurlGeometry` combines the retained joint metric's Cauchy bound
with its exact skew/area channel. For a normalized finite common law,
det F=1, `J=F^-1`, `M=E[J J^T]`, and `q_A=vec(A)^T C^-1 vec(A)`,
Lean certifies, for every direction z,

```text
(z.curl A)^2 <= 2 q_A z^T M z,
|curl A|^4 <= 2 q_A (curl A)^T M (curl A).
```

With the previously stated curvature symmetry and gradient projection
difference, this curl is the literal whole-space field's vorticity.
Thus a bound `omega^T M omega<=kappa |omega|^2` suffices for
`|omega|^2<=2kappa q_A`. It asks for the actual curl direction's cost,
not uniform coercivity in every tensor direction. Lean also proves
the conversion with kappa=1 when every retained J^T preserves that
curl, as in a common planar normal channel. A nonzero z-independent
periodic field is not a finite-energy whole-space field.

There is a positive analytic consumer with genuine stretching. In the
actual periodic triangular mixing class
`u=(a exp(-nu t) sin y,0,v)`, `v(0)=b sin x`, the stochastic bounds
give `|v_x|<=b exp(-nu t)` and
`|v_y|<=ab exp(-nu t)(1-exp(-nu t))/nu`, for a,b>=0 and nu>0.
Every original forward frame has the form

```text
J=[[1,beta,0],[0,1,0],[gamma,delta,1]],
|beta|<=r=a/nu,  |gamma|<=s=b/nu,  |delta|<=rs,
tr(JJ^T)<=kappa=3+r^2+s^2+r^2s^2.
```

The finite triangular conversion is kernel-certified. The stochastic
construction, pathwise comparison and integrated original-gradient
payment are analytic; together they give an all-time enstrophy allowance
`2kappa ||grad u_0||_2^2` for this periodic class. No new allowance is
assigned at a history boundary. The vertical component does not feed
back into the horizontal parent; reciprocally amplifying parents remain
the missing extension.

Volume preservation and coherence alone cannot pay the geometric
conversion. A single determinant-one frame has q_A=2 but curl square
4lambda^2. This is a kinematic obstruction, not a finite-energy NS
counterexample. Actual canonical unforced initial jets also allow
the directional geometry to increase from its initial value. The
complete evolution retains mixed derivatives of vorticity and M;
their signed payment over arbitrary histories is open. See the
[directional curl, mixing history and full cost-rate tests](labs/README.md#physical-curl-and-a-paid-triangular-parent-history).

### Reciprocal parents renew pressure; their full signed history remains

The [cyclic pressure-history lab](labs/cyclic_pressure_history.py) evolves
the feedback test `u_0=a(sin y,sin z,sin x)` with positive viscosity.
It retains all velocity components, generated Fourier outputs and the
original forward moment M, starting at the identity. At the fixed
symmetry centre, write

```text
B=[[0,alpha,beta],[beta,0,alpha],[alpha,beta,0]],
ell=alpha+beta,   omega=(beta-alpha)(1,1,1),
Pi=partial_x partial_y p,   mu=(1,1,1)^T M(1,1,1)/3.
```

The complete smooth equations are
`ell'=nu Delta ell-(alpha^2+beta^2)-2Pi` and
`mu'=nu Delta mu+2ell mu`. Thus the actual curl-direction cost is mu
when the curl is nonzero; mu is defined without dividing by curl at its
zeros. Pressure, spatial frame diffusion and the already accumulated
original moment cannot be discarded at a history boundary.

Exact symbolic and complete rational Fourier jets give
`Pi(0)=Pi'(0)=0` and `Pi''(0)=-4a^4/3`, at every positive viscosity.
Consequently `integral_0^tau -2Pi=(4/9)a^4 tau^3+o(tau^3)>0` on a
sufficiently short actual smooth interval. The local-existence/Taylor
passage is analytic, not kernel-certified and not a uniform time window.
This refutes a universal nonrenewing pressure sign. It does not refute
a finite allowance from the full original datum.

The optional dealiased prefixes record the signed pressure payment,
quadratic loss, viscous term, frame strain and frame diffusion at the
same time-integration stages. Full-product pressure is observed on an
enlarged grid; the discarded dynamical outputs have explicit signed
projection residues. A local negative stretching rate does not force
the original moment to decrease: diffusion can bring in deformation
generated elsewhere. These are numerical histories, not continuum
enclosures or arbitrary-data estimates. The remaining theorem is a
full-datum payment for the coupled spatial geometry over all compatible
continuations. One division-free sufficient target is a finite bound on
`integral omega^T Momega`: spatial Cauchy and the analytic original
payment give `||omega||_2^4<=2||grad u_0||_2^2 integral omega^T Momega`,
on either R3 or the torus. Its complete signed production remains
unpaid for arbitrary histories. See the
[pressure renewal and original-frame ledgers](labs/README.md#cyclic-pressure-renewal-and-the-original-frame-history).

### The original tensor splits; its physical compatibility retains pressure

`MettapediaNS.JointTensorSymmetry` identifies exactly what the retained
same-frame quadratic reserve contains. With `W=C^-1`,
`C=E[(F^T F) tensor (F^T F)]` and `M=E[J J^T]`, determinant-one frames give

```text
q_A=q_sym+(1/2) omega^T M^-1 omega,
F_A=F_sym+F_skew.
```

The first identity includes the literal physical curl consumer with its
existing projection and symmetric-curvature hypotheses. The full diffusion
and supplied source-free production also split when the retained spatial
connections preserve transpose. Those connections and every tensor
derivative remain explicit. Thus this quadratic norm has no cross payment
between the symmetric and skew channels. It does not exclude nonlinear
coupling through the velocity, pressure and their complete histories.

A distinct physical quantity is the compatibility defect `E=A-grad u`.
It is symmetric after actual curl identification and starts at zero. With
`D=partial_t+u.grad-nu Delta`, `B=grad u` and `P=Hess p`, its rate is

```text
D E=-B^T E-E B+P-B^T B,
D(vec(E)^T W vec(E))=2 vec(E)^T W vec(P-B^T B)-2nu F_E.
```

Lean certifies the finite defect algebra, complete supplied production,
and the canonical unforced NS gradient-rate bridge. Continuous stochastic
construction and differentiation are separate analytic obligations. No
bound on the signed source over arbitrary histories follows from the ledger.

The [exact symmetry and compatibility lab](labs/joint_tensor_symmetry.py)
rejects a nonpositive-matrix shortcut. For the actual periodic datum
`u_0=(a sin y,c sin z,b sin x)`, at `x*=(pi/2,pi/2,0)` and `z=(1,-1,0)`,
the complete canonical PDE jets give `z^T E_t(0)z=0` and
`z^T E_tt(0)z=4abc-2nu(a^2+b^2)`. At `a=b=c=1,nu=1/10`,
`z^T E(t,x*)z=(9/5)t^2+o(t^2)>0` on a sufficiently short smooth interval.
That time passage is analytic, not Lean-certified or uniform. It refutes
preservation of `E<=0`, not a full-datum history payment or global regularity.
The remaining estimate must pay the physical compatibility/geometry through
its coupled pressure and parents; neither normalization nor a fresh resource
at a composition boundary supplies that payment. See the
[full channel and source checks](labs/README.md#same-frame-tensor-channels-and-the-physical-compatibility-source).

### Complete pressure cotangent and a paid history with nonzero pressure

`MettapediaNS.JointPressureCotangent` retains all nine tensor coordinates
and all three spatial connections. For `e=vec(E)`, `W_j=-W K_j`,
`r_j=partial_j e-K_j e` and `Z=unflatten(W e)`, the exact receiver is

```text
(div Z)_i=sum_j (W r_j)_(i,j),
R(W)_il=sum_j W_(i,j),(l,j),
2 v.div Z <= nu F_E + nu^-1 v^T R(W)v,  nu>0.
```

Lean certifies the complete receiver identity, its agreement with the
existing diffusion cost, the positive induced pressure metric, and the
completed-square absorption. Taking `v=-grad p` and weakly integrating
by parts pays half the original `2nu F_E` diffusion. It leaves the literal
cost `Gamma=integral grad p^T R(W)grad p`. Weak integration and continuous
stochastic identification remain analytic. This is not an unweighted
Helmholtz contraction. Even for one frame, `W=H tensor H` gives
`R(W)=tr(H)H`, so volume preservation alone cannot remove its anisotropy.

There is a positive analytic consumer on the normalized period-2*pi torus:

```text
u=a exp(-2nu t)(sin x cos y,-cos x sin y,0),
p=(a^2/4)exp(-4nu t)(cos 2x+cos 2y),  a>=0, nu>0.
```

The full nonlinear advection is cancelled by this pressure, and the
remaining velocity evolves by heat. Its complete parent integral is
`D=a/(2nu)`, fixed by the original datum. Original stochastic frames
give `exp(-4D)I<=W<=exp(4D)I`, and
`mean(|grad p|^2)=a^4 exp(-8nu t)/4`. Together with the complete quadratic
parent source, these imply

```text
mean(q_E(T))+nu integral_0^T mean(F_E) <= K,
K=exp(2a/nu)[3a^4/(32nu^2)+(a^3/nu)(exp(a/nu)+2/3)].
```

The remaining allowance `R_TG(t)` is explicitly nonnegative and decreasing.
For every `s<=t`, the cost `mean(q_E(t))-mean(q_E(s))+nu integral_s^t F_E`
is at most `R_TG(s)-R_TG(t)`; its original labels and reserve are not reset
at seams. The original `q_A` payment and frame comparison also give the
physical bound `mean(|grad u|^2)<=2exp(4D)(a^2+K)`. These stochastic and
space-time inequalities are analytic; the lab checks their scalar
identities and the literal all-time unforced velocity and pressure.
This class has nonzero pressure but no reciprocally amplifying parent.
Obtaining a datum-fixed metric/source payment for arbitrary parents remains
open; assuming a bound on their unknown future strain would not resolve it.

Weighted pressure orthogonality also requires care. For the original metric,
`J_p=mean(vec(B)^T W vec(P))` starts at zero, but
`J_p'(0)=4 mean(S^2:P)`, with `S=(B+B^T)/2`. Complete canonical 3D jets give
`-391507472/10405395`; an asymmetric annular planar swirl gives the opposite
sign after smooth approximation. Thus neither ordinary pressure
orthogonality nor a universal favorable sign discards the weighted work.
This is a physical-gradient pressure test, distinct from the defect source
work above. The smooth passage is analytic, with no certified uniform
window, recurrence, singularity or whole-space lift. See the
[full cotangent and paid-history calculation](labs/README.md#joint-pressure-cotangent-and-a-complete-paid-history).

### Causal joint-source transfer and reciprocal pressure generation

`MettapediaNS.JointSourceHistory` keeps the combined source
`S_E=Hess p-B^T B` in the original joint metric. Its finite production
estimate retains the complete covariant diffusion and the pressure-parent
cross term in `S_E^T W S_E`. The scalar physical-time theorem states:

```text
q(0)=0,  q'+d<=2 sqrt(q)b,  q,b,d>=0
    => q(T)+integral_0^T d <= (integral_0^T b)^2.
```

For the compatibility defect, weak spatial integration and Cauchy--Schwarz
give `q=integral E:W E`, `d=2nu integral F_E` and
`b=sqrt(integral S_E:W S_E)`, analytically. The time comparison is
kernel-certified, including vanishing energies and all compatible intervals.
Writing `B_source(t)=integral_0^t b`, every interval keeps the square
increment `B_source(t)^2-B_source(s)^2`. A fresh source square would lose
the cross cost with prior history. A proved original-datum cap `L` would
give the nonnegative reserve `L^2-B_source(t)^2`; the cap is still open.

The [exact reciprocal-source lab](labs/joint_source_history.py) tests actual
unforced initial data `u0=(a sin y,b sin z,c sin x)`. Pressure starts at zero,
but `p_t(0)=-2abc cos x cos y cos z`. With all original moment and packet
jets retained, the defect's mean pressure work satisfies

```text
2mean(E:W Hess p)=(9/2)a^2 b^2 c^2 t^3+o(t^3).
```

This positive feedback vanishes when any parent is removed. The complete
fourth energy jet keeps the generated pressure, parent work, changing metric
and all diffusion. The causal pressure-history input square is sharp at its
first nonzero order, proportional to `t^4`; the earlier cotangent absorption
instead charges `t^3/nu` at that order. The causal comparison uses a weighted
Hessian source norm, so it is a different estimate, not a free reduction of
the derivative requirements.

The exact algebra checks and fixed-datum short-time analytic passage do not
prove a uniform turnover window, indefinite renewal or singularity. The
source-norm cap may overpay cancellations between different times; a weaker
signed correction remains possible. Both an original-datum history payment
and sufficient actual curl-direction geometry remain open. This comparison
does not identify an arbitrary-fluid Schrödinger-bridge optimizer, supply an
independent physical force, or assume a bound on unknown future strain.
See [the complete source and history tests](labs/README.md#causal-joint-source-history-and-reciprocal-pressure-generation).

### Directional cubic renewal and a signed physical continuation target

`MettapediaNS.JointCubicRenewal` observes the original gradient packet only
in the actual vorticity direction. Write `H=omega^T A omega`, retain
`E=A-grad u`, and let `h` solve passive advection--diffusion with original
label `h0=omega0^T grad(u0) omega0`. The dual rates of A and omega cancel
strain before estimating. Lean certifies the finite complete production:

```text
D H = -2nu sum_k [(partial_k omega)^T A(partial_k omega)
       +(partial_k omega)^T(partial_k A)omega
       +omega^T(partial_k A)(partial_k omega)].
chi=h-H,
omega^T grad(u) omega=h-chi-omega^T E omega.
```

The mixed diffusion is signed. Combining its covariance history with the
compatibility history cancels the original-packet derivatives; it retains
the actual directional source `omega^T(Hess p-B^T B)omega` and the complete
physical-gradient diffusion. Same-path transport of the cubic label is
also kernel-certified before averaging. The product of three averaged
fields does not preserve that label. Passive-scalar construction, the
continuous original stochastic identification and spatial mass conservation
remain analytic obligations, not new stochastic Lean theorems.

For actual whole-space smooth unforced evolutions, the module identifies
the continuous stretching mass and proves the exact order-one balance.
It states the following sufficient signed renewal estimate, for every
smooth prefix tau of a prescribed horizon T:

```text
-2 integral_0^tau integral(chi+omega^T E omega)
  <= (2-delta)nu integral_0^tau integral |grad omega|^2+K(u0,nu,T),
0<delta<=2.
```

The kernel theorem uses the literal order-two dissipation and the physical
stretching-mass difference for renewal. With delta=1 and the budget fixed
before all solution prefixes, it supplies the existing whole-space
continuation criterion. The equivalent curl/diffusion interpretation and
the realization by h, chi and E are analytic here. The budget itself is
OPEN: the identity rewrites the remaining crux, not a proof of its payment.
Unlike the source-norm benchmark, this formulation need not separately pay
the full weighted Hessian norm or a uniform metric comparison. It retains
the actual vorticity geometry and both signed histories jointly.

The [exact cubic-renewal lab](labs/cubic_parent_renewal.py) checks all
canonical NS outputs and mixed derivatives. Two different scales can have
zero initial signed cubic mass but either sign of covariance production
at every positive viscosity. This excludes a universal favorable covariance
sign or payment from that signed mass alone. The unsigned original label
mass remains finite for the stated smooth class and does not vanish merely
because signed mass cancels. A datum-paid bound on coupled renewal is not
refuted. Reciprocal-parent tests also retain the generated pressure and the
compatibility work. A zero-kinetic-work diagnostic force contributes an
explicit curl-source leg; it is not the imported blowup example or an
internally realized force. No uniform time window, indefinite renewal,
singularity or whole-space finite-energy lift follows from these tests.
The joined budget has paid analytic consumers. The established triangular
mixing class has the all-time allowance `a^2 b^2/(6nu^2)` and decreasing
reserve `a^2 b^2[4exp(-3nu t)-3exp(-4nu t)]/(6nu^2)`. For any mean-zero
periodic divergence-free monochromatic Beltrami field, the full heat-decaying NS evolution
has zero mean stretching and hence zero joined renewal allowance, despite
nonzero pressure and possible three-dimensional pointwise stretching.
The original-frame interpretation remains analytic. Neither class
supplies a bound for arbitrary mutually amplifying parents.
The complete original cubic label is also insufficient as the only initial
resource. Periodic triangular data `u0=(A sin y,0,A sin x)` have `h0=0`
pointwise for every A. At fixed positive viscosity, a linear parabolic
difference estimate at one turnover gives an enstrophy increase of at
least `A^2/8` for sufficiently large A. The half-dissipation renewal excess
is larger still. Thus no finite allowance depending only on this common
label, viscosity and a prescribed positive horizon covers these data.
Their full initial resources grow with A, and the full-datum mixing
allowance above pays them. This is an analytic periodic result; the lab
checks the exact limiting equations and integrals, not the convergence
proof. No full-datum reserve or regularity claim is refuted.
See [the full directional calculation](labs/README.md#directional-cubic-renewal-and-original-labels).

### Generated modes can return work to their original parents

The [returned-parent lab](labs/parent_return_history.py) tests complete
unforced histories starting with empty unobserved modes. An original parent
can receive positive nonlinear work later, after earlier transfers generated
those modes. Consequently a universal assertion that every return damps its
original parent is too strong. This does not refute a signed history payment.

For actual triangular data `u0=(A sin y,0,A sin x)`, `A>0`, put
`sigma=A t`, `kappa=nu/A`. A scalar parabolic contraction comparison with
`sin(x-sigma sin y)` proves that whenever `0<kappa<=1/1000`, the original
vertical sine mode has nonlinear kinetic work at least `A^3/96` on
`47/16<=sigma<=49/16`. Its integrated returned work is at least `A^2/768`.
The phase evolution changes the parent's sign; the returned work is paid by
energy previously stored in the generated modes. The original shear gives
an all-time absolute kinetic-work allowance `A^3/(6nu)`. This kinetic
allowance is distinct from the actual cubic stretching required for
continuation. The interval and its positive-viscosity passage are analytic;
the checker verifies rational margins and complete finite identities.

Three nonzero cyclic sine parents generate pressure and reciprocal
feedback. Complete canonical jets retain the first returned work and a
three-parent correction absent from the sum of the two-parent limits.
The generic returned-work third derivative has a positive correction
`(3/2)a^2 b^2 c^2`. It is not a time-interval or indefinite-renewal theorem.
Dealiased three-dimensional prefixes with a third parent `epsilon=1/20`
show positive returned work near the same phase interval, with spatial
and time refinement and retained pressure. These are numerical prefixes,
not continuum enclosures or certified all-time evolutions.

There is a paid analytic neighborhood with genuine reciprocal feedback.
The triangular reference's fourth derivatives are bounded from its original
integrated shear `|a|/nu` by explicit polynomials. A datum-fixed H3
smallness threshold on a solenoidal perturbation then absorbs its own
nonlinearity into viscosity, using the complete NS pressure orthogonality.
The resulting all-time H3 envelope gives a decreasing nonnegative reserve
paying actual cubic stretching on every compatible interval. The third
parent can be nonzero. This is a perturbative calibration, with a potentially
very small threshold; the numerical `epsilon=1/20` is not certified to
satisfy it. Scalar recurrence and reserve identities are checked exactly;
the continuous estimates are analytic, not new Lean declarations.

The physical distinction is between return from retained old storage and
independently supplied new work. Empty initial hidden modes do not eliminate
later returns. The arbitrary-data question is whether full original
resources can pay the derivative-level signed renewal when the mutually
affecting parents no longer remain in a controlled neighborhood. Neither
the finite kinetic-energy ledger nor these paid classes settles that
question. No internal realization or exclusion of the imported forced
blowup construction is established here.
See [the return interval, three-parent test and paid neighborhood](labs/README.md#returned-parent-work-and-a-paid-reciprocal-neighborhood).

### Complete reciprocal stretching histories and higher loops

The [paired-stretching lab](labs/paired_stretching_history.py) compares the
actual cubic stretching of a three-parent evolution with the sum of its
three complete two-parent evolutions. It includes all interference terms,
canonical pressure and generated modes. This observable differs from the
self-stretching of the velocity remainder after pair subtraction.

For original cyclic sine data, the first mixed time jet is negative even
though its original-parent kinetic-return correction is positive. An
independent generic radius calculation extends this depletion across
scales. The mean-zero profile version has first mixed third derivative
`-12 ||f'||_2^2 ||g'||_2^2 ||h'||_2^2` for data `(f(y),g(z),h(x)`.
This generalization uses Fourier phase and amplitude-degree balance; it
is analytic, with complete finite-profile checks, not a Lean PDE theorem.

The first complete viscous amplitude loop also stays favorable. For
`u0=alpha*(sin y,sin z,sin x)`, write `tau=nu*t`. Its sixth-degree mixed
stretching is `alpha^6/nu^3` times

```text
gamma6(tau) = (3/32) exp(-4tau) [1-2tau+(2tau^2-1)exp(-2tau)] <= 0.
```

`MettapediaNS.PairCycleHistory` certifies this explicit rate, its common
primitive, payment on every compatible interval, and the complete signed
enstrophy/dissipation balance. The identification with continuous NS
amplitude derivatives remains analytic. A single coefficient supplies no
bound on the full nonlinear remainder. The next, eighth-degree loop has
positive complete integrated stretching, so termwise favorable loop signs
cannot supply the missing payment. Each tested coefficient has a finite
original-amplitude reserve; convergence and payment of the full sequence
remain open.

The signed diffusion difference changes the comparison. The sixth-degree
enstrophy difference is positive at `tau=2`, despite nonpositive stretching
throughout that coefficient history. Lean certifies the scalar inequality.
A finite-time analytic solution-map expansion gives actual small-data
examples violating the stronger pairwise enstrophy ordering; that passage
is analytic here. Numerical full nonlinear histories at `nu=1/5` also
change the mixed stretching sign near `t=5.5`, with spatial/time refinement.
They are Galerkin evidence, not continuum sign enclosures.

The remaining target is a reserve for the complete signed renewal sequence,
retaining its pressure, geometry, diffusion and spent initial resources.
The original cubic label has zero mean for these cyclic data and their
pair limits. Thus the mixed joined chi/E renewal cost is precisely
`2 integral Delta G`; this is a physical calibration of the existing
continuation observable, rather than a kinetic-work surrogate.
The exact first loop and the finite coefficient reserves are calibrations
for that target. Neither gives the arbitrary-data continuation allowance
or a realization of the imported forced blowup construction.
See [the full viscous-loop calculation and comparison tests](labs/README.md#complete-pair-stretching-and-viscous-reciprocal-loops).

The [anisotropic history calculation](labs/anisotropic_pair_history.py)
extends the entire first mixed amplitude history to arbitrary positive
parent frequencies, with their cyclic ordering retained. For squared
frequencies `a,b,c>0`, its rate satisfies the quantitative bound

```text
gamma6(a,b,c,tau) <= -(abc/4) tau^3 exp[-2(a+b+c)tau] <= 0.
```

This is an all-time coefficient estimate, not just an initial-time jet.
The exact symbolic recurrence keeps canonical pressure and every generated
mode, and independent rational recurrences check literal curl stretching,
both energy ledgers and unequal-scale resonances.
`MettapediaNS.AnisotropicCycleHistory` certifies the scalar bound, payment
on every nonnegative interval, agreement with the unit-frequency formula,
and preservation under finite nonnegative spectral sums.

For mean-zero separated profiles `(f(y),g(z),h(x))`, Fourier phase balance
expresses this first mixed history as such a sum. Consequently its sign
persists for arbitrary smooth separated profiles; that physical
identification and the smooth limit are analytic, with an exact complete
multiharmonic fixture. Higher reciprocal orders can be positive, so the
result does not yet pay the full nonlinear history, even within this
family. See [the scale-uniform formula and its physical scope](labs/README.md#first-reciprocal-history-at-arbitrary-parent-scales).

There is also a complete analytic example of paid positive renewal.
The horizontal cellular field `exp(-nu*t)*(a sin y,b sin x)` has explicit
pressure and transports a vertical component initially
`c*(cos x+sigma cos y)`. For `sigma=+1`, `a,b>0` and `c!=0`, its full stretching
minus the three complete pair stretchings has derivative `abc^2/2` at
time zero. The actual cumulative difference is therefore positive on a
short interval. These unforced 2.5D flows are globally smooth and admit
an explicit decreasing reserve fixed by the original amplitudes and
viscosity. The opposite receiver phase reverses the initial mixed sign
while preserving initial energy and horizontal pressure.

This analytically refutes a zero-allowance comparison over arbitrary
parent geometries while exhibiting the finite payment that a repaired
history budget needs. The complete parent strain here decays autonomously;
renewal of that parent strain remains open. In the distinct three-axis
cyclic class, refined numerical tests of amplitudes `(1,1,5)` also give
positive cumulative mixed stretching. Those numerical signs have no
continuum enclosure. See [the exact cellular calculation, original
reserve and numerical refinements](labs/README.md#positive-mixed-renewal-with-a-finite-original-allowance).

The next [planar parent reserve](labs/README.md#a-strain-paying-reserve-for-interacting-planar-parents)
allows arbitrary smooth mean-zero horizontal two-dimensional NS data,
including nonlinear parent interactions and initial gradient growth.
Writing `Z=||omega||_2^2` and `Y=||grad omega||_2^2` on the normalized
`2*pi` torus, its explicit original-state reserve is

```text
r = (8/nu) sqrt(Y) exp(64 Z/nu^2),     -r' >= ||grad v||_infty.
V = ||grad theta||_2^2 (exp(2r)-1),   -V' >= 2 |G_theta|.
```

Here `theta` is an arbitrary advected vertical component, and the full
flow remains independent of the vertical coordinate. The continuum
identification and periodic Sobolev estimates are analytic.
`MettapediaNS.PlanarParentReserve` certifies the scalar derivative,
absorption, receiver composition and interval-payment inequalities with
their explicit hypotheses. The reserve is not an arbitrary 3D Lyapunov
function: the averaged equations of a general 3D flow introduce actual
Reynolds sources. Both signed source works remain in the formal
inequality, and exact complete Fourier checks exhibit an increasing
parent reserve under internal, unforced transfer. Paying those sources
together with the unresolved field is the remaining physical obligation.

The [full-energy parent reserve](labs/README.md#full-energy-bellman-payment-and-the-high-strain-remainder)
pays bounded strain observations even when hidden fluid repeatedly
feeds them. For the complete energy `E=||u||_2^2`, dissipation
`d=||grad u||_2^2` and an observation `q<=C sqrt(d)`, the finite-horizon
reserve is `R=C sqrt((H-t)E/(2nu))`. Its Bellman square completion gives
`R'+q<=0`. `MettapediaNS.FullEnergyParentReserve` proves the exact
whole-space NS kinetic rate and payment on every compatible subinterval,
using a fixed positive energy cushion at zero energy. No future bound on
the parent or its hidden suppliers is assumed. The spatial observer
identification is analytic: a Fourier selection of at most `M` modes has
`C=sqrt(M)`, even when its frequencies and geometry change with the history,
and heat smoothing at length `ell` on R3 has `C=(8pi)^(-3/4)ell^(-3/2)`.

This pays the low-strain part of the full vorticity equation; it does not
pay the high-strain remainder. The latter is retained in an explicit
weighted enstrophy inequality. Exact Fourier data show that the growth
of the observer constant with resolution is unavoidable in the stated
pointwise norm bound. Changing resolution adds its own reserve derivative.
An adaptive anisotropic hidden-energy correction also fails an exact
test because its evolving coefficients introduce positive quartic work.
Both observations guide the outstanding geometric high-strain estimate.

The [heat-gradient observation test](labs/README.md#heat-gradient-observations-and-physical-evolution-compatibility)
isolates another obligation in a heat/HJB lift: its observed velocity
must satisfy the actual fluid evolution, beyond matching the initial
velocity. An explicit positive heat profile and tight solenoidal frame
give zero initial observed velocity and a later nonzero shear with a
solenoidal force. Both composition conventions retain this obstruction.
An analytic family matches arbitrarily many initial velocity derivatives
before its source becomes visible. `MettapediaNS.HeatGradientObserver`
certifies the scalar heat/log-gradient calculation, the explicit fluid
residual and one delayed case. The group and spatial identifications
remain analytic. The unrestricted push-down implication fails; an
invariant physically compatible class of lifts remains a separate task.

The [physical covector HJB calculation](labs/README.md#a-physical-covector-hjb-equation-and-its-mean-action-payment)
uses the existing fluid reconstruction directly. On each smooth periodic
unforced prefix, `m=u-grad S` has the actual covector evolution when
`D S=|u|^2/2-p`. Its HJB source is `|m|^2/2-p`; the positive heat transform
retains that internal potential. The auxiliary control does not force the
fluid. With zero-mean pressure, `(mean S)'=||u||_2^2/2`, paid on every
compatible interval by `(H-t)||u(t)||_2^2/2`. This analytic identification
and payment survive interacting parents, with exact shear and full 3D-jet
checks. They control the signed spatial mean; the gradient/pressure work
and the sufficient physical stretching budget remain open.

The [HJB curvature-completion test](labs/README.md#hjb-curvature-completion-and-the-physical-curl-quotient)
then retains the tensor `K=A-grad m`. Its equation cancels the explicit
pressure Hessian but retains `sum_l m_l Hess(u_l)`. Adding its positive
joint-metric energy to the original tensor energy and a fixed multiple
of the mean-action reserve fails the signed renewal supersolution test
on actual viscous shears. Explicit Brownian-moment bounds give a
positive-viscosity interval counterexample, analytically with exact checks.
This symmetric curvature is invisible to the physical curl; its payment
is not required for curl reconstruction. The directional frame geometry
and arbitrary-history signed budget remain open.

The [rotational curl reserve](labs/README.md#a-rotational-curl-reserve-and-its-internal-source)
uses classical axisymmetric no-swirl estimates to pay a physical,
spatially changing direction. A bound c on `|u_r/r|`, fixed by the original
vorticity quotient, makes `Z(t)(exp(2c(H-t))-1)` pay absolute stretching
on every smooth prefix. The existing `PlanarParentReserve` theorem supplies
the scalar payment; the geometric PDE and continuation application are
analytic. Swirl restores the internal source `partial_z((u_theta/r)^2)`;
asymmetry and moving geometric choices have additional exact defects.
Even with swirl, pairing that source with the meridional streamfunction
is paid by the actual swirl kinetic energy, with signed transfer retained
across every seam. The continuation cost needs a higher derivative
pairing. The checker retains these distinctions and tests smooth
whole-space data. Payment for arbitrary interacting histories remains open.

The [joint rotational enstrophy calculation](labs/README.md#joint-rotational-enstrophy-and-the-remaining-directional-work)
then retains both vorticity channels. Their balances cancel the higher
swirl source exactly, leaving the meridional strain acting on the swirl
gradient. The remaining term is identified with the literal full
three-dimensional stretching, including its boundary flux. Two smooth
Schwartz data have identical energy, enstrophy, dissipation and zero source
pairings but opposite stretching; one has increasing enstrophy at positive
viscosity while its meridional stretching is negative. The complete signed
geometric history is still needed. The local density equation retains the
internal boundary flux, and spatial reserve weights have an explicit
compatibility defect. Weights depending on `r^3 partial_r chi` preserve
that cancellation, but their evolving parent cost remains unpaid. These
analytic identities and exact checks supply no arbitrary-data allowance
or new Lean continuation theorem.

The [generated-parent test](labs/README.md#generated-parents-and-an-initially-empty-geometric-reserve)
computes the full evolution of those compatible weights. A smooth
whole-space pure swirl has zero initial meridional parent and stretching,
but its actual pressure-corrected acceleration generates strictly positive
stretching production. Exact heat-resolvent integration and a uniform
local Taylor bound give a short positive-viscosity interval of enstrophy
growth and positive signed renewal excess. Consequently no nonnegative
reserve that starts at zero on these data can pay that cost, including
the tested bounded parent-weight family with arbitrary datum-dependent
parameters. A repaired reserve must charge the swirl's existing ability
to generate a parent before the parent is present. This finite-burst
obstruction does not refute a positive full-datum allowance or regularity.
The identities are symbolically checked; the interval proof is analytic.

The [source-funded forecast reserve](labs/README.md#a-source-funded-reserve-pays-the-first-generated-interval)
then pays that actual first burst. It combines the current parent with
the response to the current swirl source, using coefficients fixed from
the original datum and a sufficiently short horizon H. Its initial
allowance is `14gamma H^2/3`. The complete derivative retains the new
nonlocal and boundary-flux defects. `RotationalForecastReserve` certifies
the scalar derivative, strict polynomial margin and tolerance for five
errors; local weighted transport-diffusion estimates supply those errors
analytically for the physical calibration. Both earlier Gaussian phases
also admit a local payment. Reinitializing the reserve after each interval
would give fresh resources; no bound on repeated renewal or arbitrary
prescribed horizons is established.

The [circulation source reserve](labs/README.md#circulation-pays-source-histories-with-a-radial-weight)
provides a different payment on every available smooth axisymmetric
whole-space prefix. If `C4(0)=integral (r u_theta(0))^4 dx` is finite,
`C4/(3nu)` pays the complete history of `r^6 S^2` in the lifted measure.
With a smooth cutoff zero inside radius rho and one beyond 2rho, it pays
the filtered source and the full Hessian of its nonlocal response, with cost
`C4(0)/(3nu rho^6)`. Removing that radius weight restores signed radial
compression; shrinking rho also adds a positive payment defect. Exact
Gaussian tests separate decreasing circulation stock from growing
source-scale stock. These analytic estimates do not pay full stretching,
the complementary axis source, or the angular defects of general 3D flow.
For the full source norm, the actual weighted quartic equation identifies
a sufficient compression potential: `W>=1` and
`W_t+v.grad W+nu L5 W-6(u_r/r)W<=0`. Its logarithm has the quadratic HJB
Hamiltonian, with actual fluid coefficients held fixed. Bounding its
initial weighted cost from the original datum remains open; auxiliary
sampling drifts do not become forces on the fluid.
The same source payment and the actual scalar vorticity propagator also
bound accumulated `u_r/r` from all initial meridional vorticity and all
subsequent sources generated at r>=2rho. Both history components travel
under the full interacting velocity. The remaining component comes from
generation in r<=2rho and retains its nonlocal response. A finite,
datum-controlled exponential factor removes the paid radial history from
the conditional HJB weight without restarting its allowance.

The [physical-measure compression criterion](labs/README.md#physical-compression-weight-and-its-continuation-consumer)
now connects a uniformly funded weight to full gradient-energy continuation
for smooth axisymmetric whole-space data. In physical measure its condition
is `W>=1` and `W_t+v.grad W+nu Lminus W-8(u_r/r)W<=0`, with
`Lminus=partial_rr-partial_r/r+partial_zz` and a favorable, nonzero axis
boundary term. A bound on the initial weighted fourth-power swirl slope,
uniform over all available prefixes, pays the full source history. Analytic
propagator, maximum-principle and energy estimates then produce the bound
consumed by `hasNSEvolution_of_orderOne_bound`. The weight's initial funding
remains open; the physical implication is not yet a Lean theorem.
The associated sampling process has an absorbing radial coordinate and
continuing axial motion. Its axis trace must dominate stopped fourth
moments of stochastic axial deformation. Every smooth positive static
radius-only weight fails the pointwise criterion on the compressive
Gaussian calibration. Evolving weights and full-datum integrated allowances
are not refuted. The actual pressure curvature and lateral diffusion that
can sustain axial stretching remain in the next physical estimate.

The [axial deformation pressure test](labs/README.md#axial-deformation-retains-its-actual-pressure-suppliers)
derives the complete stochastic acceleration of the required deformation
moment, including its positive quadratic variation. Smooth unforced
whole-space Gaussian data realize an expanding state that defeats every
frozen positive quadratic metric squared on deformation and its rate.
Surrounding-fluid variations leave the initial axis velocity, strain and
diffusion trace fixed while changing their canonical pressure acceleration.
The same metric obstruction occurs in the source-free no-swirl class;
it does not refute a finite datum-dependent history allowance.
The existing energy-paid distant-pressure estimate supplies an explicit
whole-horizon factor for this new observable. Signed nearby-pressure work,
full viscous acceleration and stochastic quadratic variation remain in
the unpaid core cost. The symbolic checks pass; physical history and
stopping arguments are analytic, with no new Lean theorem claimed.
The stronger pathwise factorization `J^4<=exp(8M_H)J_core^4` removes the
already paid initial and outside-source parents without differentiating
them or factoring expectations. A pure-swirl calculation then produces
strictly positive residual axial deformation after this removal. It
refutes a zero-cost residual comparison, while leaving positive source
prefunding and its arbitrary-horizon renewal open.

The [residual parent transport calculation](labs/README.md#residual-source-funding-retains-parent-transport)
derives the residual's actual transport--elliptic commutator, including
the nonzero divergence of the five-dimensional lifted drift. A direct
source contribution separated from the observation by a fixed distance
has an original-energy bound. Together with the paid-parent factor, this
gives an explicit initial allowance for those terms of the residual
deformation metric. Nearby source work, transport, viscous acceleration
and quadratic variation remain in one signed history cost.
A compact smooth test pair has identical initial source, canonical
pressure, axis velocity, energy and scalar paid-parent bound, but opposite
signs of the next residual deformation coefficient. Thus the scalar
payment does not determine the transport of newly generated parents.
The equations and moment coefficients are symbolically checked; elliptic
identification and the interval conclusions remain analytic. This tests
a source-only closure, not a full-datum history allowance or regularity.

The [smooth-receiver history estimate](labs/README.md#smooth-receivers-and-the-complete-generated-parent-history)
pays the full residual's source and actual transport when paired with a
smooth axial receiver whose first two axial derivatives have prescribed
bounds, in the stated axisymmetric whole-space class. Integrating the heat
response over its history leaves a logarithmic source concentration,
paid by the actual full-energy law. Renormalizing
the receiver by r^2 retains the correct physical measure and axis flux.
The transport correction is then bounded using the full physical vorticity
and the already paid parent history, without assuming either is absent.
The source identification, duality and transport estimate remain
analytic, with exact symbolic checks. `MettapediaNS.LogSourceReserve`
certifies the scalar reserve along the actual whole-space `NSEvolution`,
including payment on every compatible subinterval and the initial
allowance. Its seven theorems and three definitions use only the
permitted foundational axioms; the spatial source comparison and
stochastic receiver identification are not formalized by that adapter.
For the actual deformation-weighted receiver, its derivative bounds remain
uncontrolled by the original datum; smooth averaged observations do not
give the uniform point-started moment required by the compression criterion.
An exact Fisher-information identity retains full diffusion and permits
a finite old-parent allowance for mass plus weighted Fisher information;
the signed generated-strain cost is still open.
The heat-referenced variant starts every normalized Gaussian receiver
with allowance two, uniformly in its width. It gives an explicit signed
cost whose uniform payment would control the point-started axis moment;
that payment and the further interior-weight construction remain open.
This is a partial physical bound, not an arbitrary-data continuation result.

The [pure-swirl return test](labs/README.md#positive-return-from-a-swirl-to-its-own-source)
excludes an unconditional nonpositive sign for generated nonlinear feedback.
An explicit smooth finite-energy whole-space datum starts with no meridional
velocity. Its actual unforced evolution generates strain whose contribution
to the quartic swirl balance becomes positive on a short interval, for every
fixed positive viscosity. Exact radial moments and an analytic localization
error bound establish the sign; the functional analysis and time evolution
are not Lean-certified. Arbitrarily slow axial variation retains a positive
return with a quadratic depletion factor. This does not establish growth of
the complete viscous norm or repeated renewal, and it does not directly
evaluate the deformation receiver's signed cost. The kinetic-energy-weighted
return has a favorable sign; an exact commutator isolates the additional
cost introduced by the quartic concentration weight. Controlling that cost
along the evolution, including diffusion, remains the target.

The [circulation-envelope entropy reserve](labs/README.md#an-actual-source-law-with-funded-action-and-entropy)
identifies a probability law transported by the actual lifted meridional
drift. Original circulation, source mass and kinetic energy pay its entire
drift action. Relative entropy to a heat Gaussian plus a remaining-energy
allowance is nonnegative and pays its relative Fisher information. This
includes interacting parents and sign-changing axisymmetric swirl through
a positive passive envelope, under the stated moment assumptions. The law
is an actual-flow stochastic observer, not an optimal Schrödinger bridge
or the law of three-dimensional fluid particles. The derivation is analytic.
A concentrated family has uniformly bounded entropy/action reserves but
unbounded integrated third-moment diffusion cost on actual short unforced
prefixes. Its cubic initial source moment grows at the required scale.
Thus a transfer to deformation moments must retain higher initial resources
and the signed work replenishing them. The [source-reference tests](labs/README.md#source-moments-and-the-axis-receiver)
also retain the stochastic moment correction and transverse diffusion;
neither a power of an averaged source nor its axis trace closes that transfer.

The [critical cubic-source clock](labs/README.md#a-critical-cubic-source-clock-and-its-internally-generated-rebound)
gives a separate continuation consumer in the axisymmetric whole-space
class. For the actual source stock `S=integral_R5 |u_theta/r|^3`, the
circulation maximum and physical energy pay `integral S`. A bound on
`integral S^2` gives the swirl `L8_t L4_x` criterion of
[Wang, Theorem 1.1](https://ejde.math.txstate.edu/Volumes/2015/250/wang.pdf).
Five-dimensional Sobolev interpolation identifies the nonnegative candidate
`R=(E S)^(6/5)` and its exact signed parent cost, retaining both kinetic and
source diffusion. R and the sufficient clock have invariant NS scaling.
The required original-datum bound on that signed cost is open. An explicit
localized pure swirl generates feedback that raises R above its initial
value on an actual short unforced interval at every fixed positive viscosity,
so this candidate is not automatically monotone. The interval proof uses
uniform local estimates after amplitude/time rescaling; exact identities,
localization constants and scaling pass symbolic checks. These results are
analytic, not new Lean theorems, and do not supply general 3D/periodic
continuation or refute a full-datum allowance for repeated renewal.

The [separate-channel test](labs/README.md#swirl-channel-transfer-spatial-composition-and-a-critical-source-moment)
retains the signed transfer from swirl kinetic energy to meridional motion.
Its global product with the cubic stock still fails automatic monotonicity:
a distant weak source changes the product's weighting of active feedback,
and a controlled actual interval retains the failure at positive viscosity.
The spatially additive critical moment `M=integral_R5 |u_theta/r|^(5/2)`
has a precise alternative signed diffusion budget sufficient for the
axisymmetric continuation clock. The earlier paid-parent history removes
all initial meridional parents and outside-created sources with one
original-horizon factor; signed renewal by the remaining parents is open.
An independent family of many initially concentrated swirl packets has
uniformly bounded source entropy/action allowances but unbounded physical `L8_t L4_x` swirl
norms on actual short intervals. Its initial critical moment records the
growing multiplicity. These are analytic arguments with exact algebraic
checks; they neither establish indefinite renewal nor rule out full-datum
regularity, and no new Lean certification is claimed.

The [axial-order history test](labs/README.md#axial-ordering-signed-parent-histories-and-its-dynamical-defect)
keeps the full interacting drift in a positive half-space propagator.
For reflection-symmetric flows, persistent axial ordering of the swirl
magnitude makes the generated-parent contribution to the critical moment
nonpositive, giving the conditional continuation allowance explicitly.
An actual smooth pure swirl shows that initial ordering need not persist:
internally generated pressure reverses a flat axial slope on a short
positive-viscosity interval. An exact signed decomposition identifies the
opposite-sign source/receiver histories left to pay, while retaining the
favorable terms. This refutes automatic persistence of that geometric
condition, not the possibility of signed compensation or regularity.
In fact, the same example retains negative net parent production on a
short interval while its axial ordering has already failed.
These physical statements are analytic with symbolic checks; the general
three-dimensional/periodic history estimate remains open.

The [critical parent-energy test](labs/README.md#critical-parent-exchange-and-the-initial-allowance-it-requires)
adds the actual meridional kinetic channel at the critical exponent.
Its complete identity has positive diffusion and explicitly retains the
pressure-weight and transport commutators; at exponent two it recovers
ordinary kinetic dissipation. A smooth localized pure swirl increases the
critical moment on actual unforced intervals at fixed positive viscosity.
Thus a dominating reserve that assigns no extra initial allowance to pure
swirl cannot be nonincreasing, even if it includes nonnegative energy of
subsequently generated parents. A fixed rescaled interval requires an
initial excess at least a fixed positive constant times A^(5/2) when the
datum's velocity is amplified by A.
This is a finite burst of the same amplitude order as the initial critical
moment, not an obstruction to a finite full-datum allowance or a claim of
indefinite renewal. The signed critical history budgets remain open.

The [funded history test](labs/README.md#a-funded-critical-history-test-with-bounded-coarse-resources)
also rules out a nonzero extra allowance based only on the displayed
energy, circulation and scalar entropy/action resources. Finitely many
separated copies of the critical burst are concentrated on one fixed
Gaussian background. Actual NS stability retains their positive critical
cost, while the coarse initial resources converge to the background's
values. The signed excess grows with the packet count even though its
ledger already includes the full initial critical moment. The original
paid-parent subtraction tends to zero on these short prefixes, so the
same obstruction reaches the signed core-history target.
Continuous state corrections using only those coarse resources also cannot
make the critical moment nonincreasing. These are analytic arguments with
exact scaling checks, not new Lean theorems. The initial critical moment
grows with packet count; an allowance depending on that or finer initial
geometry remains possible. The examples do not show indefinite renewal
from a fixed datum or disprove regularity.

A [critical caloric allowance](labs/README.md#a-critical-allowance-for-the-original-caloric-parent-history)
pays one complete prepared source/receiver history from the original datum:
heat-diffuse the initial swirl quotient, retain all parents generated by
its squared source, and reconstruct their pressure. Their absolute work
against that diffusing receiver is bounded over all positive times by
`C nu^(-2) M0^(9/5)`, where `M0=int_R5 |b0|^(5/2)`. Its remaining-work
integral is a nonnegative reserve, with a proved finite initial bound and
one original clock across compatible segments. The actual fluid's exact
Duhamel decomposition retains two unpaid terms: the changed receiver and
the changed source/full parent transport. A bound on their joint signed
work would close the existing core budget. The prepared allowance is an
analytic partial payment, not control of that nonlinear remainder.

The [complete caloric-parent strain bound](labs/README.md#paying-the-caloric-parent-against-the-actual-receiver)
removes the separate receiver defect using initial swirl energy and
enstrophy. Write `F=||b0||_2(R5)`, `G=||grad b0||_2(R5)` and
`d=||grad beta||_infinity`. Two time-integrated Fourier heat estimates give

```text
integral_0^infinity ||q1(t)||_infinity dt
  <= A_cal=F sqrt(G(d F+2G))/(6 pi^2 nu^2).
```

Here `F^2=pi E_swirl(0)` and `G^2=pi Z_swirl(0)`, with no factor 1/2 in
E. No smallness or future-flow norm is required for this prepared-parent
bound. Its integrating factor pays q1 against the actual changing receiver
on every available smooth prefix. The remaining signed budget contains
only qR: the strain generated by source deformation and full transport
of the generated parents. That budget is still open. The result and its
conditional axisymmetric continuation consequence are analytic, with exact
constant and scaling checks; they are not new Lean-certified PDE results
or an arbitrary-data three-dimensional regularity theorem.

The [relative parent balance](labs/README.md#a-relative-parent-balance-with-paid-supplied-terms)
retains the joint critical moment of the actual swirl and the residual
parent after that subtraction. Its prepared source, outside source and
transport of the prepared parent by the full actual velocity have finite
initial-data payments. The last uses physical kinetic energy paired with
weighted derivatives of the known heat history; no future velocity-gradient
bound is assumed. The complete residual exchange and transport are still
open. In particular, the residual parent does not inherit the full field's
quadratic kinetic cancellation: transport by the subtracted parents leaves
a cross pairing. The exact checker verifies a compatible Gaussian pair
where that pairing is nonzero, without asserting realization by the actual
history split. The new payments and conditional continuation bound remain
analytic, not Lean-certified.

The [prepared-transport estimate](labs/README.md#prepared-transport-and-the-complete-residual-parent)
pays the homogeneous commutator generated by the explicitly prepared
velocity, with a finite coefficient fixed by the original datum and
horizon. A second decomposition keeps ALL unprepared parents together,
including the initial meridional field. This restores their quadratic
self-transport cancellation; it does not give a critical-power sign.
The critical balance retains the changing spatial weight, both residual
commutators and the full diffusion. Its signed absorption estimate remains
open. These are analytic results in the smooth, decaying axisymmetric
whole-space class, with exact algebra checks and no new Lean declarations.

The [critical-parent transport test](labs/README.md#critical-parent-transport-and-nodal-costs)
keeps the complete signed defect. An explicit smooth unforced no-swirl
datum has positive critical production exceeding diffusion after amplitude
rescaling, although its quadratic kinetic cancellation holds. A second
regular datum shows that separately applying Young's inequality to the
weight-gradient term creates an infinite auxiliary cost at parent nodes.
The actual signed work remains finite; smoothing the weight does not give
a uniform bound for that separated cost. These analytic tests exclude
direct absorption and that particular split estimate, not a finite
full-datum history allowance. The continuation observation is swirl, so
growth of a parent norm alone must not be mistaken for dangerous renewal.
The full convex observer retains a positive repair: its weighted gradient
cost is at most three fifths of the complete diffusion. An exact form of
the signed defect keeps this regular observer intact, with its nonlocal
coefficients and time-integrated payment still open.

The [complete far-parent payment](labs/README.md#paying-the-complete-far-parent-flux-from-a-spatial-moment)
bounds an actual nonlinear contribution from the original fluid's energy
and second kinetic moment. The latter propagates by the unforced energy
identity, with no assumed future stretching bound. A Cartesian stress
identity retains both parent transport and the pressure-related correction;
moving its derivative onto a fixed far kernel, including the cutoff
derivative, gives a uniform original-data flux bound. The regular observer
then pays this part by a quarter of diffusion, a fixed linear coefficient
and an additive allowance. The explicitly prepared parent is also retained
in the weighted stocks. Nearby parent interactions and local swirl transport
remain in a signed sufficient history estimate. This is an analytic result
for the axisymmetric R3 track with the stated finite initial moment, not
a bound uniform in the kernel cutoff or arbitrary R3/T3 closure.

An [actual no-swirl reference](labs/README.md#an-actual-no-swirl-reference-and-swirl-seeded-parent-histories)
provides an alternative that does not charge for the reference's harmless
meridional motion. It starts from the same meridional datum and uses
established global no-swirl theory. All residual parents then start at
zero, with their actual swirl source and subsequent feedback retained.
Both reference transport operators have finite critical-norm coefficients;
the physical deviation's energy and spatial moment are paid from its
initial swirl resources. These sharpen the complete far-parent estimate
and vanish when the initial swirl vanishes. The reference coefficient is
a proved-finite functional of that known reference, not a closed formula
in initial seminorms or an assumed bound on the future target flow.
The exact stochastic representation keeps the actual drift and source
together. A sufficient signed budget for the remaining nearby generated
parents is still open. These new arguments are analytic, not Lean-certified.

The [first generated-parent return](labs/README.md#the-first-nonlinear-return-from-an-actual-swirl-seed)
has a favorable sign for an entire radial seed class. Starting from pure
swirl, the first nonlinear feedback into its generated meridional parent
is strictly negative in the canonical kinetic pairing. Every viscous term
is retained in comparison with the original caloric forecast; this gives
an actual short-time parent-energy comparison. The joint critical moment
also initially lies below its caloric forecast for these seeds. An exact
anisotropic family retains the negative parent return. However, the actual
second source jet already leaves radial symmetry, so this comparison cannot
be restarted or iterated without a new estimate. Its role is a concrete
geometric depletion test; it supplies no arbitrary-history allowance.
The identities have exact symbolic checks; the local-history passage is
analytic and no new Lean theorem is claimed.

A [heat-smoothed circulation entropy](labs/README.md#angular-history-and-a-heat-smoothed-circulation-entropy)
retains the geometry generated by this return. A critical angular contrast
can increase under literal diffusion, including at the initial time of
actual smooth pure-swirl flows. Its first generated angular departure is
nevertheless bounded by initial gradient resources and the depleted first
return. The alternative entropy uses a fixed heat-smoothed cylindrical
volume weight. Its complete diffusion is nonnegative, and its transport
and strain cancel except for a precisely weighted near-axis production.
The known no-swirl reference and complete far-parent contribution are
paid from original resources. A stated bound on the remaining near-parent
history implies the existing axisymmetric continuation criterion; that
bound remains open. These are analytic results with exact algebra checks,
not new Lean-certified PDE estimates or arbitrary R3/T3 closure.

The [cellular cycle construction](labs/README.md#arbitrarily-many-finite-cellular-pattern-cycles)
allows any prescribed finite number of approximate two-state, three-state,
or longer whole-pattern returns in an actual unforced periodic class.
The original datum varies with the number of returns and their accuracy.
The parent decays autonomously; its total strain clock and a receiver
reserve give finite original-data payments. A finite-horizon vorticity
bound excludes blowup for this class. The full parabolic construction,
phase coordinates and pattern-tracking estimate are analytic. Lean checks
the horizontal equations, pressure, clock, gradient reaction and explicit
reserve calculus. It also checks separately that an actual whole-space
evolution with positive interior gradient energy cannot return exactly
to its original full velocity. None of these statements excludes a
concentrating cascade with mutually replenishing parents.

The [reciprocal extension](labs/README.md#actual-three-dimensional-pattern-cycles-with-reciprocal-feedback)
now constructs actual global three-dimensional flows following those
finite cycles, with a nonzero internal transfer into the parent. A
Sobolev stability estimate controls the complete evolution from a small
but nonzero 3D perturbation of the original reference. The parent may
receive work; the hidden field pays its opposite, and a single original
reserve bounds all subsequent absolute replenishment. This proves an
analytic perturbative class, with potentially very small thresholds.
It does not require the parent to remain autonomous or reset its budget.
The full-cycle PDE construction remains analytic; the exact checker
retains canonical pressure and every generated initial output.

The [transfer reversal](labs/README.md#reversing-internal-transfer-along-an-actual-cyclic-history)
then identifies both directions of internal energy exchange along one
such actual history. A complete degree-eight Fourier residual estimate,
including viscosity, the evolving receiver and nonlinear feedback, proves
positive initial parent transfer and negative transfer later in the first
turn. The parent remains positive, so its nonlinear energy-exchange power
also reverses. This strengthens the initial-time phase comparison to an
analytic interval result. It requires small receiver and perturbation
amplitudes and does not assert that every turn repeats the reversal.

The [four-mode refeeding example](labs/README.md#parent-refeeding-with-a-paid-energy-exchange-loop)
realizes a positive--negative--positive sequence of parent power along
one actual unforced flow. The complete residual bounds retain all
nonlinear modes. The full kinetic energy strictly decreases between
the three observations, and a single original reserve pays the absolute
modal power over the entire history. Thus the repeated qualitative
transfer label does not imply a repeated full state or a replenished
budget. This analytic, small-perturbation example can be combined with
the prescribed finite pattern cycles; arbitrary-history control is open.

The [stretching comparison](labs/README.md#stretching-through-the-parent-refeeding-loop)
tests the continuation-relevant cubic production on that SAME history.
While the parent receives, returns, and again receives nonlinear energy,
the stretching excess over the original evolving reference has signs
negative, positive, positive. A complete H1 residual estimate and the
evolution of the generated vertical mean control the receiver corrections;
no hidden mean is supplied freely. With zero receiver amplitude these
are signs of total cubic production; with a nonzero receiver its own
production is retained in the reference. Neither positive production nor
positive parent power implies enstrophy growth after viscosity. This
analytic interval result shows that transfer direction alone cannot
decide geometric depletion. Its payment still uses a small H3 stability
neighborhood; arbitrary mutually amplifying histories remain open.

The [generated-mean controller](labs/README.md#bellman-control-of-the-actual-generated-mean)
now gives a closed-form Bellman upper bound for a physical part of that
stretching history. Its state keeps the generated mean and original
remaining clock. An adjoint weight pays both the mean already present
and its allowed future source; it also yields a complete interval budget
for the stretching excess in the controlled class. Exact composition
retains a cross-interval memory term that disappears under an incorrect
reset. Actual NS segments map into the scalar relaxation, whose maximizer
need not itself be a fluid. The analytic cost domination fits the existing
`Bounds.of_domination`, `Bounds.comp` and `Bounds.iterate` interface while
full endpoint velocities remain required for physical gluing. The source
allowance still relies on the proved small H3 neighborhood; that physical
restriction, not the Bellman algebra, is the arbitrary-data obstruction.

The [reference-stretching reserve](labs/README.md#reference-stretching-paid-without-perturbative-smallness)
removes that smallness restriction for ALL mixed cubic stretching terms
involving a known smooth reference U. The actual difference d=u-U retains
every generated mode. Its relative kinetic energy pays the source of a
negative-Sobolev observation, while viscosity pays the quadratic mixed
terms. A backward two-state reserve bounds the absolute mixed stretching
on every available smooth prefix, with no future target derivative bound.
For a matched periodic vertical mean, the initial allowance is a known
reference coefficient times the original relative kinetic energy.
Pure g(d) remains unpaid, including its generated parents; this is not an
arbitrary-data regularity theorem. `ReferenceStretchingReserve` certifies
nine scalar reserve and composition ingredients. The PDE identification,
negative-Sobolev estimate and absolutely-continuous norm calculus remain
analytic.

The [evolving-mean estimate](labs/README.md#the-evolving-planar-mean-has-a-finite-amplification-price)
instead retains M=average_z u from the actual periodic flow, including its
Reynolds source. Two-dimensional interpolation and a horizontal-mean
cancellation control all mean-containing stretching by a viscous share
plus a coefficient times total enstrophy. The coefficient's entire time
integral is bounded by a domain constant times initial kinetic energy
divided by nu squared. This yields an explicit exponential energy
compensation, without smallness or an independently known reference.
It is a multiplicative enstrophy estimate, not an absolute stretching
allowance independent of enstrophy. The mean-free self-stretching budget
remains open; a positive first nonlinear return on the actual refeeding
history shows it cannot be discarded. `GeneratedMeanEnstrophy` certifies
six scalar compensation ingredients. The anisotropic PDE estimate and
short-time sign argument remain analytic, and no whole-space vertical
average is asserted.

The [geometric cascade ledger](labs/README.md#a-finite-energy-finite-time-cascade-ledger-with-unbounded-stretching)
formally separates that remaining question from energy conservation.
It has summable positive energy costs and durations, a decreasing reserve
paying every stage, and unbounded accumulated vorticity scale. This is
exact sequence arithmetic; no NS realization is asserted.

| Module | Reused mathematics | Exact remaining boundary |
| --- | --- | --- |
| `MettapediaNS.CellularCycleReserve` | Explicit decaying cellular parent and pressure; finite advection clock, seam payment and turn-count bound; complete scalar gradient reaction; the existing planar receiver reserve pays absolute stretching under its stated energy-law hypotheses. | Passive parabolic existence, the maximum-principle identification, annular phase construction and arbitrary finite approximate-cycle theorem are analytic. No mutually replenishing parent estimate. |
| `MettapediaNS.WholeSpaceEnergyReturn` | The actual whole-space NS kinetic derivative and scalar monotonicity. Equal endpoint energy forces zero interior dissipation; positive interior gradient energy excludes an exact full-velocity return. | Smooth whole-space L2 evolutions, positive viscosity. It does not classify torus steady states or exclude approximate, observed or rescaled cycles. |
| `MettapediaNS.GeometricCascadeLedger` | Geometric series, a decreasing per-stage reserve, exact viscous-time scaling and unbounded stretching partial sums. | An abstract scaling sequence, with no field, pressure, geometric compatibility or NS evolution asserted. |
| `MettapediaNS.WholeSpaceBKM` | OpenAI's actual vorticity norm, norm-path continuity, and logarithmic gradient estimate. The adapter proves equality with the existing spatial essential supremum, including its extended value, and applies the estimate to the existing transported-velocity interface. | Euclidean smooth fields with actual L² jets; the physical-time vorticity budget and the required realization of the velocity remain obligations. A nonzero periodic lift is not a whole-space L² field. |
| `MettapediaNS.WholeSpaceViscousFlow` | OpenAI's smoothing operators, bounded regularized transport, global Lipschitz Picard theorem, time integrals and smooth-field algebra; the Laplacian and dissipation identity of `WholeSpaceViscousEnergy`. A bounded quadratic field conserving energy plus a bounded dissipative linear field has a global forward flow with nonincreasing norm (truncation by a ball retraction, which keeps the energy balance). For every smoothing operator `S` the regularized viscous term `ν S Δ S` is bounded on `L²` with `⟪u, ν S Δ S u⟫ = -ν ∑ᵢ ‖∂ᵢ S u‖²`, so the regularized Navier–Stokes equation has global forward `L²` solutions, and smooth regularized evolutions with all `L²` jets exist from every smooth solenoidal datum on every interval. The viscous term contributes `-2ν` times the smoothed dissipation to every integer-order energy production, so the upstream tame estimate gives `H³` and all-order bounds on the regularized Euler lifespan of the datum, uniform in the smoothing and the viscosity (`regularizedViscous_all_order`). On solenoidal fields `‖S Δ S A − Δ A‖ ≤ 6 ε M` with the upstream regularization error `ε` (`viscous_error`), and the regularized viscous evolutions are Cauchy in continuous `L²` as the smoothing is removed (`regularizedViscous_cauchy`). Along OpenAI's smooth limit the Laplacians converge with the second-order word paths, the regularized derivatives converge to `P(-(u·∇)u) + ν Δu`, and the limit satisfies the Navier–Stokes equations at every point with the constructed pressure: every smooth solenoidal field with all derivatives in `L²` starts a smooth Navier–Stokes evolution on `ℝ³`, for every `ν ≥ 0`, on the regularized Euler time of its `H³` energy (`exists_local_nsEvolution`). Two such evolutions separate in `L²` at most like `exp (K t)` with `K` a gradient bound (the viscous term only helps; `NSEvolution.l2_stability`), so evolutions with the same initial velocity agree (`NSEvolution.velocity_eq_of_initial`). | Local existence and uniqueness. Maximal lifespans and the continuation criteria are in the two rows below; nothing here bounds a solution beyond its local interval. |
| `MettapediaNS.WholeSpaceNSContinuation` | OpenAI's Helmholtz projection, derivative-word constraints, interval concatenation, strong-time lifting, variable-coefficient Gronwall estimate and `H³` transport estimate. The Laplacian of a solenoidal field is solenoidal, so the `L²` time derivative of every smooth evolution is `-P((u·∇)u) + ν Δu`, a function of its velocity alone, and its pressure is the canonical Helmholtz pressure (`NSEvolution.derivative_toLp_projected`, `NSEvolution.pressureForce_eq`). Evolutions restrict to shorter intervals, two evolutions that meet glue to one (`NSEvolution.concatenate`), and every evolution extends by the local existence time of its final velocity (`NSEvolution.exists_extension`). Data therefore have smooth evolutions on every finite interval or a finite maximal lifespan (`global_or_lifespan`), and the evolutions on shorter intervals agree (`NSLifespan.evolution_agrees`). The gradient supremum is a continuous path and its time integral controls the `H³` energy, the viscous term only helping (`NSEvolution.h3_energy_gradientIntegral`). The local existence time depends only on the `H³` energy, so a bounded gradient integral would give a uniform restart time and an evolution past a finite maximal time: at a finite maximal time the gradient integrals are unbounded, and so is the gradient on every final segment (`NSLifespan.gradientIntegral_unbounded`, `NSLifespan.gradient_unbounded_near_endpoint`). No rescaling is used, so the viscosity is never changed. | Whole-space `SmoothL2Field` data with all derivatives in `L²`, `ν ≥ 0`. This is continuation, not a bound: nothing here controls the gradient of any solution. |
| `MettapediaNS.WholeSpaceNSBlowup` | OpenAI's transport cancellation, pressure pairing, vorticity norms, whole-space logarithmic gradient estimate, logarithmic Gronwall argument and nonnegative improper integrals; the spatial essential-supremum identification of `MettapediaNS.WholeSpaceBKM`. The kinetic energy of every smooth evolution does not increase (`NSEvolution.l2_norm_le`), so the logarithmic estimate bounds the gradient integral by the vorticity integral (`NSEvolution.gradientIntegral_of_vorticity_bound`) and the vorticity integrals are unbounded at a finite maximal time (`NSLifespan.vorticityIntegral_unbounded`). The evolutions on shorter intervals define one smooth solution on the half-open maximal interval, with continuous jets (`NSLifespan.maximalField_eq_evolution`, `NSLifespan.maximalField_jet_continuous`), and the route's spatial essential-supremum integrand of its curl has infinite extended integral over that interval (`NSLifespan.spatialEssentialSupNorm_lintegral_eq_top`). Hence data have smooth evolutions on every finite interval or blow up in this sense at a finite time (`global_or_vorticity_blowup`), and bounds on the vorticity integrals on every finite horizon give global existence (`hasNSEvolution_of_vorticityIntegral_bound`). | The Beale–Kato–Majda criterion on `ℝ³` for the smooth `L²` class. The finite-horizon vorticity bound for arbitrary data is the open estimate; this module supplies none. |
| `MettapediaNS.WholeSpaceTimeSmooth` | OpenAI's strong-time lifting (a pointwise time derivative with continuous jets gives the `L²` derivative of every derivative word, and an `L²` derivative gives pointwise derivatives up to the endpoints), jet continuity of products with Sobolev-embedded coefficients, and the Helmholtz projection. The time-derivative relation is preserved by sums, linear maps, directional derivatives, the Leray projection and the Laplacian, and the advection field obeys the product rule (`TimeDeriv.advection`). The velocity of every smooth evolution has the pressure-free right-hand side as its time derivative, so by induction it has time derivatives of every order, each a path of smooth fields with continuous jets (`NSEvolution.isTimeSmooth`); so does the pressure force. | Time regularity of a given evolution; it bounds nothing. |
| `MettapediaNS.WholeSpaceJointSmooth` | The mean value inequality and Sobolev embedding. A path with a time derivative defines a function of space and time whose derivative within `ℝ³ × [0, T]`, at every point including the endpoints, is the spatial derivative plus the time derivative (`hasFDerivWithinAt_joint`). In coordinates this derivative is built from paths that are again smooth in time, and induction gives `C^∞` on `ℝ³ × [0, T]` (`contDiffOn_joint_infty`). The velocity and the pressure force of every smooth evolution are `C^∞` in space and time (`NSEvolution.velocity_contDiffOn`). | Smoothness of a given evolution on its interval. |
| `MettapediaNS.WholeSpacePressurePotential` | OpenAI's radial potential of smooth gradient fields. Time derivatives of gradient paths are gradients, since the gradient fields form a closed subspace. The radial potential has an explicit derivative within `ℝ³ × [0, T]`; its time part is paid uniformly along the radial segment by the mean value inequality. The scalar pressure of every smooth evolution is `C^∞` in space and time, with gradient the pressure force (`NSEvolution.scalarPressure_contDiffOn`, `NSEvolution.scalarPressure_gradient`). | Smoothness of a given evolution's pressure. |
| `MettapediaNS.WholeSpaceOfficialStatement` | The official whole-space statement (A) with zero force, `OfficialWholeSpaceProblem.WholeSpaceStatementA`, adapted from Formal Conjectures like the periodic target. Rapidly decaying data are smooth `L²` fields, since every derivative is bounded by a multiple of `(1 + |x|)⁻⁴` (`memLp_of_decay`). Evolutions on `[0, n + 1]` agree by uniqueness and glue into a velocity and a scalar pressure that are `C^∞` on `ℝ³ × [0, ∞)`, solve the equation with the one-sided time derivative at time zero (`global_navier_stokes`), and have kinetic energy at most that of the data. Global existence of the smooth evolutions therefore gives statement (A) (`wholeSpaceStatementA_of_global`), and so do finite-horizon bounds on the vorticity integrals (`wholeSpaceStatementA_of_vorticityIntegral_bound`). | Conditional. The finite-horizon vorticity bound for arbitrary data is the open estimate. |
| `MettapediaNS.WholeSpaceOrderEnergy` | OpenAI's derivative words, transport-commutator recursion, transport cancellation and pressure orthogonality (`eulerRhs_pairing`), the `L⁶` Sobolev inequality for smooth `L²` fields and `L⁴` interpolation; mathlib's Hölder inequality. The energy `Eₙ = Σ_{|w|=n} ‖∂_w u‖²` of the derivatives of order exactly `n` has, for the literal Navier–Stokes right-hand side, the exact production `-2 Σ ⟪[∂_w, u·∇]u, ∂_w u⟫ - 2ν Eₙ₊₁` (`orderProduction_navierStokesRhs`). The commutators of words of length two and three are expanded into three and seven advection terms (`transportCommutator_two`, `transportCommutator_three`), each paired by Hölder's inequality with exponents `4, 4, 2` in the order that keeps the estimate linear (`advection_bound_442`, `advection_bound_424`, `advection_bound_244`). With `‖f‖₄⁴ ≤ ‖f‖₂ ‖f‖₆³` and `‖f‖₆² ≤ 3S² Σᵢ ‖∂ᵢf‖₂²`, the squared `L⁴` norms of order `n` sum to at most `(9ⁿ · 27 S⁶ Eₙ Eₙ₊₁³)^(1/4)` (`quarticEnergy_pow_four_le`), and a fourth-power absorption gives, when `E₁ ≤ Z`, `production₂ ≤ -ν E₃ + M(ν, Z) E₂` and `production₃ ≤ -ν E₄ + (M₃(ν, Z) + G (1 + E₂)(1 + E₃)) E₃` with explicit constants (`orderProduction_two_le`, `orderProduction_three_le`). | Inequalities for one smooth solenoidal field; they bound no evolution by themselves. |
| `MettapediaNS.WholeSpaceEnstrophyContinuation` | OpenAI's variable-coefficient Grönwall estimate and interval integrals; the lifespans and restart argument of `MettapediaNS.WholeSpaceNSContinuation`. Along a smooth evolution with `ν > 0` whose gradient energy `E₁ = ‖∇u‖₂²` stays below `Z`, the energy does not increase, `E₂` grows at most like `exp(M t)` (`NSEvolution.orderEnergy_two_le`), `ν ∫ E₃` is bounded (`NSEvolution.dissipation_three_le`), `E₃` obeys Grönwall's inequality with a rate whose integral these two facts bound (`NSEvolution.orderEnergy_three_le`), and the `H³` energy is bounded on every finite horizon by an explicit constant (`NSEvolution.wordEnergy_three_le`). The local existence time depends only on the `H³` energy, so at a finite maximal time the gradient energies are unbounded (`NSLifespan.not_orderOne_bounded`, `NSLifespan.orderOne_unbounded`), which is Leray's criterion. Finite-horizon bounds on the gradient energy give global evolutions (`hasNSEvolution_of_orderOne_bound`) and the official statement (A) (`WholeSpaceOfficial.wholeSpaceStatementA_of_orderOne_bound`). | Conditional, with `ν > 0`. The target is subcritical: a finite-horizon bound on `‖∇u‖₂` for arbitrary data, the quantity the enstrophy identity controls. No such bound is proved. |
| `MettapediaNS.WholeSpaceBetchov` | OpenAI's integration by parts for smooth `L²` fields, advection product rule and solenoidal derivative words; the trace algebra and middle-eigenvalue inequality of `MiddleEigenvalueAlgebra`. For a smooth solenoidal field with all derivatives in `L²` and gradient `A a b = ∂_b u_a`, the square and cube traces are divergences of fluxes that are sums of products of two smooth `L²` fields, so `∫ tr(A²) = 0` and `∫ tr(A³) = 0` (`integral_trSq_eq_zero`, `integral_trCube_eq_zero`; Betchov's identity on `ℝ³`). The order-one production is `-2 ∫ Σ A_ji A_kj A_ki - 2ν E₂` (`orderProduction_one_eq`); with Betchov's identity it equals `-(8/3) ∫ tr(S³) - 2ν E₂`, and `-(4/3) tr(S³) ≤ 2 max(λ₁, 0) |S|²` gives production at most `2 K E₁` whenever `K ≥ 0` bounds the middle strain eigenvalue (`orderProduction_one_le`). Along evolutions the gradient energy is at most `E₁(0) exp(2 ∫ K)` (`NSEvolution.orderEnergy_one_le_of_middle`), so continuous majorants of the positive middle eigenvalue with bounded time integrals give global evolutions (`hasNSEvolution_of_middle_bound`) and the official statement (A) (`WholeSpaceOfficial.wholeSpaceStatementA_of_middle_bound`). | Conditional, with `ν > 0`: the same sheet-forming strain criterion as `MiddleEigenvalueCriterion` on the torus. The criterion is stated with continuous majorants of the middle eigenvalue on each closed interval. No bound on the middle eigenvalue is proved. |
| `MettapediaNS.WholeSpaceViscousEnergy` | OpenAI's derivative-word fields, whole-space integration by parts, and nonlinear H³ energy estimate. The constructed Laplacian is identified with mathlib's actual Laplacian; its production is exactly minus twice the derivative-word dissipation. The full unforced NS right-hand side therefore retains the same nonlinear bound with dissipation on the left. | These are spatial right-hand-side identities and estimates. A time-dependent solution must still supply its actual evolution and regularity, and the gradient/vorticity coefficient must be controlled. |
| `MettapediaNS.AlmostOrthogonality` | Direct semantic aliases of Alpöge–Buckmaster's C*-ring and Hilbert-space Cotlar–Stein theorems. Neither proof is copied or reimplemented. | Both adjoint cross-product bounds and the row/column majorant bounds must be established for the actual localized operators. |
| `MettapediaNS.QuadraticSingularIntegral` | Alpöge–Buckmaster's sharp-truncation, smooth-truncation, and principal-value `L^p` bounds. The adapter constructs the angular hypotheses for the explicit kernels `x_i*x_j / ‖x‖^5` (`i ≠ j`) and `(x_i² - x_j²) / ‖x‖^5`, using mathlib's orthogonal changes of variables and compactness. | Whole-space inputs: bounded compactly supported fields for the truncations, smooth compactly supported fields for the principal value, finite `p > 1`. The constants are independent of the truncation radii; the smooth version also permits every cutoff satisfying the stated support/range conditions. The modules below identify and assemble the actual whole-space strain on smooth compactly supported sources. Periodic transfer, weighted costs, and physical-time control remain separate obligations. |
| `MettapediaNS.WholeSpaceBiotSavart` | Alpöge–Buckmaster's proved `potential_theory_R3` and actual Newtonian Biot–Savart construction. Its velocity is smooth and in `L²`; for divergence-free vorticity, its divergence vanishes and its curl recovers that vorticity in both OpenAI's and the pancake route's APIs. The actual velocity-gradient entries are represented using the imported Newtonian gradient kernel on source derivatives. | Smooth compactly supported vorticity on `ℝ³`. The modules below supply the trace-free Hessian identification, derivative-free component bounds, full strain assembly, and all `L²` velocity jets for divergence-free inputs. General admissible data, physical-time evolution, and the signed budget remain separate obligations. |
| `MettapediaNS.NewtonianHessianPrincipalValue` | The upstream regularized Newtonian potential, integration by parts, convergence against test functions, and principal-value integrability. These identify the actual off-diagonal Newtonian Hessians and differences of diagonal Hessians with the upstream principal-value operators, including the factor `-3/(4π)`. The previously imported `L^p` estimates now bound those actual derivatives by the undifferentiated source norm. | Smooth compactly supported scalar sources on `ℝ³`, finite `p > 1`. Radial cancellation removes the local term for these trace-free components; no such cancellation is asserted for an individual diagonal entry. Full-strain assembly is supplied below. General-data/periodic transfer, weighted projector costs, and signed physical-time control remain open. |
| `MettapediaNS.WholeSpaceStrain` | The existing pancake `strainRateApply` is identified with mathlib's self-adjoint part of the actual Biot–Savart gradient. Its entries are explicit combinations of the imported principal-value operators: local isotropic terms cancel before estimation. All nine entries and the complete operator satisfy `L^p` bounds by the undifferentiated vorticity norm. Assembly uses OpenAI's multilinear coordinate estimate, mathlib's isometric currying, and its finite-sum `L^p` inequality. | Smooth compactly supported vorticity on `ℝ³`, finite `p > 1`; the constant is independent of the source. Actual `MemLp` is also proved. This supplies no `L^∞` endpoint, derivative-weighted projector estimate, general-data/periodic extension, or signed physical-time budget. |
| `MettapediaNS.WholeSpacePressure` | OpenAI's smooth Helmholtz pressure field, normalized radial scalar potential, and preservation of solenoidality by actual derivative words. The constructed pressure is an actual smooth scalar gradient, and the full viscous right-hand side is divergence-free for solenoidal input. The H³ production estimate no longer takes an independently supplied pressure or gradient-space hypothesis. | An actual `SmoothL2Field` input is required. The module constructs a spatial NS right-hand side, not a solution trajectory. No physical-time equation or budget is assumed to follow from the construction. |
| `MettapediaNS.WholeSpaceBiotSavartRegularity` | OpenAI's `smoothL2Field_of_curl_compact` applies directly to the smooth finite-energy Biot–Savart velocity constructed using Alpöge–Buckmaster. Every actual Fréchet derivative is in `L²`, and the closed solenoidal-space condition is proved. The existing spatial BKM estimate and viscous H³ production bound now apply with velocity jets and pressure both constructed from the source. | Smooth compactly supported divergence-free vorticity on `ℝ³`. Compact vorticity is not asserted to persist under viscous evolution. General-data extension, actual time evolution, weighted projector costs, and the signed physical-time bound remain open. The constant time path in the BKM notation represents one spatial slice only. |
| `MettapediaNS.ForcedPathEnergy` | OpenAI's smooth-field time differentiation and variable Grönwall estimate; the whole-space Betchov and order-two energy estimates. The force adds at most `2 √Eₙ(u) √Eₙ(f)` to the order-`n` production. A nonnegative continuous majorant `K` of the middle strain eigenvalue gives `1 + E₁(t) ≤ (1 + E₁(0)) exp ∫(2K + √E₁(f))`; a bound on `E₁` gives the analogous order-two estimate. Uniform integral bounds for `K` and uniform force bounds give energy bounds independent of shorter slab endpoints. | Actual forced smooth `L²` paths with all spatial jets continuous in time. The middle-eigenvalue integral remains a hypothesis. |
| `MettapediaNS.ForcedCandidatePancake`, `MettapediaNS.OpenAISolutionPancake` | OpenAI's compact smooth time fields turn each candidate's actual velocity, pressure and force into a `ForcedPath` on every compact slab starting at `1/2`. Smooth compact forcing has uniformly bounded order-one and order-two energies across time one. A uniform middle-eigenvalue integral would then bound `E₁` and `E₂`; the existing whole-space `H²` embedding and the candidate's kinetic-energy bound would bound speed, contradicting its blow-up (`no_uniform_middle_majorants`). The second module applies this theorem to the actual fields constructed by `NavierStokesR3.theorem_1_1` for every positive viscosity. | No family of nonnegative continuous middle-eigenvalue majorants on the slabs exhausting `[1/2, 1)` has uniformly bounded integrals. The theorem excludes budget derivations that also apply to smooth compactly supported forcing. It proves no unforced budget and does not identify a literal middle-eigenvalue essential-supremum integral. |
| `MettapediaNS.ForcedSignedBudget` | Integration by parts gives the actual gradient-energy force work `-2 ⟪u, Δf⟫`, bounded in absolute value by `6 √E₀(u) √E₂(f)`. The exact integrated energy balance retains signed nonlinear production, viscosity and force work separately. Bounded kinetic energy and smooth compact forcing give a finite force allowance independent of the shorter slab. The constructed candidate has unbounded gradient energy, so even signed nonlinear production minus full viscous dissipation has no uniform upper allowance (`no_uniform_signed_production_budget`). The theorem applies directly to `NavierStokesR3.theorem_1_1` for every positive viscosity. | Full-field statement on the slabs exhausting `[1/2, 1)`. The continuous production path is identified with `-2 ∫ cubicSelf(∇u)`. Its coefficient `c = 2ν` subtracts full dissipation and `c = ν` subtracts half. This module has no frequency projector and supplies no unforced budget. |
| `MettapediaNS.ForcedCandidateVorticity` | Alpöge–Buckmaster's Green representation, Newtonian derivative commutation, and gradient kernel; mathlib's Hölder inequality and local integrability of `‖z‖^(-α)`, `α < 3`. A smooth, compactly supported, divergence-free velocity is proved equal to the Biot–Savart velocity of its own curl. For `p > 3` and compact `K`, one constant gives `‖v(x)‖ ≤ C (∫ ‖curl v‖^p)^(1/p)` for all such velocities supported in `K`. Applied to every whole-space candidate of OpenAI's Theorem 1.1 (`CandidateProperties`), `∫ ‖curl u(t)‖^p` is unbounded for `0 < t < 1`, including the eighth moment. | The statement is proved for every candidate satisfying the problem statement's properties; `MettapediaNS.OpenAISolutionVorticity` applies it to the constructed solution. The candidates are forced. The theorem excludes bounds on these moments, finite up to the singular time, whose derivations also hold for smooth compactly supported forcing. It does not bound any unforced solution. |
| `MettapediaNS.OpenAISolutionVorticity` | OpenAI's `NavierStokesR3.theorem_1_1`, imported with its full construction (rebuilt here; its axiom audit reports only `propext`, `Classical.choice`, `Quot.sound`). | For every positive viscosity, the constructed forced solution has no global finite-energy competitor and an unbounded eighth vorticity moment before time one. This is a statement about forced solutions; it bounds no unforced solution. Importing the construction adds about 520 upstream modules to this target's first build. |
| `MettapediaNS.OpenAIPeriodicWiener` | OpenAI's periodic corollary (`NavierStokes.PeriodicPaper.periodic_corollary`), imported with its construction, and the Fourier inversion of smooth one-periodic fields from the periodic Fourier development. The velocity Wiener norm of the coefficients dominates the real field, so along every periodic candidate the velocity Wiener norm of the time slices is unbounded arbitrarily close to time one. | For the unforced problem, a bound on this norm along tame solutions gives the official periodic statement (`FourierCascadeContraction.periodicStatementB_of_velocityWienerBound`). The forced periodic candidates, whose force is smooth, violate the corresponding bound, so a derivation of that bound must use the absence of forcing. This bounds no unforced solution. Importing the periodic Fourier development adds its modules to this target's first build. |
| `MettapediaNS.OpenAIPulseSeeds` | OpenAI's reference pulse envelope (`NavierStokes.PrimaryPulseBounds.referenceP`) and its Gaussian bounds (`NavierStokes.GaussianEnvelope.reference_gaussian_bounds`). Each primary pulse starts from the seed `referenceP lam u L 0`, which lies between `exp(-u·maxSlope·L/8)` and `exp(-u·minSlope·L/8)`; the amplification from seed to midpoint is at least `exp(u·minSlope·L/8)`, and once the slot length exceeds a multiple of `log(1/Q)` the seed is at most `Q^N`. | The construction's slots have length of order `log²(1/Q)` in a band of scale `Q`, so the seeds it plants are smaller than every power of the band scale. The amplitude equation is linear: by uniqueness of linear solutions, the solution started from any seed `σ e₁` is `σ / P(0)` times the constructed pulse at every time of the slot (`seeded_eq_smul_fundamental`), hence at least `|σ| exp(u·minSlope·L/8)` times its size (`norm_seeded_ge`). A seed that is only polynomially small in the band scale is amplified super-polynomially beyond the constructed pulse. This is a statement about the forced construction; it bounds no unforced solution. |
| `MettapediaNS.SwirlBudget` | OpenAI's Navier–Stokes residual (`NavierStokesR3.ProblemStatement.navierStokesResidual`) and its operators; mathlib's product and chain rules. At every point where the velocity is twice differentiable in space and differentiable in time, the angular momentum density `Γ = x₀u₁ − x₁u₀` about the third axis satisfies `∂ₜΓ + (u·∇)Γ = ν(ΔΓ − 2ω₃) − (x₀∂₁p − x₁∂₀p) + (x₀f₁ − x₁f₀)`, with `f` the residual and `ω₃` the axial vorticity (`swirl_identity`). The angular derivative of a C¹ function is its derivative along the rotations about the axis, so its integral over every circle about the axis vanishes (`integral_angularDeriv_rot`, `integral_angularDerivative_rot`). Mathlib's second-derivative test gives a nonpositive second derivative at every local maximum (`deriv_deriv_nonpos_of_isLocalMax`, `secondDeriv_nonpos_of_isLocalMax`); for an axisymmetric flow the pressure's angular derivative vanishes and, at a critical point of the swirl off the axis, so does the axial vorticity (`axialVorticity_eq_zero_of_critical`), so at every such spatial local maximum `∂ₜΓ ≤ x₀f₁ − x₁f₀` (`deriv_swirl_le_torque_of_isLocalMax`). Maximizing `Γ − εt` over a compact region of space-time gives the maximum principle: for an axisymmetric flow whose force has nonpositive torque and whose swirl is nonpositive outside a compact set, the swirl never exceeds its initial maximum (`swirl_le_of_axisymmetric`). | The pressure drops out of the averaged swirl, and the force enters only through its torque. An axisymmetric unforced flow cannot increase its maximal swirl, so a collapse whose maximal swirl grows must break axisymmetry and draw that growth from the torque of its non-axisymmetric part; `MettapediaNS.AveragedSwirl` treats the averaged swirl of a flow with no symmetry. The identity is pointwise; it bounds no solution. |
| `MettapediaNS.AveragedSwirl` | The swirl identity and angular averaging of `MettapediaNS.SwirlBudget`; mathlib's parametric interval integrals, second-derivative test and compactness bounds. For a flow with no symmetry, integrate the swirl over the circles about the axis. At every spatial local maximum of that circle integral off the axis, `∂ₜ∮Γ ≤ −∮(u·∇)Γ + ∮(x₀f₁ − x₁f₀)` (`deriv_circleInt_swirl_le`). Along the circle the pressure's angular derivative integrates to zero; the Laplacian of the swirl integrates to a nonpositive number, since the second derivatives of the circle integral along the coordinate lines are nonpositive and the trace is invariant under the rotations (`integral_laplacian_nonpos`, `sum_rot_basis`); and the axial vorticity integrates to zero, because `x₀∂₀Γ + x₁∂₁Γ = r²ω₃ + ∂_θ(x₀u₀ + x₁u₁)` holds for every velocity (`fderiv_swirl_horiz`, `integral_axialVorticity_eq_zero`). Maximizing the tilted average over a compact region of space-time gives the swirl budget: if at every spatial maximum the averaged advection and torque are at most `g(t)` for a continuous `g ≥ 0`, the circle integral of the swirl never exceeds its initial maximum plus `∫₀ᵗ g` (`circleInt_swirl_le_budget`). The rotation-equivariant mean velocity `ū` commutes with the rotations (`meanVel_rot`), so at a maximum it carries no net swirl in (`integral_fderiv_meanVel_eq_zero`): only the fluctuation `u − ū` does (`deriv_circleInt_swirl_le_fluct`). The circle integral is differentiable and invariant under the rotations (`hasFDerivAt_circleInt`, `circleInt_rot`), so every point of a maximizing circle is a maximum (`isLocalMax_circleInt_rot`) and the torque at the peak is the fluctuation term `−∮(u′·∇)Γ′`, with `Γ′` the deviation of the swirl from its circle average (`deriv_circleInt_swirl_le_reynolds`). | The circle-averaged swirl can grow at its maxima only through the averaged advection of the swirl and the averaged torque, and its maximum can grow only by the time integral of these at the running maximum. For an axisymmetric flow the averaged advection vanishes at the maximum; in general it is the angular momentum that the non-axisymmetric part carries into the maximum. Hypotheses: a space-time `C²` velocity, a pressure `C¹` in space and a force continuous in space at the given time. It bounds no solution by itself. |
| `MettapediaNS.CirculationFlux` | The circle integrals, rotation-equivariant mean and Reynolds form of `MettapediaNS.AveragedSwirl`; mathlib's parametric interval integrals, fundamental theorem of calculus and `C¹` criterion. The circle integral of the swirl is the circulation around the circle, and it equals the flux of axial vorticity through the disk the circle bounds: `∮Γ = ∫₀¹ s r² (∮ ω₃ over the circle of radius s r) ds` (`circleInt_swirl_eq_flux`), because the radial derivative of the circulation is `s r² ∮ω₃` plus an angular derivative (`fderiv_swirl_ray`, `hasDerivAt_circleInt_ray`). The mean velocity is `C¹` (`hasFDerivAt_meanVel`, `contDiff_meanVel`) and its swirl is the averaged swirl (`swirlSlice_meanVel`). Since `(U·∇)U = ∇(|U|²/2) − U × ω`, the advection of the swirl is an angular derivative minus the swirl of the vortex force (`fderiv_swirl_self`), so around every circle `−∮(U·∇)Γ = ∮Γ(U × ω)`, with `Γ(U × ω) = r (U_z ω_r − U_r ω_z)` the rate at which `U` sweeps vortex lines across the circle (`circleInt_advection_eq_vortexForce`). At every spatial local maximum of the averaged swirl off the axis, `∂ₜ∮Γ ≤ ∮Γ(u × ω) + ∮(x₀f₁ − x₁f₀)` (`deriv_circleInt_swirl_le_vortexForce`) and, with `u′ = u − ū` and `ω′ = curl u′`, `∂ₜ∮Γ ≤ ∮Γ(u′ × ω′) + ∮(x₀f₁ − x₁f₀)` (`deriv_circleInt_swirl_le_eddyFlux`). | The largest axial vortex flux through a disk about the axis grows only as fast as the fluctuation velocity carries fluctuation vorticity across the disk's rim, plus the torque of the force; the axisymmetric part of the flow cannot raise it. Hypotheses as in `MettapediaNS.AveragedSwirl`. It bounds no solution by itself: the sign and size of the eddy vortex flux are the open dynamical question. |
| `MettapediaNS.HelicalPhaseSelection` | Integer phase counts for two parents and their conjugates. With angular indices `2k,2(k+1)` and common positive axial index one, a product with zero angular index and nonzero axial index has least possible order `2k+1` (`isLeast_order_adjacent`). The general witness specializes to orders three and seven for `(2,4)` and `(6,8)` respectively. | Finite arithmetic only. It proves neither that an allowed interaction coefficient is nonzero nor a statement about a PDE solution. The amplitude-derivative application and its restricted-family history estimates are analytic results in the symmetry-defect note, described in the labs README. |
| `MettapediaNS.HelicalHighModeFeedback` | Finite algebraic sign certificates: the circulation heat bracket is positive for real angular index at least five (`circulationHeatBracket_pos`), and the rational negative-pressure allowance is less than one for real angular index at least six (`pressureAllowanceRatio_lt_one`). | The heat-resolvent identities, full signed enstrophy interpretation, and short unforced evolution estimates remain analytic arguments in the symmetry-defect note. This module proves no PDE bound. |
| `MettapediaNS.HelicalParentMomentum` | Pressure cancellation in the tangential/axial scalar equations at a critical circulation circle (`hasDerivAt_momentum`), conservation of the squared modulus even under time-dependent rotation (`momentum_normSq_eq_initial`), and the Gram inequality controlling that momentum by the two velocity components (`momentum_normSq_le`). | Scalar ODE and algebra only. The cylindrical linearized Euler interpretation and the absence of a parent-history bound uniform in time and viscosity are analytic arguments in the symmetry-defect note. No nonlinear remainder or recurrent cascade is controlled. |
| `MettapediaNS.WholeSpacePressureRecovery` | OpenAI's instantaneous weak pressure identities, Fourier `H³` bound, Riesz Poisson identity, and harmonic-functional uniqueness identify the constructed Helmholtz pressure gradient with the double-Riesz pairing of the actual velocity tensor on every compact smooth scalar test. The required instantaneous equation is realized by an explicit affine tangent with the actual constructed viscous right-hand side. | Smooth solenoidal `SmoothL2Field` inputs on `ℝ³`. The tangent satisfies the equation at time one only; no solution on a time interval is asserted. The test identity is not a physical-time estimate. |
| `MettapediaNS.WholeSpacePressureFlux` | The constructed-pressure test identity discharges OpenAI's generic compact-flux identification theorem. Its complete cutoff-flux estimate, including the localized Sobolev term and heat-kernel commutator term, then bounds the actual scalar pressure flux. The `L³` membership and tensor `L¹` bound are supplied using upstream Sobolev estimates and mathlib integrability. | The flux identity permits every compact smooth cutoff. The quantitative application uses the upstream radial weight with `R ≥ 1`; its constant is independent of `R` but depends on the velocity slice's `L²` and `L³` norms. This is neither a uniform physical-time bound nor an estimate for arbitrary anisotropic pancake/projector weights. All-scale summation and the signed misalignment budget remain open. |

`MettapediaNS.RieszDoubleCommutator` applies OpenAI's heat-kernel
commutator twice and its Riesz self-adjointness once. The resulting signed
quadratic localization defect retains the squared difference of the
multiplier `φ²` before taking norms. For `0 ≤ φ ≤ 1` with Lipschitz bound
`L/R`, its kernel has majorant
`C max(2L,1)² |x-y|⁻³ min(|x-y|/R,1)²`.
This is bounded by `C max(2L,1)² R⁻¹` times the **existing upstream radial
kernel to the power `2/3`**. Mathlib's power change of exponent and Hölder
inequality therefore give actual section integrability for `L²` sources
and an `R^(-3/2)` pointwise bound. No radial integration theorem, Fourier
operator, or heat representation is reimplemented.

For Schwartz tests representing `f`, `φ² f`, and `φ⁴ f`, the checked defect is
`∫(φ² f) T(φ² f) - ∫(φ⁴ f) Tf`, where `T` is the actual upstream double
Riesz transform. Its norm is at most
`C max(2L,1)² R^(-3/2) ‖f‖₁ ‖f‖₂` with a source-independent constant.
The identity is bilinear and gives the usual real quadratic-form identity
on real tests. This differs from the single-commutator `L¹`-`L⁴` estimate;
the bounds have different source norms and are not pointwise comparable
without further assumptions. Matching this defect to the full signed NS
residual, extending beyond the test class, controlling moving projectors,
and paying the scale/time coefficients remain obligations.

`MettapediaNS.PressureLocalizationDifference` handles distinct source and
receiver fields. Write `χ = φ²` and `P(g,ψ) = ∫ g Tψ`. For actual Schwartz
tests `ψh = χψ` and `ψhh = χ²ψ`, it proves the exact decomposition

```text
P(χ²g,ψ) - P(g,χ²ψ)
  = [P(g,χ²ψ) - 2P(χg,χψ) + P(χ²g,ψ)]
      - 2[P(g,χ²ψ) - P(χg,χψ)].
```

The first bracket is the double commutator and is bounded by
`C₂(L,R) ‖g‖₁ ‖ψ‖₂`, with `C₂` proportional to `R^(-3/2)`.
The second is a first commutator, bounded using OpenAI's existing theorem
by `C₁(L,R) ‖g‖₁ ‖χψ‖₄`, with `C₁` proportional to `R^(-3/4)`.
The complete bound retains both terms. For `g = u_i u_j`, the localized
source is literally the tensor of `χu`, and the upstream finite-energy
tensor estimate gives `‖g‖₁ ≤ ∫|u|²`. No claim is made that `χu` is
divergence-free or that the first commutator vanishes.

`MettapediaNS.WholeSpaceUnforcedEnergy` supplies the initial-data resource
for this source on an actual unforced `ClassicalH3Solution`. It specializes
OpenAI's `difference_rate_le` with both transported field and transporting
velocity equal to `u`, and zero deformation operator. Its generic pressure
orthogonality theorem removes the pressure work; pressure-gradient `L²`
membership is derived from the equation. OpenAI's Grönwall theorem then gives
`∫|u(t)|² ≤ ∫|u₀|²` throughout the given lifespan. Thus the second pressure
difference is bounded by `C₂(L,R) ‖u₀‖₂² ‖ψ‖₂`, including a checked sum over
all nine tensor components. No energy inequality or later-time bound is
assumed in the solution class. The module neither constructs nor extends
the lifespan. The first commutator, the actual material pressure-Hessian
receiver tests, adaptive cutoff costs, periodic transfer, and the signed
all-scale/time budget remain obligations.

`MettapediaNS.WholeSpaceStretchingFlux` constructs the cubic flux and its
gradient projection from an actual `SmoothL2Field` velocity, using upstream
vorticity, field products, advection, and the genuine Helmholtz projection.
Writing `ω = curl u` and `s = (ω·∇)u`, the flux is `J_ja = -ω_j s_a`.
Projection acts on the spatial index `j`: each column is the complement of
the upstream solenoidal projection. The resulting field `F` and the receiver
`B_ab = ω_b Σ_j ω_j F_ja` have all actual `L²` jets by the imported field
algebra. Neither is an independently supplied estimate or field.

`MettapediaNS.PressureHessianReceiver` identifies the corresponding complete
spatial pressure work with canonical Riesz pairings of `u_i u_j` against
`∂a∂b(η B_ab)`. It uses the upstream compact integration-by-parts theorem
and the previously identified constructed Helmholtz pressure. Every index is
included. For a smooth compact cutoff, the differentiated test is exactly

```text
∂a∂b(η B) = η ∂a∂b B + (∂aη)(∂b B) + (∂bη)(∂a B) + B ∂a∂bη.
```

`MettapediaNS.PressureHessianLocalization` constructs the difference between
this actual test and `η ∂a∂b B` in the upstream Schwartz space. With
`η = φ⁴`, the full localization difference is **twice the first commutator
minus the second difference plus the cutoff-derivative pressure pairing**.
Both multiplier relations required by the earlier estimates are proved for
the constructed Hessian tests. The initial-energy estimate therefore applies
to the second difference with its actual Hessian-test `L²` norm; it does not
bound that norm, remove the first commutator, or pay the three derivative
remainder terms. These are whole-space spatial identities, not an evolution
theorem or an identification of the auxiliary-heat/periodic receiver. The
input-scale heat weights, moving geometry, signed physical-time budget, and
unconditional continuation remain open.

`MettapediaNS.GaussianHeatCovariance` identifies OpenAI's literal Gaussian
product defect `R_ij = Hτ(u_i u_j) - (Hτu)_i (Hτu)_j` with mathlib's
covariance bilinear form, for arbitrary ordinary whole-space `L²` velocities.
Its quadratic form is nonnegative. `GaussianHeatEnergy` applies OpenAI's
parameter-integral theorem to obtain the global `L²` contraction and mathlib's
convolution integral theorem to prove the exact identity

```text
∫ trace(Rτ) = ∫ |u|² - ∫ |Hτu|² ≤ ∫ |u|².
```

`GaussianHeatIncrement` uses mathlib's variance bound after subtraction of a
constant, OpenAI's actual `L²` translation increment, its Bochner realization,
and its widened-Gaussian quadratic majorant. For actual `SmoothL2Field`
velocities it proves

```text
∫ trace(Rτ) ≤ (2τ) 2^(3/2) ‖A.derivative.toLp‖².
```

This derivative norm is the `L²` norm of the actual Fréchet derivative with
its operator norm. No spatial supremum of that derivative is used. The
separate energy bound is composed with `WholeSpaceUnforcedEnergy` to bound
the stress trace by initial energy along every given unforced H³ lifespan,
uniformly in `τ > 0`. The Gaussian convention has generator `Δ/4`; physical
heat time `νσ` corresponds to `τ = 4νσ`. Although the translation theorem is
imported from `OrdinaryMollifier`, its statement is about ordinary translations;
the compact mollifier from that module is not substituted for the Gaussian.
`GaussianHeatPairing` identifies the full signed contraction with the
Gaussian expectation of a quadratic form on centered velocity. Consequently

```text
Rτ : M = E[⟨u - Hτu, M(u - Hτu)⟩],
Rτ : M = Rτ : sym(M),
|∫ Rτ : M| ≤ sup_x ‖M(x)‖ ∫ trace(Rτ).
```

The pointwise one-sided quadratic bound is also retained, including a
negative upper bound when applicable. There is no component-count factor.
`GaussianHeatWeakStress` constructs the weak action of `-P div Rτ` by
applying OpenAI's actual solenoidal projection to the receiver first. It
proves integrability and bounds this signed action using the energy or
heat-scale trace bounds above. Only the symmetric derivative contributes;
the actual projected receiver derivative remains an explicit cost. No
`L∞` boundedness of the Leray projection is asserted.

`GaussianHeatFourier` directly applies OpenAI's
`fourierIntegral_gaussian_real` and the existing MeTTapedia
`UnitTorusPeriodization.mFourierCoeff_periodize`. The result identifies the
periodized Gaussian's exact multiplier at **every** lattice frequency:
`exp(-π²τ|n|²)`. It also proves the literal Gaussian averaging identity for
plane waves, which are not whole-space `L²` functions. Neither Gaussian
Fourier analysis nor periodization is reimplemented.

`GaussianHeatTorus` identifies the literal whole-space Gaussian average of
a continuous periodic lift with convolution by that periodized kernel.
It then applies the existing integrable-convolution theorem and mathlib's
Fourier reconstruction to obtain the exact series for inputs with summable
Fourier coefficients. No whole-space `L²` assumption is imposed on a periodic
lift. The shared periodization proof now handles arbitrary invariant scalar
tests with integrable weighted kernels; its previous unit-character theorem
is a specialization, not a second unfolding proof. Periodization integrability
also uses the existing mass bound instead of requiring Schwartz regularity.

These results do not pay the evolving projected receiver derivative,
establish a physical-time dissipation bound in this interface, or identify
the full periodic/input-scale Gram work with the spatial stress action.
The existing canonical Fourier heat-source split, heat-commutator
energy/enstrophy bounds, and signed coefficient-adjoint/Duhamel
representation are retained, not reimplemented. Their migration to this
toolchain is a separate compatibility task.

A 21-file shared compatibility slice now passes selected-module builds on both
Lean 4.31.0 and Lean 4.34.0-rc2. It covers angular-curl continuity, radial
kernel moments and correlations, the exact Fourier triad, normalized
Schwartz-kernel decay, annular charts, dyadic rescaling, and frozen-frame
kernel transfer. It also covers buffered annular transfer, quadratic Fourier
support, the physical forcing-continuity lemma, and the physical Laplacian.
The two generalized periodization modules are also checked on both versions.
The compatibility adjustments concern elaboration and mathlib lemma names;
theorem statements are unchanged. This does not yet certify the
entire `ExchangedFluxHeatAdjoint` dependency chain on the newer toolchain.

`WholeSpaceBKM.h3_energyProduction_add_dissipation_le_spatialBKMIntegrand`
combines the first two applications: the actual viscous energy production
is controlled by the existing spatial BKM integrand and the actual higher
velocity norm. This does not establish integrability up to a singular time.

`NS.Lit.CZ.truncated_Lp_uniform`, `pvOp_Lp`, and
`smoothTruncate_Lp_uniform` in `Lit/CZ/CZCore/Homogeneous.lean` are now
checked imports and used by the quadratic-kernel applications above.
Their proofs cover general positive dimension; the current concrete
applications use dimension three. None of these estimates provides an
`L^∞` endpoint or the global signed time-integrated misalignment budget.

## Reuse policy

Before a new general-analysis proof, check mathlib, the existing MeTTapedia
development, and the relevant OpenAI and Alpöge–Buckmaster developments.
Prefer direct application, then a representation adapter or a generalization
of an existing proof. Record the exact missing hypothesis before undertaking
new mathematics. Toolchain differences are migration tasks, not a reason to
reprove an available theorem.

Ben's coherence/pancake mechanism remains the research target. Auxiliary
norms, functionals, and interfaces may be improved to use established theory.

## Reproducible Fourier calculations

The [exact Fourier interaction lab](labs/README.md) checks explicit
trigonometric data using the complete Leray-projected quadratic source and
rational arithmetic. It covers equal initial sources with opposite cubic
corrections to later production, mixed interactions escaping a generated
frequency chain, and a cyclic-shear cancellation that ends at the next
order. These are executable algebra checks, not Lean certificates or
physical-time budget estimates.

## Build

From the repository root, after setting up the shared project's dependencies:

```sh
cd lean/mettapedia
lake exe cache get
bash ../navier-stokes/scripts/prepare-upstreams.sh
lake build MettapediaNS Mettapedia.FluidDynamics.NavierStokes.Live
```

`MettapediaNS` includes `UpstreamAudit`, which reports the axioms of the
imported theorem surface and adapters listed above. The additional `Live`
target checks the broader fluid-dynamics integration. Individual
`MettapediaNS.*` modules can also be built by name from the same project. The
arbitrary-data dynamical budget and unconditional continuation theorem remain
separate mathematical obligations.

The Lean 4.36 preparation script checks the exact revisions of
`NavierStokesAndEuler`, `EulerBlowup`, `CKN` and `CIVAxisymmetric`.
It replays the corresponding `*-lean-4.36.patch` files in
[`patches/`](patches/) against clean pinned sources. Running it again
recognizes applied patches. It stops on conflicting changes.

Mathlib 4.36 defines `eLpNorm f p μ` to be infinite when `f` is not
almost everywhere strongly measurable. Three auxiliary inequalities in
the EulerBlowup Marcinkiewicz proof now take explicit measurability
hypotheses for the truncated function or the functions in the norm
comparison. The existing bounded compact support and operator hypotheses
supply this evidence in the interpolation argument. The weighted
interpolation estimate in `NavierStokes.R3.WeightedInterpolation`
similarly uses the measurability of the function being bounded.
Its `MemLp` and real norm corollary already assumes this hypothesis.

The shared [Navier–Stokes import](../mettapedia/Mettapedia/FluidDynamics/NavierStokes.lean)
exposes the equation and continuation modules with reusable estimates.
The [Live target](../mettapedia/Mettapedia/FluidDynamics/NavierStokes/Live.lean)
also imports the broader physical-time development. Check each target
separately when changing compilation environments.

### Previous Lean 4.34 verification

The selected target passed on Lean 4.34.0-rc2 with OpenAI's original source tree. EulerBlowup declares Lean 4.32.2 and mathlib 4.32.0;
the Cotlar–Stein dependency chain compiles unchanged on the newer toolchain.
The larger homogeneous-kernel dependency chain needs exactly five order-
lemma name updates in `Marcinkiewicz.lean` and `Homogeneous.lean`, recorded
in `patches/euler-blowup-lean-4.34.patch`. The potential-theory dependency
chain additionally needs one scoped elaboration setting around the existing
`Cm24.L2_6_III_Fc` proof in `Cm24/S2/Master.lean`, recorded in
`patches/euler-blowup-potential-lean-4.34.patch`. No statement or mathematical
argument was changed in this earlier replay. The upstream
files and their Apache-2.0 license remain in their original package.
This does not certify the entire EulerBlowup development.
Upstream and existing local sources emit deprecation/unused-variable
warnings; these are not proof failures.

The selected Armstrong--Vicol imports are pinned at
`CIVAxisymmetric` revision `9f539dc7bf7ddd414d3ef81df539e1bef229f681`
and `CKN` revision `381d658ead0f03a18361965cc0427ce3fa5844ab`.
Their Lean 4.34 compatibility changes are recorded in
`patches/civ-axisymmetric-lean-4.34.patch` and
`patches/ckn-lean-4.34.patch`. The earlier verification used both pinned packages.
The selected three-root closure contains 901 modules; 198 source files
carry compatibility changes. The upstream warning-as-error policy is
retained. Original copyright and Apache-2.0 notices are preserved, with
modification notices on the changed files.

This port includes fourteen generic helper contracts that explicitly
require measurability or containment of the integration domains. Their
concrete consumers derive those hypotheses from actual fields or Lp data;
the final selected physical endpoint statements are unchanged.
The sole changed data-valued definition, `l2ExtensionInput`, changes its
proof-field construction. The theorem
`CIVImportedEndpoint.l2ExtensionInput_operator_preserved` certifies that
its operator field is exactly the original supplied operator.

The shared `SpatialBKMIntegrand` source needs only a compatibility adjustment
to six continuity/measurability applications. Its mathematical statements
are unchanged; no new supremum construction is introduced.
The adjusted source also passes its original Lean 4.31.0 target. The
235-declaration integration audit reports only `propext`, `Classical.choice`,
and `Quot.sound`; there are no additional analytic axioms in those proofs.
