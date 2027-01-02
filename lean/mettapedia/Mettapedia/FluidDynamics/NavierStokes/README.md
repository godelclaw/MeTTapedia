# Navier–Stokes

The main MeTTapedia project includes the equation, continuation criteria,
explicit examples and estimates on harmonic functions and Fourier modes.
Global regularity for arbitrary smooth initial data remains unproved here.

Build from `lean/mettapedia` with the project's pinned Lean 4.36 toolchain.

```sh
lake build Mettapedia.FluidDynamics.NavierStokes
```

Use one import for the results and the proof map.

```lean
import Mettapedia.FluidDynamics.NavierStokes
```

For a smaller dependency set, import any of the modules below directly.

## Estimates

- [DiskHarnack](../../Analysis/DiskHarnack.lean) and
  [SparseDisk](../../Analysis/SparseDisk.lean) give a center estimate for a
  real harmonic function continuous on a closed disk of radius `r > 0` with
  boundary values at most `M`. On a slice satisfying `‖γ x - c‖ ≤ |x|` for
  `|x| < r`, suppose the set where `f (γ x) > a` has length at most `2rδ`,
  with `0 ≤ δ < 1`. Then `(1 - δ)(M - a) ≤ (1 + δ)(M - f c)`.
  An application to vorticity must establish the length bound.
- [SignedFrequencyOrbit](SignedFrequencyOrbit.lean) and
  [ShearTransportDefect](ShearTransportDefect.lean) compute the Fourier
  multiplier ratio for a shift from `(n, 0, 0)` to `(n, ±1, 0)`.
  For `n ≥ 2` the orbit size grows from 6 to 24 and the ratio is at most
  `1/4`. When the convection norm is at least `n/2` and the even correction
  is uniformly bounded, the larger of the two signed errors tends to infinity
  for any odd correction.
- [HelicalPhaseSelection](HelicalPhaseSelection.lean) shows that parents
  with angular indices `2k` and `2(k+1)` and axial index 1, together with
  their conjugates, first allow zero angular index and nonzero axial index at
  order `2k+1`. The interaction coefficient can still vanish.
- [HelicalParentMomentum](HelicalParentMomentum.lean) proves conservation of
  `|κb - mc|²` for two linear amplitude equations with common pressure and
  time-dependent rotation. [HelicalHighModeFeedback](HelicalHighModeFeedback.lean)
  proves positivity of the circulation heat bracket from mode 5 and a pressure
  allowance ratio below one from mode 6. These scalar estimates leave the
  nonlinear remainder to be controlled.

## Geometry, transport and time evolution

| Question | Results and scope |
| --- | --- |
| What does smoothing preserve? | [Compact integrals](CIVCompactIntegral.lean) permit differentiation in a parameter. The [transport commutator](CIVTransportCommutator.lean) retains weak divergence. [Weak compactness](CIVWeakCompactness.lean) supplies a common subsequence for countably many fields. |
| What constrains axial collapse? | [Analytic rigidity](AnalyticCoreObstruction.lean) excludes a nonzero analytic component vanishing on an open patch in a connected region. [Swirl source bounds](CIVSwirlSource.lean) and [meridional rigidity](CIVMeridionalRigidity.lean) give individual steps of a limiting argument. |
| Does initial matching suffice? | [Heat-gradient observations](HeatGradientObserver.lean) can match the initial value and first derivative of a shear while violating its evolution equation. [Corrected stretching](SignedReactionRenewal.lean) computes an initial maximum on the cosine cube. |
| What can a single coefficient tell us? | [Pair interactions](PairCycleHistory.lean) exhibit a nonpositive stretching difference and a positive enstrophy difference at time two in a scalar model. [Geometric stages](GeometricCascadeLedger.lean) show why finite energy and duration alone cannot control integrated stretching. |
| Where does feedback enter? | [Passive transport](PassiveParentBellman.lean) gives a pointwise square estimate. The [planar reserve](PlanarParentReserve.lean) retains signed source terms when the mean is coupled to fluctuations. |
| What does a memory tensor control? | [Entropy](ViscousMemoryEntropy.lean) bounds eigenvalue and orientation terms. [Normalization](ViscousMemoryNormalization.lean) gives an integrability estimate on infinite-volume domains. [Pressure pairing](ViscousMemoryPressure.lean) leaves a weighted receiver cost to bound. |

The compact integral proofs adapt work by Scott Armstrong and Vlad Vicol.
[CIVCompactIntegral](CIVCompactIntegral.lean) records the source revision
and retains the [Apache 2.0 license](CIVAxisymmetric-LICENSE).

## Equation and continuation

[NavierStokesEquationTarget](NavierStokesEquationTarget.lean) specifies the
whole-space equation. [NavierStokesWitnessConstruction](NavierStokesWitnessConstruction.lean)
includes the zero-data example. [NavierStokesBKMContinuationTarget](NavierStokesBKMContinuationTarget.lean)
and [NavierStokesUniformVorticityContinuationTarget](NavierStokesUniformVorticityContinuationTarget.lean)
state the continuation targets. An a priori vorticity bound for arbitrary
data is still needed.

[BenH1Break](BenH1Break.lean) tests the adjoint estimate in a normalized
Fourier shear model. The [manuscript](../../../../../papers/benxiv/goertzel_ns.pdf)
gives the wider mathematical context.
