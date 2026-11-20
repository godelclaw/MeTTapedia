# Probability Theory (Lean 4)

## The idea

Probability is the mathematics of *reasoning under uncertainty* — and a recurring
discovery is that you do not have to *postulate* the rules of probability; you can
**derive** them from much weaker, more obviously-reasonable assumptions about how a
rational agent should weigh evidence. That derivational spirit is what unifies this
directory.

A few threads, each with a one-line "why":

- **Where do the sum and product rules come from?** *Cox's theorem* answers this:
  if degrees of belief are real numbers and you accept a couple of consistency
  axioms (e.g. the plausibility of `A and B` depends only on the plausibility of `A`
  and of `B`-given-`A`), then — up to rescaling — your beliefs *must* obey ordinary
  probability. The *Knuth–Skilling* program pushes the same idea further: it shows
  that the rules of inference fall out of the structure of an ordered lattice of
  statements, so probability is the unique consistent way to put numbers on a
  distributive lattice. (This is the flagship development — see `Hypercube/` below.)
- **What if you can't commit to a single probability?** Real agents often only know
  that a probability lies *between* bounds. *Imprecise probability* and *belief
  functions* (Dempster–Shafer) formalize reasoning with whole *sets* of allowed
  distributions (credal sets) instead of one.
- **How do you reason about many interacting variables?** *Bayesian networks*
  encode conditional independence as a graph, so you can read off "X tells you
  nothing new about Z once you know Y" (*d-separation*) and compute efficiently.
- **What about probabilities over probabilities, or non-commutative randomness?**
  *Higher-order probability* treats the probability itself as uncertain; *free* and
  *quantum* probability replace ordinary (commuting) random variables with
  operator-algebra analogues.
- **How does all of this connect to the standard measure-theoretic foundation, and
  to category theory?** The *measure bridge* and *Markov-category / optimal-transport*
  views tie the elementary derivations back to Mathlib's measure theory and to the
  categorical (`Kleisli`-of-a-monad) picture of probabilistic maps.

The payoff of doing this in Lean is that "probability is forced, not chosen" stops
being a slogan and becomes a checked theorem.

## Topics

| Area | Where | What it formalizes |
|------|-------|--------------------|
| Cox's theorem | `Cox/`, `Cox.lean` | derivation of the product/sum rules from consistency axioms; includes a discontinuous counterexample showing where the regularity hypotheses bite |
| Knuth–Skilling foundations | `Hypercube/KnuthSkilling/` (under the hypercube; see `Hypercube/README.md`) | inference as the unique consistent valuation on an ordered lattice — the flagship lane |
| Probability "hypercube" | `Hypercube/` (23) | the axis space of inference: commutativity, distributivity, precision, ordering, additivity — **has its own [README](Hypercube/README.md)** |
| Bayesian networks | `BayesianNetworks/` (30) | local Markov property, d-separation, inference |
| Imprecise probability / belief functions | `ImpreciseProbability/` (7), `BeliefFunctions/` (1), `ImpreciseProbability.lean`, `BeliefFunctions.lean` | credal sets, Dempster–Shafer belief functions |
| Higher-order probability | `HigherOrderProbability/` (6) | probabilities over probabilities — **has its own [README](HigherOrderProbability/README.md)** |
| Free / quantum probability | `FreeProbability/` (2), `QuantumProbability/` (1), `QuantumProbability.lean` | non-commutative probability |
| Optimal transport / Markov category | `OptimalTransport/` (1), `MarkovCategory/` (1) | transport and categorical views of probabilistic maps |
| Log-concave fluctuations | `LogConcave.lean` | interval Brascamp–Lieb, exact Schur marginalization, finite-box induction, and dimension-independent variance bounds on products of Euclidean balls |
| Complex Gaussian matrix integrals | `GaussianMatrixIntegral.lean` | exact positive-Hermitian Gaussian integral ratios on finite complex product Lebesgue space, proved by real Haar transport and restriction of scalars |
| Gaussian elimination | `GaussianSchurComplement.lean` | positivity and exact product-Lebesgue factorization under Hermitian Schur elimination, including every conditional normalization |
| Gaussian stationary lifts | `GaussianQuadraticElimination.lean` | exact stationary Schur costs, coercivity and inverse-form bounds; external gauge zero modes are retained |
| Finite-row Gaussian sources | `GaussianQuadraticSources.lean` | exact real and complex quadratic source integrals, entropy by source-row count, attained moving minima and their equality to differences of coarse Schur forms; no ambient counting-metric gap |
| Covariance-trace Gaussian sources | [GaussianSourceTrace.lean](GaussianSourceTrace.lean) | normalized real source entropy at most `t*Re tr(C H⁻¹ C*)/(2*(1-t))`, for positive real precision, a dominated source and `0<=t<1`; inverse-coupling invariance, nonlinear minimum/displacement corrections, and an exact eightfold improvement control |
| Spatial Gaussian sources | `GaussianQuadraticSourceLocality.lean` | weighted rectangular products, exact Woodbury source-space factorization, spatial coefficient budgets for the produced Schur interaction, and L1 source-center bounds from response columns and the inverse source matrix |
| Nonlinear Gaussian source comparison | `GaussianNonlinearSources.lean` | exact finite-rank innovation coupling and source-row logarithmic correction for bounded nonlinear weights; explicit minimum, determinant and retained mean |
| Differential Gibbs influences | `GibbsInfluence.lean` | exact normalized single-site score covariance, mixed-Hessian influence bounds, finite update iteration and covariance decrements on products of three-dimensional balls |
| Spatial Gibbs comparison | `GibbsSpatialComparison.lean` | volume-independent covariance bounds from exponentially weighted Hessian smallness and normalized local-source comparison under an extensive nonlinear perturbation |
| Spatial inverse bounds | `FiniteRangeResolvent.lean` | finite propagation and geometric or exponential inverse decay from actual quadratic bounds, in the Euclidean operator norm; no volume factor |
| Local Gaussian entropy | `FiniteRangeLogDet.lean` | explicit operator-norm logarithm remainders, finite propagation, log-determinant trace approximations and exponential matrix-logarithm decay; Euclidean operator norm |
| Event conditioning | `ConditionalMoments.lean` | exact expectation and covariance decompositions, with original event probabilities and conditional-mean terms, including null events |
| Exponential tilts and entropy | `ExponentialTiltEntropy.lean` | finite KL divergence from a probability law to its exponential tilt, equal to the logarithmic exponential moment minus the source mean; the source and its exponential must be integrable |
| Distributions & structures | `Distributions/` (2), `Structures/` (1), `Common/` (6), `Foundations/` (1) | shared building blocks (e.g. valuations, common foundations) |
| Bridges & unification | `MeasureBridge.lean`, `Unified.lean`, `UnifiedProbabilityBridge.lean`, `CommonFoundations.lean`, `AssociativityTheorem.lean`, `FiniteMeasureSupport.lean`, `Basic.lean` | ties the strands to Mathlib measure theory and to one another |

> **Note on the Knuth–Skilling code.** It lives at
> `ProbabilityTheory/Hypercube/KnuthSkilling/`, *inside* the hypercube subtree — not
> at a top-level `KnuthSkilling/` directory. As of this writing that subtree is
> `sorry`-free; for its detailed account see
> [`Hypercube/README.md`](Hypercube/README.md). This top-level README intentionally
> does not duplicate it.

## Formalization status

This umbrella directory's **directly-owned** files (i.e. everything *except* the
`Hypercube/` and `HigherOrderProbability/` subtrees, which each have their own
README and report their own status) total **124 `.lean` files**, with exactly **one** open
`sorry`, in the work-in-progress `FreeProbability/Basic.lean`. There are no source-level
`axiom` declarations in this scope (a source grep, *not* a per-theorem `#print axioms`
audit, so a theorem can still inherit a standard Mathlib axiom transitively), and nothing
in this scope uses `native_decide`.

`LogConcave.lean` also treats local smooth Hamiltonians, arbitrary frozen
coordinate subsets, and exact transport between compact charts and restricted
volume. Its variance theorem uses Euclidean tangent energies and a C² gradient
majorant; a chart sup norm specifies the domain. The same curvature constant
survives finite-dimensional integration and the product-ball barrier limit.
These two probability modules have an exhaustive declaration audit allowing
only `propext`, `Classical.choice` and `Quot.sound`.

`GibbsSpatialComparison.covariance_spatial_le` assumes a finite nonempty
index set and a C³ Hamiltonian
with Euclidean Hessian at least `c>0` on the doubled chart. A nonnegative
mixed-block Hessian majorant `M` must satisfy
`sum_i exp(eta*dist(i,j))*M(i,j)/c <= kappa < 1` for every `j`.
For C² marks with derivative budgets `L` and `K`, the covariance is bounded
by `sum(i,j) exp(-eta*dist(i,j))*L(i)*K(j)/(c*(1-kappa))`.
The constants carry no number-of-sites factor. Diagonal and nearby pairs
are included; no finite-range assumption is imposed.

For `H+s*R-t*F`, `0<=s,t<=1`, the same hypotheses at every interpolation
point give `sourceCost_perturbation_le`. If each block derivative of `R`
is at most `epsilon`, the change in `log E exp(F)` is at most
`epsilon*V_eta*sum_i L(i)/(c*(1-kappa))`, where `V_eta` bounds the spatial
exponential volume. All four partition functions remain explicit in the
same volume. Establishing the weighted smallness and the integration domain
for a particular generated Gibbs law remains an application obligation.


`GaussianNonlinearSources` uses a different sufficient comparison. A positive
Gaussian precision `H` dominates the selected source Gram `C* C`; `0<=t<1`.
The source tilt is coupled to the original Gaussian by independent noise in
`H^-1 C*` directions. For bounded measurable remainders whose change under
that displacement is at most `b+a*sum |Re noise_i|`, the difference of their
logarithmic Gaussian masses is at most
`b + rows*(3*|a|/(2*sqrt(1-t)) + a^2/(2*(1-t)))`.
The global bounds on the remainders may depend on the ambient dimension;
they are used for integrability and disappear from this estimate.
The correction vanishes at `a=b=0`.

For real-coordinate nonlinear weights, `nonlinear_real_source_expectation`
retains the attained Gaussian minimum shift, the exact determinant ratio and
the nonlinear mass ratio. A weighted first-derivative bound is sufficient;
no diagonal dominance or convexity of the perturbed density is assumed.
`realMinimumShift` retains the actual infimum difference for the perturbed
quadratic potential. Translating trial fields by the Gaussian source center
bounds this shift from below by the Gaussian shift minus the weighted
Lipschitz displacement. `log_nonlinear_real_source_at_minimum` therefore
bounds entropy relative to the perturbed potential's own minimum, with twice
the displacement cost and the same finite-row noise price. It uses no
convexity of the remainder or extensive value penalty.

The companion [WeightedLipschitzExtension](../Analysis/WeightedLipschitzExtension.lean)
constructs bounded continuous completions preserving the coordinatewise
Lipschitz bounds and all zero-weight coordinates. Chart restriction and any
additional sectors still require their exact relative normalizers.
For a finite local family on a convex domain, its derivative and value
bounds produce supported completions with the same per-coordinate row
budget. The total value bound is used for integrability, while the source
comparison uses the local row budget.

[LocalConvexity.lean](LocalConvexity.lean) also supplies vector-valued
Taylor remainders on a segment. A small background row and bounds on its
first two derivatives compare the squared norm with the square of its
actual affine row, with error `3*B^2*(theta*r^2+r^3)` on `0<=r<=1`.
The scalar remainder lemmas specialize this shared vector-valued proof.
`ExponentialTiltEntropy.abs_log_integral_exp_sub_le` bounds the change in a
logarithmic exponential moment by an almost-everywhere source error under
the same nonzero measure, with the exponential integrability hypotheses
explicit. A probability normalization is not required for this comparison.

The `Hypercube/` and `HigherOrderProbability/` subtrees report their own status in
their own READMEs; both are `sorry`-free as of this writing.

Reproduce from this directory — the `sorry`/`admit` regex is a *raw* scan that also matches
prose in comments/strings, so the footer count (1, in `FreeProbability/Basic.lean`) is the
authoritative comment-stripped figure:

```bash
rg -n --glob '*.lean' '\b(sorry|admit)\b' .
rg -n --glob '*.lean' '^\s*(@\[[^]]*\]\s*)*axiom\s' .   # axiom declarations (prints nothing)
rg -n --glob '*.lean' 'native_decide' .                 # prints nothing in this scope
```

## References

- Richard T. Cox, [*Probability, Frequency and Reasonable Expectation*](https://doi.org/10.1119/1.1990764), American Journal of Physics 14(1):1–13 (1946) — the consistency-axiom derivation of the sum/product rules.
- Kevin H. Knuth & John Skilling, [*Foundations of Inference*](https://doi.org/10.3390/axioms1010038), Axioms 1(1):38–73 (2012) — inference as the unique consistent valuation on an ordered lattice (the flagship `Hypercube/KnuthSkilling/` lane).
- E. T. Jaynes, [*Probability Theory: The Logic of Science*](https://doi.org/10.1017/CBO9780511790423) (Cambridge University Press, 2003) — the Cox/Bayesian programme.
- Glenn Shafer, [*A Mathematical Theory of Evidence*](https://press.princeton.edu/books/paperback/9780691100425/a-mathematical-theory-of-evidence) (Princeton University Press, 1976) — Dempster–Shafer belief functions.
- Bruno de Finetti, "La prévision: ses lois logiques, ses sources subjectives," *Annales de l'Institut Henri Poincaré* 7 (1937); modern treatment in Olav Kallenberg, [*Probabilistic Symmetries and Invariance Principles*](https://doi.org/10.1007/0-387-28861-9) (Springer, 2005).
- Tobias Fritz, [*A synthetic approach to Markov kernels, conditional independence and theorems on sufficient statistics*](https://doi.org/10.1016/j.aim.2020.107239), Advances in Mathematics 370 (2020) — the Markov-category view.

## See also

- [`Hypercube/README.md`](Hypercube/README.md) — the inference hypercube and the
  Knuth–Skilling foundations (flagship).
- [`HigherOrderProbability/README.md`](HigherOrderProbability/README.md) —
  probabilities over probabilities.

---
*Status (drafted 2026-06-22 by Claude Code, Opus 4.8): 74 .lean files, 1 with sorries.*
- `FreeProbability/Basic.lean` — 1 sorry
