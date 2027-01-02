import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalProjection
import Mettapedia.QuantumTheory.YangMills.SU2BoundaryResponse
import Mettapedia.QuantumTheory.YangMills.WilsonDyadicGeometry
import Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge
import Mettapedia.QuantumTheory.YangMills.WilsonEliminationRoutes
import Mettapedia.QuantumTheory.YangMills.WilsonProjectionComposition
import Mettapedia.QuantumTheory.YangMills.WilsonReflectionPositivity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Exact SU(2) Wilson assembly and Haar rescaling

The periodic four-dimensional lattice has side `4(N+2)`. Fine blocks have
side two, and coarse blocks have side four. First integrate links interior
to fine blocks; then integrate the fine separator links that are interior
to coarse blocks. The remaining variables are the coarse separator links.

Every elementary plaquette occurs once in the original Wilson product.
The two marginalizations retain the entire induced boundary density and
all marked-observable remainders. No Wilson-form truncation is made.
The generated coarse law and the shared-background replica law retain their
exact normalizers and both original fine-field marginals.

The separate scale-two map replaces each disjoint ordered link pair by its
product. Its positive generated density, gauge invariance and conditional
observables are explicit. A small local-interaction state carries the full
density and vacuum term; nonlinear extraction reconstructs the next density
exactly and contracts its support-cardinality norm. The Wilson action enters
the invariant radius at a positive volume-independent threshold.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Topology Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly
open StrongCouplingCrossing SU2WilsonBlockPilot WilsonDyadicGeometry
open WilsonBlockElimination CompactTransferGap
open Mettapedia.GSLT.Ultrainfinite

abbrev volumeIndex (N : ℕ) := 4*N + 5
abbrev AssemblyLink (N : ℕ) := Link 4 (volumeIndex N)
abbrev AssemblyPlaquette (N : ℕ) := Plaquette 4 (volumeIndex N)
abbrev FullField (N : ℕ) := AssemblyLink N → SU2

abbrev FineLink (N : ℕ) := {l : AssemblyLink N // Retained 2 l}
abbrev InternalLink (N : ℕ) := {l : AssemblyLink N // ¬Retained 2 l}
abbrev CoarseLink (N : ℕ) := {l : FineLink N // Retained 4 l.val}
abbrev InterfaceLink (N : ℕ) := {l : FineLink N // ¬Retained 4 l.val}

abbrev FineField (N : ℕ) := FineLink N → SU2
abbrev InternalField (N : ℕ) := InternalLink N → SU2
abbrev CoarseField (N : ℕ) := CoarseLink N → SU2
abbrev InterfaceField (N : ℕ) := InterfaceLink N → SU2
abbrev SplitField (N : ℕ) := (CoarseField N × InterfaceField N) × InternalField N

/-- Reassemble the fine boundary and its complementary interior links. -/
def assembleFine (N : ℕ) (p : FineField N × InternalField N) : FullField N :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : AssemblyLink N => SU2) (Retained 2)).symm p

/-- Reassemble coarse boundaries with the actual shared fine interfaces. -/
def assembleCoarse (N : ℕ) (p : CoarseField N × InterfaceField N) : FineField N :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : FineLink N => SU2)
    (fun l => Retained 4 l.val)).symm p

/-- Each original link has exactly one source coordinate in this nested split. -/
def assemble (N : ℕ) (p : SplitField N) : FullField N :=
  assembleFine N (assembleCoarse N p.1, p.2)

theorem continuous_assembleFine (N : ℕ) : Continuous (assembleFine N) := by
  apply continuous_pi
  intro l
  change Continuous (fun p : FineField N × InternalField N =>
    if h : Retained 2 l then p.1 ⟨l, h⟩ else p.2 ⟨l, h⟩)
  split_ifs <;> fun_prop

theorem continuous_assembleCoarse (N : ℕ) : Continuous (assembleCoarse N) := by
  apply continuous_pi
  intro l
  change Continuous (fun p : CoarseField N × InterfaceField N =>
    if h : Retained 4 l.val then p.1 ⟨l, h⟩ else p.2 ⟨l, h⟩)
  split_ifs <;> fun_prop

theorem continuous_assemble (N : ℕ) : Continuous (assemble N) :=
  (continuous_assembleFine N).comp
    (((continuous_assembleCoarse N).comp continuous_fst).prodMk continuous_snd)

theorem integral_assembleFine (N : ℕ) (F : FullField N → ℝ) :
    (∫ p : FineField N × InternalField N, F (assembleFine N p) ∂volume.prod volume) =
      ∫ ω : FullField N, F ω :=
  (volume_preserving_piEquivPiSubtypeProd (fun _ : AssemblyLink N => SU2) (Retained 2)).symm.integral_comp' F

theorem integral_assembleCoarse (N : ℕ) (F : FineField N → ℝ) :
    (∫ p : CoarseField N × InterfaceField N, F (assembleCoarse N p) ∂volume.prod volume) =
      ∫ ω : FineField N, F ω :=
  (volume_preserving_piEquivPiSubtypeProd (fun _ : FineLink N => SU2)
    (fun l => Retained 4 l.val)).symm.integral_comp' F

/-- The nested split preserves the original product Haar integral. -/
theorem integral_assemble (N : ℕ) (F : C(FullField N, ℝ)) :
    (∫ p : SplitField N, F (assemble N p) ∂(volume.prod volume).prod volume) =
      ∫ ω : FullField N, F ω := by
  rw [integral_prod (fun p : SplitField N => F (assemble N p))
    (IntegralKernel.integrable_continuous_fun _
    (F.continuous.comp (continuous_assemble N)))]
  change (∫ p : CoarseField N × InterfaceField N,
    (∫ j : InternalField N, F (assembleFine N (assembleCoarse N p, j)))
      ∂volume.prod volume) = _
  rw [integral_assembleCoarse N (fun b => ∫ j : InternalField N, F (assembleFine N (b, j)))]
  rw [← integral_prod (fun p : FineField N × InternalField N => F (assembleFine N p))
    (IntegralKernel.integrable_continuous_fun _
    (F.continuous.comp (continuous_assembleFine N)))]
  exact integral_assembleFine N F

/-- The original SU(2) density, with every torus plaquette included exactly once. -/
def fullDensity (N : ℕ) (β : ℝ) : C(FullField N, ℝ) :=
  WilsonLocalResponse.realDensity (SU2BoundaryResponse.model (volumeIndex N) univ)
    (SU2BoundaryResponse.model_continuous (volumeIndex N) univ) β

theorem fullDensity_pos (N : ℕ) (β : ℝ) (ω : FullField N) : 0 < fullDensity N β ω :=
  WilsonLocalResponse.realDensity_pos (SU2BoundaryResponse.model (volumeIndex N) univ)
    (SU2BoundaryResponse.model_continuous (volumeIndex N) univ) β ω

/-- All original plaquette factors in the coordinates of the two eliminations. -/
def density (N : ℕ) (β : ℝ) : C(SplitField N, ℝ) :=
  ⟨fun p => fullDensity N β (assemble N p),
    (fullDensity N β).continuous.comp (continuous_assemble N)⟩

theorem density_pos (N : ℕ) (β : ℝ) (p : SplitField N) : 0 < density N β p :=
  fullDensity_pos N β _

/-- The first effective density retains the fine interfaces. -/
def firstDensity (N : ℕ) (β : ℝ) : C(CoarseField N × InterfaceField N, ℝ) :=
  marginal (volume : Measure (InternalField N)) (density N β)

/-- The second effective density retains every generated coarse interaction. -/
def secondDensity (N : ℕ) (β : ℝ) : C(CoarseField N, ℝ) :=
  marginal (volume : Measure (InterfaceField N)) (firstDensity N β)

theorem secondDensity_staged (N : ℕ) (β : ℝ) :
    secondDensity N β = marginal
      ((volume : Measure (InterfaceField N)).prod (volume : Measure (InternalField N)))
      (reassociate (density N β)) :=
  marginal_staged _ _ _

/-- Staged elimination gives exactly the original full Wilson partition function. -/
theorem partition_staged (N : ℕ) (β : ℝ) :
    (∫ b : CoarseField N, secondDensity N β b) = ∫ ω : FullField N, fullDensity N β ω := by
  rw [secondDensity, integral_marginal, firstDensity, integral_marginal]
  exact integral_assemble N (fullDensity N β)

/-- The first Haar elimination, integrating the fine block interiors. -/
def firstRoute (N : ℕ) (β : ℝ) : Route WilsonEliminationRoutes.Step
    (WilsonEliminationRoutes.source (volume.prod volume) volume (density N β) (density_pos N β))
    (WilsonEliminationRoutes.target (volume.prod volume) volume (density N β) (density_pos N β)) :=
  .cons (WilsonEliminationRoutes.elimination (volume.prod volume) volume
    (density N β) (density_pos N β)) (.refl _)

/-- The second Haar elimination uses the complete generated first density. -/
def secondRoute (N : ℕ) (β : ℝ) : Route WilsonEliminationRoutes.Step
    (WilsonEliminationRoutes.source volume volume (firstDensity N β)
      (marginal_pos volume (density N β) (density_pos N β)))
    (WilsonEliminationRoutes.target volume volume (firstDensity N β)
      (marginal_pos volume (density N β) (density_pos N β))) :=
  .cons (WilsonEliminationRoutes.elimination volume volume (firstDensity N β)
    (marginal_pos volume (density N β) (density_pos N β))) (.refl _)

/-- Exact two-step GSLT route, using the proved weighted integral operators. -/
def route (N : ℕ) (β : ℝ) : Route WilsonEliminationRoutes.Step
    (WilsonEliminationRoutes.source (volume.prod volume) volume (density N β) (density_pos N β))
    (WilsonEliminationRoutes.target volume volume (firstDensity N β)
      (marginal_pos volume (density N β) (density_pos N β))) :=
  .cons (WilsonEliminationRoutes.elimination (volume.prod volume) volume
      (density N β) (density_pos N β))
    (.cons (WilsonEliminationRoutes.elimination volume volume (firstDensity N β)
      (marginal_pos volume (density N β) (density_pos N β))) (.refl _))

theorem route_eq_append (N : ℕ) (β : ℝ) :
    route N β = (firstRoute N β).append (secondRoute N β) := rfl

def splitObservable (N : ℕ) (F : C(FullField N, ℝ)) : C(SplitField N, ℝ) :=
  ⟨fun p => F (assemble N p), F.continuous.comp (continuous_assemble N)⟩

/-- Actual initial weighted state and raw moments of the local marks. -/
def initialResponseState (N : ℕ) (β : ℝ) (F : AssemblyLink N → C(FullField N, ℝ)) :
    WilsonEliminationRoutes.BoundaryState (AssemblyLink N) :=
  ⟨WilsonEliminationRoutes.source (volume.prod volume) volume (density N β) (density_pos N β),
    WilsonEliminationRoutes.ResponseData.initial (fun l ↦ splitObservable N (F l))⟩

/-- The first generated density and all three orders of projected moments. -/
def firstResponseState (N : ℕ) (β : ℝ) (F : AssemblyLink N → C(FullField N, ℝ)) :
    WilsonEliminationRoutes.BoundaryState (AssemblyLink N) :=
  ⟨_, (initialResponseState N β F).2.transport (firstRoute N β)⟩

/-- The second generated density, retaining moments from the first step. -/
def secondResponseState (N : ℕ) (β : ℝ) (F : AssemblyLink N → C(FullField N, ℝ)) :
    WilsonEliminationRoutes.BoundaryState (AssemblyLink N) :=
  ⟨_, (firstResponseState N β F).2.transport (secondRoute N β)⟩

theorem initialResponse_transition (N : ℕ) (β : ℝ)
    (F : AssemblyLink N → C(FullField N, ℝ)) :
    WilsonEliminationRoutes.HaarTransition (AssemblyLink N)
      (initialResponseState N β F) (firstResponseState N β F) :=
  .integrate (volume.prod volume) volume (density N β) (density_pos N β) _

theorem firstResponse_transition (N : ℕ) (β : ℝ)
    (F : AssemblyLink N → C(FullField N, ℝ)) :
    WilsonEliminationRoutes.HaarTransition (AssemblyLink N)
      (firstResponseState N β F) (secondResponseState N β F) :=
  .integrate volume volume (firstDensity N β)
    (marginal_pos volume (density N β) (density_pos N β)) _

/-- Direct and staged transport agree for the complete boundary moment data. -/
theorem secondResponseState_data (N : ℕ) (β : ℝ)
    (F : AssemblyLink N → C(FullField N, ℝ)) :
    (secondResponseState N β F).2 =
      (initialResponseState N β F).2.transport (route N β) := rfl

/-- Both boundary states retain the original partition normalization. -/
theorem responseState_partitions (N : ℕ) (β : ℝ)
    (F : AssemblyLink N → C(FullField N, ℝ)) :
    (firstResponseState N β F).1.partition = (initialResponseState N β F).1.partition ∧
    (secondResponseState N β F).1.partition = (initialResponseState N β F).1.partition := by
  constructor
  · exact integral_marginal (volume.prod volume) volume (density N β)
  · change (∫ b, marginal volume (marginal volume (density N β)) b ∂volume) = _
    rw [integral_marginal, integral_marginal]
    rfl

theorem expectation_split (N : ℕ) (β : ℝ) (F : C(FullField N, ℝ)) :
    expectation ((volume.prod volume).prod volume) (density N β) (splitObservable N F) =
      expectation (volume : Measure (FullField N)) (fullDensity N β) F := by
  unfold expectation
  change (∫ p, (fullDensity N β * F) (assemble N p) ∂(volume.prod volume).prod volume) /
    (∫ p, fullDensity N β (assemble N p) ∂(volume.prod volume).prod volume) = _
  rw [integral_assemble, integral_assemble]
  rfl

/-- Every continuous mark is transported from the original Wilson law through
both genuine elimination stages. -/
theorem expectation_route (N : ℕ) (β : ℝ) (F : C(FullField N, ℝ)) :
    expectation (volume : Measure (CoarseField N)) (secondDensity N β)
      (WilsonEliminationRoutes.action (route N β) (splitObservable N F)) =
      expectation (volume : Measure (FullField N)) (fullDensity N β) F := by
  exact (WilsonEliminationRoutes.expectation_action (route N β) (splitObservable N F)).trans
    (expectation_split N β F)

/-- Exact covariance transport retains the entire composed remainder on the
coarse boundary. It holds at every real coupling. -/
theorem covariance_route (N : ℕ) (β : ℝ) (F G : C(FullField N, ℝ)) :
    covariance (volume : Measure (FullField N)) (fullDensity N β) F G =
      covariance (volume : Measure (CoarseField N)) (secondDensity N β)
        (WilsonEliminationRoutes.action (route N β) (splitObservable N F))
        (WilsonEliminationRoutes.action (route N β) (splitObservable N G)) +
      expectation (volume : Measure (CoarseField N)) (secondDensity N β)
        (WilsonEliminationRoutes.remainder (route N β) (splitObservable N F) (splitObservable N G)) := by
  have h := WilsonEliminationRoutes.covariance_action (route N β)
    (splitObservable N F) (splitObservable N G)
  have hmul : splitObservable N F * splitObservable N G = splitObservable N (F * G) := rfl
  have hs : covariance ((volume.prod volume).prod volume) (density N β)
      (splitObservable N F) (splitObservable N G) =
    covariance (volume : Measure (FullField N)) (fullDensity N β) F G := by
    simp only [covariance, hmul, expectation_split]
  exact hs.symm.trans h

/-- Explicit local Wilson marks on each actual elementary plaquette. -/
def plaquetteObservable (N : ℕ) (p : AssemblyPlaquette N) : C(FullField N, ℝ) :=
  ⟨fun ω => SU2BoundaryResponse.plaquetteEnergy (fun i => ω (linkAt p i)),
    SU2BoundaryResponse.plaquetteEnergy.continuous.comp
      (continuous_pi fun _ => continuous_apply _)⟩

theorem plaquetteObservable_bounds (N : ℕ) (p : AssemblyPlaquette N) (ω : FullField N) :
    0 ≤ plaquetteObservable N p ω ∧ plaquetteObservable N p ω ≤ 2 :=
  SU2WilsonBlockIntegration.potential_bounds _

open WilsonConditionalProjection.PairedHaar SU2BoundaryResponse WilsonLocalResponse
open Mettapedia.Combinatorics.PolymerGas

def wilsonInteraction (n : ℕ) (β : ℝ) : Finset (Link 4 n) → C(Link 4 n → SU2, ℝ) :=
  regroupInteraction support (fun p : Plaquette 4 n ↦ (-β) • plaquetteTrace p)

theorem wilsonInteraction_local (n : ℕ) (β : ℝ) (S : Finset (Link 4 n)) :
    DependsOn S (wilsonInteraction n β S) := by
  apply regroupInteraction_local
  intro p U V h
  exact congrArg (fun x : ℝ ↦ -β * x) (plaquetteTrace_local p U V h)

theorem wilsonInteraction_centered (n : ℕ) (β : ℝ) (S : Finset (Link 4 n)) :
    (∫ U, wilsonInteraction n β S U) = 0 := by
  simp only [wilsonInteraction, regroupInteraction, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  have hi (p : Plaquette 4 n) : Integrable (fun U ↦ -β * plaquetteTrace p U) volume :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _
      (continuous_const.mul (plaquetteTrace p).continuous)
  rw [integral_finsetSum _ (fun p _ ↦ hi p)]
  simp only [integral_const_mul, integral_plaquetteTrace_zero, mul_zero, sum_const_zero]

theorem sum_wilsonInteraction (n : ℕ) (β : ℝ) :
    (∑ S, wilsonInteraction n β S) = ∑ p : Plaquette 4 n, (-β) • plaquetteTrace p :=
  sum_regroupInteraction _ _

theorem wilsonInteraction_norm_le (n : ℕ) (β a : ℝ) (ha : 0 ≤ a) :
    interactionNorm a (wilsonInteraction n β) ≤ 64 * |β| * Real.exp (4 * a) := by
  apply interactionNorm_le _ _ (by positivity)
  intro l
  refine (interactionRow_regroup_le support (fun p : Plaquette 4 n ↦ (-β) • plaquetteTrace p) a l).trans ?_
  calc
    _ ≤ ∑ p ∈ univ.filter (fun p : Plaquette 4 n ↦ l ∈ support p), Real.exp (4*a) * |β| := by
      apply sum_le_sum
      intro p _
      have hnorm : ‖(-β) • plaquetteTrace p‖ ≤ |β| := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        exact (mul_le_mul_of_nonneg_left (norm_plaquetteTrace_le p) (abs_nonneg β)).trans_eq (mul_one _)
      have he : Real.exp (a * (support p).card) ≤ Real.exp (4*a) := by
        apply Real.exp_le_exp.mpr
        have hc : ((support p).card : ℝ) ≤ 4 := by exact_mod_cast card_support_le p
        nlinarith
      exact mul_le_mul he hnorm (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ 64 * |β| * Real.exp (4*a) := by
      simp only [sum_const, nsmul_eq_mul]
      have hc : (((univ : Finset (Plaquette 4 n)).filter (fun p ↦ l ∈ support p)).card : ℝ) ≤ 64 := by
        exact_mod_cast card_incident_le 4 n l
      nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ Real.exp (4*a) * |β| by positivity)]

set_option maxHeartbeats 800000 in
/-- Spatial incidence before regrouping, so a designated plaquette remains
an individual source in the exact generated logarithm. -/
theorem wilsonPlaquette_spatial_row_le (n : ℕ) (β a η : ℝ) (ha : 0 ≤ a) (hη : 0 ≤ η)
    (l : Link 4 n) :
    (∑ p ∈ univ.filter (fun p : Plaquette 4 n => l ∈ support p),
      Real.exp (a*(support p).card+η*treeLength (support p)) * ‖(-β) • plaquetteTrace p‖) ≤
        64 * |β| * Real.exp (4*a+4*η) := by
  calc
    _ ≤ ∑ p ∈ univ.filter (fun p : Plaquette 4 n => l ∈ support p), Real.exp (4*a+4*η) * |β| := by
      apply sum_le_sum
      intro p _
      have hn : ‖(-β) • plaquetteTrace p‖ ≤ |β| := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        exact (mul_le_mul_of_nonneg_left (norm_plaquetteTrace_le p) (abs_nonneg β)).trans_eq (mul_one _)
      have he : Real.exp (a * (support p).card + η * treeLength (support p)) ≤ Real.exp (4*a+4*η) := by
        apply Real.exp_le_exp.mpr
        have hc : ((support p).card : ℝ) ≤ 4 := by exact_mod_cast card_support_le p
        have ht := treeLength_support_le p
        nlinarith
      exact mul_le_mul he hn (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      have hc : (((univ : Finset (Plaquette 4 n)).filter (fun p => l ∈ support p)).card : ℝ) ≤ 64 := by
        exact_mod_cast card_incident_le 4 n l
      nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ Real.exp (4*a+4*η) * |β| by positivity)]


theorem wilsonInteraction_spatial_norm_le (n : ℕ) (β a η : ℝ) (ha : 0 ≤ a) (hη : 0 ≤ η) :
    spatialInteractionNorm a η (wilsonInteraction n β) ≤ 64 * |β| * Real.exp (4*a + 4*η) := by
  apply spatialInteractionNorm_le _ _ _ (by positivity)
  intro l
  exact (weightedInteractionRow_regroup_le support
    (fun p : Plaquette 4 n => (-β) • plaquetteTrace p)
    (fun S => Real.exp (a * S.card + η * treeLength S)) (fun _ => (Real.exp_pos _).le) l).trans
      (wilsonPlaquette_spatial_row_le n β a η ha hη l)

theorem wilsonInteraction_spatial_entry (a η ρ : ℝ) (ha : 0 ≤ a) (hη : 0 ≤ η)
    (n : ℕ) (β : ℝ) (hβ : |β| ≤ ρ / (64 * Real.exp (4*a+4*η))) :
    spatialInteractionNorm a η (wilsonInteraction n β) ≤ ρ := by
  have hp : 0 < 64 * Real.exp (4*a+4*η) := by positivity
  have hh := (le_div_iff₀ hp).mp hβ
  exact (wilsonInteraction_spatial_norm_le n β a η ha hη).trans (by nlinarith)

theorem wilsonInteraction_entry (a ρ : ℝ) (ha : 0 ≤ a)
    (n : ℕ) (β : ℝ) (hβ : |β| ≤ ρ / (64 * Real.exp (4*a))) :
    interactionNorm a (wilsonInteraction n β) ≤ ρ := by
  have hp : 0 < 64 * Real.exp (4*a) := by positivity
  have hh := (le_div_iff₀ hp).mp hβ
  exact (wilsonInteraction_norm_le n β a ha).trans (by nlinarith)

theorem realDensity_eq_wilsonInteraction (n : ℕ) (β : ℝ) (U : Link 4 n → SU2) :
    realDensity (model n univ) (model_continuous n univ) β U =
      Real.exp (-β * Fintype.card (Plaquette 4 n) + (∑ S, wilsonInteraction n β S) U) := by
  rw [sum_wilsonInteraction]
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  change (∏ p, Real.exp (-β * potential ((model n univ).φ p) p U)) = _
  rw [← Real.exp_sum]
  apply congrArg Real.exp
  have he (p : Plaquette 4 n) : potential ((model n univ).φ p) p U = 1 + plaquetteTrace p U := by
    simp only [mem_univ, ↓reduceIte,
      potential, plaquetteEnergy, ContinuousMap.coe_mk, plaquetteTrace,
      SU2WilsonBlockIntegration.traceScore_eq_potential_sub_one]
    ring
  simp_rw [he, mul_add, mul_one]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  ring

namespace ScaleTwo
open WilsonMaxwellBlock
open PairedLinks Mettapedia.Combinatorics.PolymerGas

/-- These are different lattices, with periods `2(n+3)` and `n+3`. -/
abbrev FineConfig (n : ℕ) := Link 4 (doubleIndex n) → SU2
abbrev CoarseConfig (n : ℕ) := Link 4 n → SU2
abbrev Fluctuation (n : ℕ) := CoarseConfig n × (UnusedLink 4 n → SU2)

/-- Keep the first link in each pair as a fluctuation and solve for the
second from its prescribed coarse product. All other links are retained
as independent fluctuation coordinates. -/
def chart (n : ℕ) : (CoarseConfig n × Fluctuation n) ≃ᵐ FineConfig n :=
  PairedLinks.chart (blockIndexEquiv 4 n)

@[simp] theorem chart_first (n : ℕ) (p : CoarseConfig n × Fluctuation n) (l : Link 4 n) :
    chart n p (blockEdge l 0) = p.2.1 l := by
  exact (congrArg (chart n p) (blockIndexEquiv_first l).symm).trans
    (PairedLinks.chart_first (E := SU2) (blockIndexEquiv 4 n) p l)

@[simp] theorem chart_second (n : ℕ) (p : CoarseConfig n × Fluctuation n) (l : Link 4 n) :
    chart n p (blockEdge l 1) = (p.2.1 l)⁻¹ * p.1 l := by
  exact (congrArg (chart n p) (blockIndexEquiv_second l).symm).trans
    (PairedLinks.chart_second (E := SU2) (blockIndexEquiv 4 n) p l)

@[simp] theorem chart_unused (n : ℕ) (p : CoarseConfig n × Fluctuation n) (l : UnusedLink 4 n) :
    chart n p l.val = p.2.2 l := by
  exact (congrArg (chart n p) (blockIndexEquiv_unused l).symm).trans
    (PairedLinks.chart_unused (E := SU2) (blockIndexEquiv 4 n) p l)

theorem paired_block_eq (n : ℕ) (U : FineConfig n) :
    PairedLinks.block (blockIndexEquiv 4 n) U = blockField (d := 4) (n := n) U := by
  funext l
  change U (blockIndexEquiv 4 n (.inl (.inl l))) *
    U (blockIndexEquiv 4 n (.inl (.inr l))) = _
  rw [blockIndexEquiv_first, blockIndexEquiv_second]
  rfl

@[simp] theorem block_chart (n : ℕ) (p : CoarseConfig n × Fluctuation n) :
    blockField (d := 4) (n := n) (E := SU2) (chart n p) = p.1 := by
  rw [← paired_block_eq]
  exact PairedLinks.block_chart (E := SU2) (blockIndexEquiv 4 n) p


/-- Correct a fine curve to the identity coarse fiber using the existing Haar chart. -/
def identityFiberCurve (n : ℕ) (U : ℝ → FineConfig n) (t : ℝ) : FineConfig n :=
  chart n (1, (fun l => U t (blockEdge l 0), fun l => U t l.val))

@[simp] theorem block_identityFiberCurve (n : ℕ) (U : ℝ → FineConfig n) (t : ℝ) :
    blockField (identityFiberCurve n U t) = 1 := by
  exact block_chart n _

theorem identityFiberCurve_zero {n : ℕ} (U : ℝ → FineConfig n) (hzero : ∀ l, U 0 l = 1) :
    identityFiberCurve n U 0 = 1 := by
  funext l
  obtain ⟨r, rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases r with (r | r) | r <;>
    simp only [blockIndexEquiv_first, blockIndexEquiv_second, blockIndexEquiv_unused,
      identityFiberCurve, chart_first, chart_second, chart_unused, hzero, Pi.one_apply, inv_one, mul_one]

open scoped Matrix.Norms.Elementwise in
/-- The kernel of Q is exactly the derivative constraint of the true Haar fiber,
for tangent data realized by differentiable SU(2) paths. -/
theorem hasDerivAt_identityFiberCurve {n : ℕ} (U : ℝ → FineConfig n)
    (A : Link 4 (doubleIndex n) → Matrix (Fin 2) (Fin 2) ℂ)
    (hzero : ∀ l, U 0 l = 1)
    (hderiv : ∀ l, HasDerivAt (fun t => (U t l).val) (A l) 0)
    (hQ : linearBlock A = 0) (l : Link 4 (doubleIndex n)) :
    HasDerivAt (fun t => (identityFiberCurve n U t l).val) (A l) 0 := by
  obtain ⟨r, rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases r with (r | r) | r
  · simpa only [identityFiberCurve, blockIndexEquiv_first, chart_first] using hderiv (blockEdge r 0)
  · have h := (hderiv (blockEdge r 0)).star
    have hpair : A (blockEdge r 0) + A (blockEdge r 1) = 0 := congrFun hQ r
    have he : star (A (blockEdge r 0)) = A (blockEdge r 1) := by
      rw [tangent_star_eq_neg (hzero _) (hderiv _)]
      exact (eq_neg_of_add_eq_zero_right hpair).symm
    rw [he] at h
    simp only [identityFiberCurve, blockIndexEquiv_second, chart_second, Pi.one_apply, mul_one,
      ← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star]
    convert h using 1 <;> rfl
  · simpa only [identityFiberCurve, blockIndexEquiv_unused, chart_unused] using hderiv r.val


theorem measurePreserving_chart (n : ℕ) :
    MeasurePreserving (chart n)
      ((volume : Measure (CoarseConfig n)).prod (volume : Measure (Fluctuation n)))
      (volume : Measure (FineConfig n)) := by
  change MeasurePreserving (PairedLinks.chart (E := SU2) (blockIndexEquiv 4 n))
    ((Measure.pi fun _ : Link 4 n ↦ (volume : Measure SU2)).prod
      ((Measure.pi fun _ : Link 4 n ↦ (volume : Measure SU2)).prod
        (Measure.pi fun _ : UnusedLink 4 n ↦ (volume : Measure SU2))))
    (Measure.pi fun _ : Link 4 (doubleIndex n) ↦ (volume : Measure SU2))
  exact PairedLinks.measurePreserving_chart (volume : Measure SU2) (blockIndexEquiv 4 n)

theorem measurePreserving_blockField (n : ℕ) :
    MeasurePreserving (blockField (d := 4) (n := n) (E := SU2))
      (volume : Measure (FineConfig n)) (volume : Measure (CoarseConfig n)) :=
  PairedLinks.measurePreserving_block (volume : Measure SU2) (blockIndexEquiv 4 n)

/-- Every elementary plaquette of the fine torus appears in this weight. -/
def fineDensity (n : ℕ) (β : ℝ) : C(FineConfig n, ℝ) :=
  WilsonLocalResponse.realDensity (SU2BoundaryResponse.model (doubleIndex n) univ)
    (SU2BoundaryResponse.model_continuous (doubleIndex n) univ) β

theorem fineDensity_pos (n : ℕ) (β : ℝ) : ∀ U, 0 < fineDensity n β U :=
  WilsonLocalResponse.realDensity_pos (SU2BoundaryResponse.model (doubleIndex n) univ)
    (SU2BoundaryResponse.model_continuous (doubleIndex n) univ) β

section QuadraticDensity
open Filter
open scoped Matrix.Norms.Elementwise
variable {n : ℕ}

private theorem fineDensity_product (n : ℕ) (β : ℝ) (U : FineConfig n) :
    fineDensity n β U = ∏ p : Plaquette 4 (doubleIndex n),
      Real.exp (-β * SU2WilsonBlockIntegration.potential (holonomy (fun i => U (linkAt p i)))) := by
  change (∏ p : Plaquette 4 (doubleIndex n),
    Real.exp (-β * (if p ∈ Finset.univ then
      plaquetteEnergy (fun i => U (linkAt p i)) else 0))) = _
  apply Finset.prod_congr rfl
  intro p hp
  rw [if_pos hp]
  rfl

theorem neg_log_fineDensity (n : ℕ) (β : ℝ) (U : FineConfig n) :
    -Real.log (fineDensity n β U) = β * ∑ p : Plaquette 4 (doubleIndex n),
      SU2WilsonBlockIntegration.potential (holonomy (fun i => U (linkAt p i))) := by
  rw [fineDensity_product, ← Real.exp_sum, Real.log_exp]
  simp only [← Finset.mul_sum]
  ring

theorem tendsto_fineDensity_quadratic (β : ℝ) (U : ℝ → FineConfig n)
    (A : Link 4 (doubleIndex n) → Fin 3 → ℝ) (hzero : ∀ l, U 0 l = 1)
    (hderiv : ∀ l, HasDerivAt (fun t => (U t l).val) (pauliTangent (A l)) 0) :
    Tendsto (fun t => -Real.log (fineDensity n β (U t)) / t^2) (𝓝[≠] 0)
      (𝓝 (β/2 * ∑ i : Fin 3, curlEnergy (fun l => A l i))) := by
  have hs := tendsto_finsetSum (Finset.univ : Finset (Plaquette 4 (doubleIndex n)))
    (fun p _ => tendsto_wilsonPlaquette_quadratic U A hzero hderiv p)
  have hm := (tendsto_const_nhds (x := β)).mul hs
  have he : (∑ p : Plaquette 4 (doubleIndex n), (1/2:ℝ) * ∑ i : Fin 3,
      (curl (fun l => A l i) p)^2) = (1/2:ℝ) * ∑ i : Fin 3, curlEnergy (fun l => A l i) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    rfl
  rw [he] at hm
  convert hm using 1
  · funext t
    rw [neg_log_fineDensity, ← Finset.sum_div]
    ring
  · congr 1
    ring

/-- The actual fine Wilson density has the Maxwell leading term along the
nonlinear Haar chart at fixed identity coarse field. -/
theorem tendsto_identityFiberDensity_quadratic (β : ℝ) (U : ℝ → FineConfig n)
    (A : Link 4 (doubleIndex n) → Fin 3 → ℝ) (hzero : ∀ l, U 0 l = 1)
    (hderiv : ∀ l, HasDerivAt (fun t => (U t l).val) (pauliTangent (A l)) 0)
    (hQ : linearBlock (fun l => pauliTangent (A l)) = 0) :
    Tendsto (fun t => -Real.log (fineDensity n β (identityFiberCurve n U t)) / t^2) (𝓝[≠] 0)
      (𝓝 (β/2 * ∑ i : Fin 3, curlEnergy (fun l => A l i))) := by
  exact tendsto_fineDensity_quadratic β (identityFiberCurve n U) A
    (fun l => congrFun (identityFiberCurve_zero U hzero) l)
    (hasDerivAt_identityFiberCurve U (fun l => pauliTangent (A l)) hzero hderiv hQ)

end QuadraticDensity

/-- The full scale-two effective Wilson weight, without action extraction. -/
def coarseDensity (n : ℕ) (β : ℝ) : C(CoarseConfig n, ℝ) :=
  PairedLinks.blockedDensity (volume : Measure SU2) (blockIndexEquiv 4 n) (fineDensity n β)

theorem coarseDensity_pos (n : ℕ) (β : ℝ) : ∀ c, 0 < coarseDensity n β c :=
  PairedLinks.blockedDensity_pos (volume : Measure SU2) (blockIndexEquiv 4 n)
    (fineDensity n β) (fineDensity_pos n β)

section ConditionalQuadraticDensity
open Filter
open scoped Matrix.Norms.Elementwise
variable {n : ℕ}

theorem fineDensity_one (n : ℕ) (β : ℝ) : fineDensity n β 1 = 1 := by
  rw [fineDensity_product]
  apply Finset.prod_eq_one
  intro p _
  have hp : SU2WilsonBlockIntegration.potential (1 : SU2) = 0 := by
    have h := SU2WilsonBlockIntegration.traceScore_eq_potential_sub_one (1 : SU2)
    rw [SU2WilsonBlockIntegration.traceScore_one] at h
    linarith
  simp [holonomy, hp]

/-- Subtracting the reference action removes the exact coarse normalizer.
The density here is relative to the fluctuation Haar measure. -/
theorem conditionalAction_sub_identity (n : ℕ) (β : ℝ) (U : FineConfig n) :
    -Real.log (fineDensity n β U / coarseDensity n β 1) +
      Real.log (fineDensity n β 1 / coarseDensity n β 1) =
      -Real.log (fineDensity n β U) := by
  rw [fineDensity_one, Real.log_div (fineDensity_pos n β U).ne' (coarseDensity_pos n β 1).ne',
    Real.log_div one_ne_zero (coarseDensity_pos n β 1).ne', Real.log_one]
  ring

/-- The centered action of the normalized conditional Haar law has the same
quadratic coefficient. No coordinate Jacobian or nonlinear error estimate is asserted. -/
theorem tendsto_conditionalAction_quadratic (β : ℝ) (U : ℝ → FineConfig n)
    (A : Link 4 (doubleIndex n) → Fin 3 → ℝ) (hzero : ∀ l, U 0 l = 1)
    (hderiv : ∀ l, HasDerivAt (fun t => (U t l).val) (pauliTangent (A l)) 0)
    (hQ : linearBlock (fun l => pauliTangent (A l)) = 0) :
    Tendsto (fun t => (-Real.log (fineDensity n β (identityFiberCurve n U t) /
      coarseDensity n β 1) + Real.log (fineDensity n β 1 / coarseDensity n β 1)) / t^2)
      (𝓝[≠] 0) (𝓝 (β/2 * ∑ i : Fin 3, curlEnergy (fun l => A l i))) := by
  simp_rw [conditionalAction_sub_identity]
  exact tendsto_identityFiberDensity_quadratic β U A hzero hderiv hQ

end ConditionalQuadraticDensity

def projected (n : ℕ) (β : ℝ) (F : C(FineConfig n, ℝ)) : C(CoarseConfig n, ℝ) :=
  PairedLinks.blockedProject (volume : Measure SU2) (blockIndexEquiv 4 n)
    (fineDensity n β) (fineDensity_pos n β) F

/-- The actual Wilson weight at fixed retained field, in the product Haar chart. -/
def fiberWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) : C(Fluctuation n, ℝ) :=
  ((fineDensity n β).comp (PairedLinks.chartMap (blockIndexEquiv 4 n))).curry c

@[simp] theorem fiberWeight_apply (n : ℕ) (β : ℝ) (c : CoarseConfig n) (f : Fluctuation n) :
    fiberWeight n β c f = fineDensity n β (chart n (c,f)) := rfl

theorem fiberWeight_pos (n : ℕ) (β : ℝ) (c : CoarseConfig n) : ∀ f, 0 < fiberWeight n β c f :=
  fun f => fineDensity_pos n β (chart n (c,f))

theorem integral_fiberWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    (∫ f, fiberWeight n β c f) = coarseDensity n β c := rfl

/-- The normalized conditional Wilson law, relative to fluctuation Haar. -/
def conditionalLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) : Measure (Fluctuation n) :=
  normalizedLaw volume (fiberWeight n β c)

instance (n : ℕ) (β : ℝ) (c : CoarseConfig n) : IsProbabilityMeasure (conditionalLaw n β c) :=
  isProbabilityMeasure_normalizedLaw volume (fiberWeight n β c) (fiberWeight_pos n β c)

theorem conditionalLaw_eq (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    conditionalLaw n β c = volume.withDensity
      (fun f => ENNReal.ofReal (fineDensity n β (chart n (c,f)) / coarseDensity n β c)) := rfl

/-- The existing projected mark is its integral under the actual conditional law. -/
theorem integral_conditionalLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) (F : C(FineConfig n, ℝ)) :
    (∫ f, F (chart n (c,f)) ∂conditionalLaw n β c) = projected n β F c := by
  exact integral_normalizedLaw volume (fiberWeight n β c) (fiberWeight_pos n β c)
    ((F.comp (PairedLinks.chartMap (blockIndexEquiv 4 n))).curry c)

/-! ## The generated coarse law and shared-background replicas

The two fluctuations are independent only after fixing the retained field.
Their joint density keeps the reciprocal fiber partition function; each fine
marginal is the original Wilson law. Absolute conditional covariance is averaged
without cancellation between retained backgrounds.
-/
section AveragedConditionalLaw
open Mettapedia.ProbabilityTheory.ConditionalMoments

/-- The full normalized Wilson law before blocking. -/
def fineLaw (n : ℕ) (β : ℝ) : Measure (FineConfig n) :=
  normalizedLaw volume (fineDensity n β)

instance (n : ℕ) (β : ℝ) : IsProbabilityMeasure (fineLaw n β) :=
  isProbabilityMeasure_normalizedLaw volume (fineDensity n β) (fineDensity_pos n β)

/-- The actual generated law of retained coarse fields. -/
def coarseLaw (n : ℕ) (β : ℝ) : Measure (CoarseConfig n) :=
  normalizedLaw volume (coarseDensity n β)

instance (n : ℕ) (β : ℝ) : IsProbabilityMeasure (coarseLaw n β) :=
  isProbabilityMeasure_normalizedLaw volume (coarseDensity n β) (coarseDensity_pos n β)

/-- The original Wilson logarithmic density in the exact product Haar chart. -/
def logFiberDensity (n : ℕ) (β : ℝ) (p : CoarseConfig n × Fluctuation n) : ℝ :=
  Real.log (fineDensity n β (chart n p))

lemma continuous_logFiberDensity (n : ℕ) (β : ℝ) : Continuous (logFiberDensity n β) := by
  exact ((fineDensity n β).continuous.comp (PairedLinks.chartMap (blockIndexEquiv 4 n)).continuous).log
    (fun p => (fineDensity_pos n β (chart n p)).ne')

lemma fiberLogPartition_logFiberDensity (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    fiberLogPartition volume (logFiberDensity n β) c=Real.log (coarseDensity n β c) := by
  simp only [fiberLogPartition,logFiberDensity,Real.exp_log (fineDensity_pos n β _)]
  rfl

lemma coarseLaw_eq_fiberMarginal (n : ℕ) (β : ℝ) :
    coarseLaw n β=fiberMarginal volume volume (logFiberDensity n β) := by
  rw [coarseLaw,normalizedLaw_eq_tilted_log volume (coarseDensity n β) (coarseDensity_pos n β)]
  unfold fiberMarginal
  congr 1
  funext c
  exact (fiberLogPartition_logFiberDensity n β c).symm

lemma conditionalLaw_eq_tilted_logFiberDensity (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    conditionalLaw n β c=volume.tilted (fun f => logFiberDensity n β (c,f)) :=
  normalizedLaw_eq_tilted_log volume (fiberWeight n β c) (fiberWeight_pos n β c)

lemma measurePreserving_chart_fineLaw (n : ℕ) (β : ℝ) :
    MeasurePreserving (chart n) ((volume.prod volume).tilted (logFiberDensity n β)) (fineLaw n β) := by
  rw [fineLaw,normalizedLaw_eq_tilted_log volume (fineDensity n β) (fineDensity_pos n β)]
  unfold logFiberDensity
  simpa only [neg_neg] using
    measurePreserving_tilted_equiv (chart n) (measurePreserving_chart n)
      (fun U => -Real.log (fineDensity n β U))

lemma measurePreserving_blockField_coarseLaw (n : ℕ) (β : ℝ) :
    MeasurePreserving (blockField (d:=4) (n:=n) (E:=SU2)) (fineLaw n β) (coarseLaw n β) := by
  rw [coarseLaw_eq_fiberMarginal]
  have hf := measurePreserving_fiberMarginal volume volume (logFiberDensity n β) (continuous_logFiberDensity n β)
  have hc := (measurePreserving_chart_fineLaw n β).symm
  have he : (blockField (d:=4) (n:=n) (E:=SU2))=fun U => ((chart n).symm U).1 := by
    funext U
    simpa only [MeasurableEquiv.apply_symm_apply] using (block_chart n ((chart n).symm U))
  rw [he]
  exact hf.comp hc

lemma integral_fineLaw_disintegration (n : ℕ) (β : ℝ) (F : C(FineConfig n,ℝ)) :
    (∫U,F U ∂fineLaw n β)=∫c,∫f,F (chart n (c,f)) ∂conditionalLaw n β c ∂coarseLaw n β := by
  rw [←(measurePreserving_chart_fineLaw n β).integral_comp (chart n).measurableEmbedding F]
  have hF : Measurable (fun p => F (chart n p)) := F.continuous.measurable.comp (chart n).measurable
  rw [integral_tilted_disintegration_bounded volume volume (logFiberDensity n β)
    (fun p => F (chart n p)) (continuous_logFiberDensity n β) hF ‖F‖ (fun p => F.norm_coe_le_norm (chart n p))]
  simp_rw [←conditionalLaw_eq_tilted_logFiberDensity]
  rw [←coarseLaw_eq_fiberMarginal]

/-- Two Wilson fluctuations sharing one coarse field with its exact generated law. -/
def replicaLaw (n : ℕ) (β : ℝ) : Measure (CoarseConfig n × (Fluctuation n × Fluctuation n)) :=
  sharedReplicaLaw volume volume (logFiberDensity n β)

instance (n : ℕ) (β : ℝ) : IsProbabilityMeasure (replicaLaw n β) :=
  isProbabilityMeasure_sharedReplicaLaw volume volume (logFiberDensity n β) (continuous_logFiberDensity n β)

lemma replicaLaw_eq (n : ℕ) (β : ℝ) :
    replicaLaw n β=(volume.prod (volume.prod volume)).withDensity (fun p =>
      ENNReal.ofReal (fineDensity n β (chart n (p.1,p.2.1))*fineDensity n β (chart n (p.1,p.2.2))/
        (coarseDensity n β p.1*(∫U,fineDensity n β U)))) := by
  rw [replicaLaw,sharedReplicaLaw_eq_withDensity volume volume _ (continuous_logFiberDensity n β)]
  simp only [logFiberDensity,Real.exp_log (fineDensity_pos n β _)]
  rw [(measurePreserving_chart n).integral_comp (chart n).measurableEmbedding (fineDensity n β)]
  rfl

lemma measurePreserving_replica_left (n : ℕ) (β : ℝ) :
    MeasurePreserving (fun p : CoarseConfig n × (Fluctuation n × Fluctuation n) => chart n (p.1,p.2.1))
      (replicaLaw n β) (fineLaw n β) :=
  (measurePreserving_chart_fineLaw n β).comp
    (measurePreserving_sharedReplica_left volume volume (logFiberDensity n β) (continuous_logFiberDensity n β))

lemma measurePreserving_replica_right (n : ℕ) (β : ℝ) :
    MeasurePreserving (fun p : CoarseConfig n × (Fluctuation n × Fluctuation n) => chart n (p.1,p.2.2))
      (replicaLaw n β) (fineLaw n β) :=
  (measurePreserving_chart_fineLaw n β).comp
    (measurePreserving_sharedReplica_right volume volume (logFiberDensity n β) (continuous_logFiberDensity n β))

lemma measurePreserving_replica_coarse (n : ℕ) (β : ℝ) :
    MeasurePreserving (fun p : CoarseConfig n × (Fluctuation n × Fluctuation n) => p.1)
      (replicaLaw n β) (coarseLaw n β) := by
  have h:=(measurePreserving_blockField_coarseLaw n β).comp (measurePreserving_replica_left n β)
  simpa only [Function.comp_def,block_chart] using h

lemma integral_replicaLaw (n : ℕ) (β : ℝ)
    (F : CoarseConfig n × (Fluctuation n × Fluctuation n) → ℝ)
    (hF : Measurable F) (C : ℝ) (hFC : ∀p,‖F p‖≤C) :
    (∫p,F p ∂replicaLaw n β)=
      ∫c,∫p,F (c,p) ∂(conditionalLaw n β c).prod (conditionalLaw n β c) ∂coarseLaw n β := by
  rw [replicaLaw,integral_sharedReplicaLaw_bounded volume volume _ (continuous_logFiberDensity n β) F hF C hFC]
  simp_rw [←conditionalLaw_eq_tilted_logFiberDensity]
  rw [←coarseLaw_eq_fiberMarginal]


lemma integral_projected_coarseLaw (n : ℕ) (β : ℝ) (F : C(FineConfig n,ℝ)) :
    (∫c,projected n β F c ∂coarseLaw n β)=∫U,F U ∂fineLaw n β := by
  rw [integral_fineLaw_disintegration]
  simp_rw [integral_conditionalLaw]

lemma conditional_covariance_eq_projected (n : ℕ) (β : ℝ)
    (F G : C(FineConfig n,ℝ)) (c : CoarseConfig n) :
    _root_.ProbabilityTheory.covariance (fun f => F (chart n (c,f)))
      (fun f => G (chart n (c,f))) (conditionalLaw n β c)=
      projected n β (F*G) c-projected n β F c*projected n β G c := by
  have hf : Continuous (fun f => F (chart n (c,f))) :=
    F.continuous.comp ((PairedLinks.chartMap (blockIndexEquiv 4 n)).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hg : Continuous (fun f => G (chart n (c,f))) :=
    G.continuous.comp ((PairedLinks.chartMap (blockIndexEquiv 4 n)).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hfM : MemLp (fun f => F (chart n (c,f))) 2 (conditionalLaw n β c) :=
    ContinuousMap.memLp (p:=2) (conditionalLaw n β c) ℝ ⟨_,hf⟩
  have hgM : MemLp (fun f => G (chart n (c,f))) 2 (conditionalLaw n β c) :=
    ContinuousMap.memLp (p:=2) (conditionalLaw n β c) ℝ ⟨_,hg⟩
  rw [_root_.ProbabilityTheory.covariance_eq_sub hfM hgM]
  rw [integral_conditionalLaw,integral_conditionalLaw]
  change (∫f,(F*G) (chart n (c,f)) ∂conditionalLaw n β c)-_=_
  rw [integral_conditionalLaw]

lemma continuous_conditional_covariance (n : ℕ) (β : ℝ) (F G : C(FineConfig n,ℝ)) :
    Continuous (fun c => _root_.ProbabilityTheory.covariance (fun f => F (chart n (c,f)))
      (fun f => G (chart n (c,f))) (conditionalLaw n β c)) := by
  simp_rw [conditional_covariance_eq_projected]
  fun_prop

/-- The original fine covariance retains the covariance of transported means
and the average of the complete conditional covariance. -/
theorem covariance_fineLaw_decomposition (n : ℕ) (β : ℝ) (F G : C(FineConfig n,ℝ)) :
    _root_.ProbabilityTheory.covariance F G (fineLaw n β)=
      _root_.ProbabilityTheory.covariance (projected n β F) (projected n β G) (coarseLaw n β)+
      ∫c,_root_.ProbabilityTheory.covariance (fun f => F (chart n (c,f)))
        (fun f => G (chart n (c,f))) (conditionalLaw n β c) ∂coarseLaw n β := by
  rw [_root_.ProbabilityTheory.covariance_eq_sub
      (ContinuousMap.memLp (p:=2) (fineLaw n β) ℝ F) (ContinuousMap.memLp (p:=2) (fineLaw n β) ℝ G),
    _root_.ProbabilityTheory.covariance_eq_sub
      (ContinuousMap.memLp (p:=2) (coarseLaw n β) ℝ (projected n β F))
      (ContinuousMap.memLp (p:=2) (coarseLaw n β) ℝ (projected n β G))]
  simp_rw [conditional_covariance_eq_projected]
  have hi1 : Integrable (fun c => projected n β (F*G) c) (coarseLaw n β) :=
    integrable_continuous (coarseLaw n β) (projected n β (F*G))
  have hi2 : Integrable (fun c => projected n β F c*projected n β G c) (coarseLaw n β) :=
    integrable_continuous (coarseLaw n β) (projected n β F*projected n β G)
  rw [integral_sub hi1 hi2]
  simp_rw [integral_projected_coarseLaw]
  change (∫U,F U*G U ∂fineLaw n β)-_=_
  simp only [ContinuousMap.mul_apply, Pi.mul_apply]
  ring

lemma averaged_covariance_eq_replica (n : ℕ) (β : ℝ) (F G : C(FineConfig n,ℝ)) :
    (∫c,_root_.ProbabilityTheory.covariance (fun f => F (chart n (c,f)))
      (fun f => G (chart n (c,f))) (conditionalLaw n β c) ∂coarseLaw n β)=
      (1/2:ℝ)*(∫p,(F (chart n (p.1,p.2.1))-F (chart n (p.1,p.2.2)))*
        (G (chart n (p.1,p.2.1))-G (chart n (p.1,p.2.2))) ∂replicaLaw n β) := by
  rw [replicaLaw,coarseLaw_eq_fiberMarginal]
  simp_rw [conditionalLaw_eq_tilted_logFiberDensity]
  exact integral_covariance_eq_sharedReplica volume volume (logFiberDensity n β)
    (fun p => F (chart n p)) (fun p => G (chart n p)) (continuous_logFiberDensity n β)
    (F.continuous.comp (PairedLinks.chartMap (blockIndexEquiv 4 n)).continuous)
    (G.continuous.comp (PairedLinks.chartMap (blockIndexEquiv 4 n)).continuous)

/-- The absolute value remains inside the coarse-field average. -/
lemma averaged_abs_covariance_eq_fiber_replica (n : ℕ) (β : ℝ) (F G : C(FineConfig n,ℝ)) :
    (∫c,|_root_.ProbabilityTheory.covariance (fun f => F (chart n (c,f)))
      (fun f => G (chart n (c,f))) (conditionalLaw n β c)| ∂coarseLaw n β)=
      (1/2:ℝ)*(∫c,|∫p : Fluctuation n × Fluctuation n,
        (F (chart n (c,p.1))-F (chart n (c,p.2)))*(G (chart n (c,p.1))-G (chart n (c,p.2)))
        ∂(conditionalLaw n β c).prod (conditionalLaw n β c)| ∂coarseLaw n β) := by
  rw [coarseLaw_eq_fiberMarginal]
  simp_rw [conditionalLaw_eq_tilted_logFiberDensity]
  exact integral_abs_covariance_replica volume volume (logFiberDensity n β)
    (fun p => F (chart n p)) (fun p => G (chart n p)) (continuous_logFiberDensity n β)
    (F.continuous.comp (PairedLinks.chartMap (blockIndexEquiv 4 n)).continuous)
    (G.continuous.comp (PairedLinks.chartMap (blockIndexEquiv 4 n)).continuous)

end AveragedConditionalLaw

section LocalConditionalRemainder
open WilsonMaxwellBlock.LocalRemainder
open scoped Matrix.Norms.Frobenius

/-- Local action comparison on the exact nonlinear fiber. The hypothesis is
on the four actual fine links of this plaquette, not on every link in the volume. -/
theorem conditionalPlaquette_quadratic_remainder (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (f : Fluctuation n) (p : Plaquette 4 (doubleIndex n)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hsmall : ∀ i, ‖increment (chart n (c,f) (linkAt p i))‖ ≤ r) :
    |β * SU2WilsonBlockIntegration.potential (holonomy (fun i => chart n (c,f) (linkAt p i))) -
      (β/4)*WilsonMaxwellBlock.matrixSquare (linearPlaquette (fun i => chart n (c,f) (linkAt p i)))| ≤
      |β| * (273/4:ℝ) * r^3 := by
  have h := potential_quadratic_remainder (fun i => chart n (c,f) (linkAt p i)) hr0 hr1 hsmall
  calc
    _ = |β| * |SU2WilsonBlockIntegration.potential (holonomy (fun i => chart n (c,f) (linkAt p i))) -
        (1/4:ℝ)*WilsonMaxwellBlock.matrixSquare (linearPlaquette (fun i => chart n (c,f) (linkAt p i)))| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg β)]

/-- In fluctuation-sized local coordinates the beta-normalized action error
is of order beta^(-1/2), with an explicit coefficient. -/
theorem conditionalPlaquette_remainder_scaled {β R : ℝ} (hβ : 0 < β) (hR : 0 ≤ R)
    (hRβ : R^2 ≤ β) (n : ℕ) (c : CoarseConfig n) (f : Fluctuation n)
    (p : Plaquette 4 (doubleIndex n))
    (hsmall : ∀ i, ‖increment (chart n (c,f) (linkAt p i))‖ ≤ R / Real.sqrt β) :
    |β * SU2WilsonBlockIntegration.potential (holonomy (fun i => chart n (c,f) (linkAt p i))) -
      (β/4)*WilsonMaxwellBlock.matrixSquare (linearPlaquette (fun i => chart n (c,f) (linkAt p i)))| ≤
      (273/4:ℝ) * R^3 / Real.sqrt β := by
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsq : (Real.sqrt β)^2 = β := Real.sq_sqrt hβ.le
  have hr : R / Real.sqrt β ≤ 1 := (div_le_one hs).mpr (by nlinarith)
  apply (conditionalPlaquette_quadratic_remainder n β c f p (div_nonneg hR hs.le) hr hsmall).trans
  rw [abs_of_pos hβ]
  apply le_of_eq
  field_simp
  rw [hsq]
  ring

/-- Explicit local threshold; no probability estimate for this small-field
event or its complement is assumed or concluded. -/
theorem conditionalPlaquette_remainder_le {β R δ : ℝ} (hβ : 0 < β) (hR : 0 ≤ R)
    (hδ : 0 < δ) (hRβ : R^2 ≤ β) (hthreshold : ((273/4:ℝ)*R^3/δ)^2 ≤ β)
    (n : ℕ) (c : CoarseConfig n) (f : Fluctuation n) (p : Plaquette 4 (doubleIndex n))
    (hsmall : ∀ i, ‖increment (chart n (c,f) (linkAt p i))‖ ≤ R / Real.sqrt β) :
    |β * SU2WilsonBlockIntegration.potential (holonomy (fun i => chart n (c,f) (linkAt p i))) -
      (β/4)*WilsonMaxwellBlock.matrixSquare (linearPlaquette (fun i => chart n (c,f) (linkAt p i)))| ≤ δ := by
  apply (conditionalPlaquette_remainder_scaled hβ hR hRβ n c f p hsmall).trans
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsq : (Real.sqrt β)^2 = β := Real.sq_sqrt hβ.le
  have ha : 0 ≤ (273/4:ℝ)*R^3/δ := by positivity
  have hb : (273/4:ℝ)*R^3/δ ≤ Real.sqrt β := by nlinarith
  exact (div_le_iff₀ hs).mpr (by have h := (div_le_iff₀ hδ).mp hb; nlinarith)

end LocalConditionalRemainder

theorem partition_preserved (n : ℕ) (β : ℝ) :
    (∫ c, coarseDensity n β c) = ∫ U, fineDensity n β U :=
  PairedLinks.integral_blockedDensity (volume : Measure SU2) (blockIndexEquiv 4 n)
    (fineDensity n β)

theorem expectation_preserved (n : ℕ) (β : ℝ) (F : C(FineConfig n, ℝ)) :
    expectation volume (coarseDensity n β) (projected n β F) =
      expectation volume (fineDensity n β) F :=
  PairedLinks.expectation_blockedProject (volume : Measure SU2) (blockIndexEquiv 4 n)
    (fineDensity n β) (fineDensity_pos n β) F

/-- Coarse-product observables survive exactly and are not discarded by
elimination. Nonzero such observables therefore cannot have a strict
uniform projection factor in the sup norm. -/
theorem projected_blockObservable (n : ℕ) (β : ℝ) (F : C(CoarseConfig n, ℝ)) :
    projected n β (F.comp (PairedLinks.blockMap (blockIndexEquiv 4 n))) = F :=
  PairedLinks.blockedProject_lift (volume : Measure SU2) (blockIndexEquiv 4 n)
    (fineDensity n β) (fineDensity_pos n β) F

/-- The scale change has the same exact weighted route semantics as the
original-lattice integrations, with a genuinely different configuration space. -/
def integrationStep (n : ℕ) (β : ℝ) :
    WilsonEliminationRoutes.Step
      (WilsonProjectionComposition.coordinateState (volume : Measure SU2)
        (fineDensity n β) (fineDensity_pos n β))
      (WilsonProjectionComposition.coordinateState (volume : Measure SU2)
        (coarseDensity n β) (coarseDensity_pos n β)) :=
  WilsonProjectionComposition.blockedStep (volume : Measure SU2) (blockIndexEquiv 4 n)
    (fineDensity n β) (fineDensity_pos n β)

/-- The fluctuation coordinates transform at their original fine endpoints. -/
def fluctuationGauge (n : ℕ) (g : Site 4 (doubleIndex n) → SU2)
    (f : Fluctuation n) : Fluctuation n :=
  (fun l ↦ g (doubleSite l.1) * f.1 l * (g (doubleSite l.1 + StrongCouplingCrossing.step l.2))⁻¹,
   fun l ↦ g l.val.1 * f.2 l * (g (l.val.1 + StrongCouplingCrossing.step l.val.2))⁻¹)

theorem chart_gauge (n : ℕ) (g : Site 4 (doubleIndex n) → SU2)
    (c : CoarseConfig n) (f : Fluctuation n) :
    chart n (WilsonDyadicGeometry.gaugeAct (fun x ↦ g (doubleSite x)) c, fluctuationGauge n g f) =
      WilsonDyadicGeometry.gaugeAct g (chart n (c, f)) := by
  funext l
  obtain ⟨s, rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i | i) | j
  · rw [blockIndexEquiv_first]
    rw [chart_first]
    dsimp only [WilsonDyadicGeometry.gaugeAct]
    rw [chart_first]
    simp only [blockEdge_zero, fluctuationGauge]
  · rw [blockIndexEquiv_second]
    rw [chart_second]
    dsimp only [WilsonDyadicGeometry.gaugeAct]
    rw [chart_second]
    simp only [fluctuationGauge, blockEdge_one, doubleSite_add, doubleSite_step, ← add_assoc]
    group
  · simp only [blockIndexEquiv_unused, WilsonDyadicGeometry.gaugeAct, chart_unused,
      fluctuationGauge]

theorem measurePreserving_fluctuationGauge (n : ℕ) (g : Site 4 (doubleIndex n) → SU2) :
    MeasurePreserving (fluctuationGauge n g) (volume : Measure (Fluctuation n)) volume := by
  have hfirst : MeasurePreserving
      (fun a : CoarseConfig n ↦ fun l ↦
        g (doubleSite l.1) * a l * (g (doubleSite l.1 + StrongCouplingCrossing.step l.2))⁻¹)
      (volume : Measure (CoarseConfig n)) volume := by
    exact measurePreserving_pi (fun _ ↦ (volume : Measure SU2)) (fun _ ↦ volume)
      (fun l ↦ (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _))
  have hunused : MeasurePreserving
      (fun a : UnusedLink 4 n → SU2 ↦ fun l ↦
        g l.val.1 * a l * (g (l.val.1 + StrongCouplingCrossing.step l.val.2))⁻¹)
      (volume : Measure (UnusedLink 4 n → SU2)) volume := by
    exact measurePreserving_pi (fun _ ↦ (volume : Measure SU2)) (fun _ ↦ volume)
      (fun l ↦ (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _))
  exact hfirst.prod hunused

theorem fineDensity_gauge (n : ℕ) (β : ℝ)
    (g : Site 4 (doubleIndex n) → SU2) (U : FineConfig n) :
    fineDensity n β (WilsonDyadicGeometry.gaugeAct g U) = fineDensity n β U := by
  apply Finset.prod_congr rfl
  intro p _
  have he := (specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant
    (g p.1) (holonomy (fun i ↦ U (linkAt p i)))
  simp only [SU2BoundaryResponse.model, InhomogeneousWilsonCrossing.Model.masked,
    Finset.mem_univ, ↓reduceIte, StrongCouplingCrossing.potential,
    SU2BoundaryResponse.plaquetteEnergy, ContinuousMap.coe_mk,
    WilsonDyadicGeometry.holonomy_gaugeAct]
  exact congrArg (fun x : ℝ ↦ Real.exp (-β * x)) he

/-- Exact gauge transport for any continuous generated fine interaction,
not only for the initial Wilson product. -/
theorem blockedDensity_gauge_restriction (n : ℕ) (F : C(FineConfig n, ℝ))
    (g : Site 4 (doubleIndex n) → SU2)
    (hF : ∀ U, F (WilsonDyadicGeometry.gaugeAct g U) = F U) (c : CoarseConfig n) :
    blockedDensity (volume : Measure SU2) (blockIndexEquiv 4 n) F
      (WilsonDyadicGeometry.gaugeAct (fun x ↦ g (doubleSite x)) c) =
    blockedDensity (volume : Measure SU2) (blockIndexEquiv 4 n) F c := by
  let gc := WilsonDyadicGeometry.gaugeAct (fun x ↦ g (doubleSite x)) c
  let H : C(Fluctuation n, ℝ) :=
    ⟨fun f ↦ F (chart n (gc, f)), F.continuous.comp
      ((continuous_chart (E := SU2) (blockIndexEquiv 4 n)).comp
        (continuous_const.prodMk continuous_id))⟩
  have hm := measurePreserving_fluctuationGauge n g
  have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure (Fluctuation n)))
    hm.measurable H.continuous.stronglyMeasurable
  rw [hm.map_eq] at hi
  change (∫ f, H f) = ∫ f, F (chart n (c, f))
  rw [hi]
  apply integral_congr_ae
  filter_upwards [] with f
  change F (chart n (gc, fluctuationGauge n g f)) = _
  rw [chart_gauge, hF]

theorem blockedDensity_gauge (n : ℕ) (F : C(FineConfig n, ℝ))
    (hF : ∀ (g : Site 4 (doubleIndex n) → SU2) U,
      F (WilsonDyadicGeometry.gaugeAct g U) = F U)
    (g : Site 4 n → SU2) (c : CoarseConfig n) :
    blockedDensity (volume : Measure SU2) (blockIndexEquiv 4 n) F
      (WilsonDyadicGeometry.gaugeAct g c) =
    blockedDensity (volume : Measure SU2) (blockIndexEquiv 4 n) F c := by
  let gf : Site 4 (doubleIndex n) → SU2 :=
    Function.extend (doubleSite (d := 4) (n := n)) g (fun _ ↦ 1)
  have hg : (fun x ↦ gf (doubleSite x)) = g :=
    funext fun x ↦ doubleSite_injective.extend_apply g (fun _ ↦ 1) x
  have h := blockedDensity_gauge_restriction n F gf (hF gf) c
  rw [hg] at h
  exact h


/-- Gauge covariance and Haar invariance specialize to the Wilson density. -/
theorem coarseDensity_gauge_restriction (n : ℕ) (β : ℝ)
    (g : Site 4 (doubleIndex n) → SU2) (c : CoarseConfig n) :
    coarseDensity n β (WilsonDyadicGeometry.gaugeAct (fun x ↦ g (doubleSite x)) c) =
      coarseDensity n β c := by
  exact blockedDensity_gauge_restriction n (fineDensity n β) g (fineDensity_gauge n β g) c

theorem coarseDensity_gauge (n : ℕ) (β : ℝ)
    (g : Site 4 n → SU2) (c : CoarseConfig n) :
    coarseDensity n β (WilsonDyadicGeometry.gaugeAct g c) = coarseDensity n β c := by
  exact blockedDensity_gauge n (fineDensity n β) (fineDensity_gauge n β) g c


/-! ## Gauge symmetry of the actual coarse marginal -/

section CoarseGaugeMoments
open WilsonBlockGauge SU2WilsonBlockIntegration
open Mettapedia.ProbabilityTheory.ConditionalMoments

/-- Gauge invariance of the generated law leaves each unfixed link invariant
under arbitrary left multiplication. -/
lemma integral_coarseLaw_eval_mul (n : ℕ) (β : ℝ) (l : Link 4 n)
    (g : SU2) (F : C(SU2,ℝ)) :
    (∫c,F (g*c l) ∂coarseLaw n β)=∫c,F (c l) ∂coarseLaw n β := by
  let G : Site 4 n → SU2 := fun x => if x=l.1 then g else 1
  have hne : l.1+step l.2≠l.1 := by
    have : Fact (1<n+3) := ⟨by omega⟩
    intro h
    have hh := congrFun h l.2
    have hz : (1:ZMod (n+3))=0 := by simpa only [Pi.add_apply,step,ite_true,add_eq_left] using hh
    exact one_ne_zero hz
  have he (c : CoarseConfig n) : WilsonDyadicGeometry.gaugeAct G c l=g*c l := by
    simp [WilsonDyadicGeometry.gaugeAct,G,hne]
  have hm : MeasurePreserving (WilsonDyadicGeometry.gaugeAct G)
      (volume : Measure (CoarseConfig n)) volume :=
    measurePreserving_pi (fun _ => (volume : Measure SU2)) (fun _ => volume)
      (fun j => (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _))
  let H : C(CoarseConfig n,ℝ) := ⟨fun c => coarseDensity n β c*F (c l),by fun_prop⟩
  have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure (CoarseConfig n)))
    hm.measurable H.continuous.stronglyMeasurable
  rw [hm.map_eq] at hi
  have hnum : (∫c,coarseDensity n β c*F (g*c l))=∫c,coarseDensity n β c*F (c l) := by
    simpa only [H,ContinuousMap.coe_mk,coarseDensity_gauge,he] using hi.symm
  rw [coarseLaw,normalizedLaw_eq_tilted_log volume (coarseDensity n β) (coarseDensity_pos n β)]
  simp only [integral_tilted_eq_ratio,Real.exp_log (coarseDensity_pos n β _),hnum]

/-- Every unfixed retained link has exactly the original Haar distribution. -/
lemma integral_coarseLaw_eval (n : ℕ) (β : ℝ) (l : Link 4 n) (F : C(SU2,ℝ)) :
    (∫c,F (c l) ∂coarseLaw n β)=∫g,F g := by
  have hi : Integrable (fun p : SU2 × CoarseConfig n => F (p.1*p.2 l))
      (volume.prod (coarseLaw n β)) :=
    IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  calc
    _ = ∫g : SU2,∫c,F (g*c l) ∂coarseLaw n β := by
      simp_rw [integral_coarseLaw_eval_mul]
      simp
    _ = ∫c,(∫g : SU2,F (g*c l)) ∂coarseLaw n β := integral_integral_swap hi
    _ = _ := by simp_rw [integral_mul_right_eq_self];simp

lemma integral_coarseLaw_traceScore (n : ℕ) (β : ℝ) (l : Link 4 n) :
    (∫c,traceScore (c l) ∂coarseLaw n β)=0 := by
  change (∫c,(⟨traceScore,continuous_traceScore⟩ : C(SU2,ℝ)) (c l) ∂coarseLaw n β)=0
  rw [integral_coarseLaw_eval]
  exact integral_traceScore_zero

/-- The unfixed coarse-link second moment is exactly Haar-sized, at every
coupling. It is not a thermal fluctuation about the identity. -/
theorem integral_coarseLaw_length_sq (n : ℕ) (β : ℝ) (l : Link 4 n) :
    (∫c,length (c l)^2 ∂coarseLaw n β)=4 := by
  have he (c : CoarseConfig n) : length (c l)^2=4*(traceScore (c l)+1) := by
    rw [length_sq_potential,traceScore_eq_potential_sub_one]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_add]
  · simp [integral_coarseLaw_traceScore]
  · exact IntegralKernel.integrable_continuous_fun _ (continuous_traceScore.comp (continuous_apply l))
  · exact integrable_const 1

theorem integral_coarseLaw_scaled_length_sq (n : ℕ) (β : ℝ) (l : Link 4 n) :
    (∫c,β*length (c l)^2 ∂coarseLaw n β)=4*β := by
  rw [integral_const_mul,integral_coarseLaw_length_sq,mul_comm]

/-- Averaging against the actual coarse law does not repair an
identity-centered retained-link thermal budget. -/
theorem not_uniform_averaged_identity_centered_background (n : ℕ) (β₀ C : ℝ) :
    ∃β : ℝ,0<β ∧ β₀≤β ∧
      C<(∫c,β*length (c (0,0))^2 ∂coarseLaw n β) := by
  refine ⟨|β₀|+|C|+1,by positivity,by linarith [le_abs_self β₀,abs_nonneg C],?_⟩
  rw [integral_coarseLaw_scaled_length_sq]
  linarith [le_abs_self C,abs_nonneg C,abs_nonneg β₀]

end CoarseGaugeMoments

namespace TreeGauge
open StrongCouplingCrossing SU2WilsonBlockPilot WilsonDyadicGeometry WilsonBlockGauge
open WilsonBlockElimination CompactTransferGap

abbrev TreeUnusedLink (n : ℕ) := {l : UnusedLink 4 n // IsTree l.val}
abbrev CoTreeLink (n : ℕ) := {l : UnusedLink 4 n // ¬IsTree l.val}
abbrev Coordinates (n : ℕ) := CoarseConfig n × (TreeUnusedLink n → SU2)
abbrev Field (n : ℕ) := CoTreeLink n → SU2

/-- The original independent tree variables and the remaining free links. -/
def rawJoin (n : ℕ) : (Coordinates n × Field n) ≃ᵐ Fluctuation n :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UnusedLink 4 n => SU2)
      (fun l => IsTree l.val)).symm)

@[simp] theorem rawJoin_first (n : ℕ) (t : Coordinates n) (v : Field n) :
    (rawJoin n (t,v)).1 = t.1 := rfl

@[simp] theorem rawJoin_tree (n : ℕ) (t : Coordinates n) (v : Field n)
    (l : UnusedLink 4 n) (hl : IsTree l.val) :
    (rawJoin n (t,v)).2 l = t.2 ⟨l,hl⟩ := by
  change (if h : IsTree l.val then t.2 ⟨l,h⟩ else v ⟨l,h⟩) = _
  simp only [dite_eq_left hl]

@[simp] theorem rawJoin_cotree (n : ℕ) (t : Coordinates n) (v : Field n)
    (l : UnusedLink 4 n) (hl : ¬IsTree l.val) :
    (rawJoin n (t,v)).2 l = v ⟨l,hl⟩ := by
  change (if h : IsTree l.val then t.2 ⟨l,h⟩ else v ⟨l,h⟩) = _
  simp only [dite_eq_right hl]

@[fun_prop] theorem continuous_rawJoin (n : ℕ) : Continuous (rawJoin n) := by
  apply Continuous.prodMk
  · exact continuous_fst.fst
  · apply continuous_pi
    intro l
    change Continuous (fun p : Coordinates n × Field n =>
      if h : IsTree l.val then p.1.2 ⟨l,h⟩ else p.2 ⟨l,h⟩)
    split_ifs <;> fun_prop

theorem measurePreserving_rawJoin (n : ℕ) :
    MeasurePreserving (rawJoin n) ((volume : Measure (Coordinates n)).prod (volume : Measure (Field n)))
      (volume : Measure (Fluctuation n)) := by
  exact ((MeasurePreserving.id (volume : Measure (CoarseConfig n))).prod
    (volume_preserving_piEquivPiSubtypeProd (fun _ : UnusedLink 4 n => SU2)
      (fun l => IsTree l.val)).symm).comp volume_preserving_prodAssoc

/-- The representative with every rooted tree link equal to the identity. -/
def sectionField (n : ℕ) (c : CoarseConfig n) (v : Field n) : FineConfig n :=
  chart n (c, rawJoin n ((1,1),v))

@[fun_prop] theorem continuous_sectionField (n : ℕ) (c : CoarseConfig n) :
    Continuous (sectionField n c) := by
  exact (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp
    (continuous_const.prodMk ((continuous_rawJoin n).comp
      (continuous_const.prodMk continuous_id)))

@[simp] theorem block_sectionField (n : ℕ) (c : CoarseConfig n) (v : Field n) :
    blockField (sectionField n c v) = c := block_chart n _

@[simp] theorem sectionField_tree (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (l : Link 4 (doubleIndex n)) (hl : IsTree l) : sectionField n c v l = 1 := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · simp only [blockIndexEquiv_first, sectionField, chart_first, rawJoin_first, Pi.one_apply]
  · exact False.elim (not_isTree_second i (by simpa only [blockIndexEquiv_second] using hl))
  · simp only [blockIndexEquiv_unused] at hl ⊢
    simp only [sectionField, chart_unused,rawJoin_tree n (1,1) v j hl,Pi.one_apply]

@[simp] theorem gaugeFix_sectionField (n : ℕ) (c : CoarseConfig n) (v : Field n) :
    gaugeFix (sectionField n c v) = sectionField n c v := by
  have h := coordinateGauge_eq_one (sectionField n c v) (sectionField_tree n c v)
  change WilsonDyadicGeometry.gaugeAct _ _ = _
  rw [h]
  funext l
  simp only [WilsonDyadicGeometry.gaugeAct, Pi.one_apply,one_mul,inv_one,mul_one]


/-- Every tree-fixed configuration is recovered from its actual block and
its own co-tree coordinates. -/
theorem sectionField_restrict_of_tree (n : ℕ) (U : FineConfig n)
    (hU : ∀ l,IsTree l → U l=1) :
    sectionField n (blockField U) (fun l : CoTreeLink n=>U l.val.val)=U := by
  funext l
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|k
  · rw [blockIndexEquiv_first,hU _ (isTree_first i)]
    simp only [sectionField,chart_first,rawJoin_first,Pi.one_apply]
  · rw [blockIndexEquiv_second]
    simp only [sectionField,chart_second,rawJoin_first,Pi.one_apply,inv_one,one_mul,blockField]
    rw [hU _ (isTree_first i),one_mul]
  · rw [blockIndexEquiv_unused]
    by_cases hk : IsTree k.val
    · rw [sectionField_tree _ _ _ _ hk,hU _ hk]
    · simp only [sectionField,chart_unused,rawJoin_cotree n (1,1) _ k hk]

theorem sectionField_difference (n : ℕ) (c : CoarseConfig n) (v w : Field n)
    (l : Link 4 (doubleIndex n)) :
    sectionField n c v l*(sectionField n c w l)⁻¹=sectionField n 1 (v*w⁻¹) l := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · simp only [blockIndexEquiv_first,sectionField,chart_first,rawJoin_first,Pi.one_apply,inv_one,mul_one]
  · simp only [blockIndexEquiv_second,sectionField,chart_second,rawJoin_first,Pi.one_apply,
      inv_one,one_mul,mul_inv_cancel]
  · simp only [blockIndexEquiv_unused,sectionField,chart_unused]
    by_cases hj : IsTree j.val
    · rw [rawJoin_tree n (1,1) v j hj,rawJoin_tree n (1,1) w j hj,rawJoin_tree n (1,1) (v*w⁻¹) j hj]
      simp
    · rw [rawJoin_cotree n (1,1) v j hj,rawJoin_cotree n (1,1) w j hj,rawJoin_cotree n (1,1) (v*w⁻¹) j hj]
      rfl

def referenceField (n : ℕ) (c : CoarseConfig n) : Field n := fun l => referenceLift c l.val.val

theorem sectionField_referenceField (n : ℕ) (c : CoarseConfig n) :
    sectionField n c (referenceField n c)=referenceLift c := by
  funext l
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · simp only [blockIndexEquiv_first,sectionField,chart_first,rawJoin_first,Pi.one_apply,
      referenceLift_tree c _ (isTree_first i)]
  · have hb := congrFun (blockField_referenceLift c) i
    change referenceLift c (blockEdge i 0)*referenceLift c (blockEdge i 1)=c i at hb
    rw [referenceLift_tree c _ (isTree_first i),one_mul] at hb
    simpa only [blockIndexEquiv_second,sectionField,chart_second,rawJoin_first,
      Pi.one_apply,inv_one,one_mul] using hb.symm
  · simp only [blockIndexEquiv_unused,sectionField,chart_unused]
    by_cases hj : IsTree j.val
    · rw [rawJoin_tree n (1,1) _ j hj,referenceLift_tree c _ hj]
      rfl
    · rw [rawJoin_cotree n (1,1) _ j hj]
      rfl

@[simp] lemma referenceField_one (n : ℕ) : referenceField n 1=1 :=by
  funext l
  simp [referenceField]

@[simp] lemma sectionField_one (n : ℕ) : sectionField n 1 1=1 := by
  simpa using sectionField_referenceField n 1

/-- Exact relative coordinates multiply the reference on the right. -/
lemma sectionField_relative (n : ℕ) (c : CoarseConfig n) (v : Field n) :
    sectionField n c (v*referenceField n c)=sectionField n 1 v*referenceLift c := by
  funext l
  have h:=sectionField_difference n c (v*referenceField n c) (referenceField n c) l
  rw [mul_inv_cancel_right,sectionField_referenceField] at h
  change _=sectionField n 1 v l*referenceLift c l
  calc
    _ =(sectionField n c (v*referenceField n c) l*(referenceLift c l)⁻¹)*referenceLift c l :=by group
    _ =_ :=by rw [h]

/-- The actual rooted Wilson section obeys the nonlinear two-field estimate
at every retained coarse field, with a volume-independent constant. -/
theorem sectionField_pair_energy_le (n : ℕ) (c : CoarseConfig n) (v w : Field n) :
    (∑ l, length (sectionField n c v l * (sectionField n c w l)⁻¹)^2) ≤
      6553600 * ∑ p : Plaquette 4 (doubleIndex n),
        length (holonomy (fun i => sectionField n c v (linkAt p i)) *
          (holonomy (fun i => sectionField n c w (linkAt p i)))⁻¹)^2 := by
  exact rooted_pair_energy_le length length_conjugate _ _
    (sectionField_tree n c v) (sectionField_tree n c w)
    ((block_sectionField n c v).trans (block_sectionField n c w).symm)

open scoped Matrix.Norms.Frobenius in
/-- Coercivity of the holonomy differential on the actual Wilson integration
fiber. The retained field is arbitrary and every matrix norm is Frobenius. -/
theorem sectionField_tangent_energy_le (n : ℕ) (c : CoarseConfig n) (v : ℝ → Field n)
    (A : Link 4 (doubleIndex n) → Matrix (Fin 2) (Fin 2) ℂ)
    (B : Plaquette 4 (doubleIndex n) → Matrix (Fin 2) (Fin 2) ℂ)
    (hA : ∀ l, HasDerivAt (fun t => (sectionField n c (v t) l).val) (A l) 0)
    (hB : ∀ p, HasDerivAt (fun t =>
      (holonomy (fun i => sectionField n c (v t) (linkAt p i))).val) (B p) 0) :
    (∑ l, ‖A l‖^2) ≤ 6553600 * ∑ p, ‖B p‖^2 := by
  exact rooted_tangent_energy_le n (fun t => sectionField n c (v t)) A B
    (fun t => sectionField_tree n c (v t))
    (fun t => (block_sectionField n c (v t)).trans (block_sectionField n c (v 0)).symm) hA hB

def treeGauge (n : ℕ) (t : Coordinates n) : Site 4 (doubleIndex n) → SU2 :=
  coordinateGauge (chart n (1,rawJoin n (t,1)))

theorem coordinateGauge_chart (n : ℕ) (c : CoarseConfig n) (t : Coordinates n) (v : Field n) :
    coordinateGauge (chart n (c,rawJoin n (t,v))) = treeGauge n t := by
  apply coordinateGauge_congr
  intro l hl
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · simp only [blockIndexEquiv_first, chart_first, rawJoin_first]
  · exact False.elim (not_isTree_second i (by simpa only [blockIndexEquiv_second] using hl))
  · simp only [blockIndexEquiv_unused] at hl ⊢
    simp only [chart_unused, rawJoin_tree n t v j hl, rawJoin_tree n t 1 j hl]

@[fun_prop] theorem continuous_treeGauge (n : ℕ) (x : Site 4 (doubleIndex n)) :
    Continuous (fun t => treeGauge n t x) := by
  exact (continuous_coordinateGauge x).comp
    ((PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp
      (continuous_const.prodMk ((continuous_rawJoin n).comp
        (continuous_id.prodMk continuous_const))))

/-- For fixed tree coordinates this is a product of left and right Haar translations. -/
def cotreeShift (n : ℕ) (t : Coordinates n) (v : Field n) : Field n :=
  fun l => treeGauge n t l.val.val.1 * v l *
    (treeGauge n t (l.val.val.1 + step l.val.val.2))⁻¹

@[fun_prop] theorem continuous_cotreeShift (n : ℕ) :
    Continuous (Function.uncurry (cotreeShift n)) := by
  apply continuous_pi
  intro l
  exact (((continuous_treeGauge n _).comp continuous_fst).mul
    ((continuous_apply l).comp continuous_snd)).mul
      ((continuous_treeGauge n _).comp continuous_fst).inv

theorem measurePreserving_cotreeShift (n : ℕ) (t : Coordinates n) :
    MeasurePreserving (cotreeShift n t) (volume : Measure (Field n)) volume := by
  exact measurePreserving_pi (fun _ => (volume : Measure SU2)) (fun _ => volume)
    (fun l => (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _))

/-- Only the co-tree variables are translated; the original tree coordinates
are retained. Their dependence therefore does not change product Haar. -/
theorem measurePreserving_shift (n : ℕ) :
    MeasurePreserving (fun p : Coordinates n × Field n => (p.1,cotreeShift n p.1 p.2))
      ((volume : Measure (Coordinates n)).prod (volume : Measure (Field n)))
      ((volume : Measure (Coordinates n)).prod (volume : Measure (Field n))) := by
  exact (MeasurePreserving.id (volume : Measure (Coordinates n))).skew_product
    (continuous_cotreeShift n).measurable
    (ae_of_all _ fun t => (measurePreserving_cotreeShift n t).map_eq)

/-- The rooted representative stores each retained coarse product in its
second link, exactly and for every retained field. -/
theorem gaugeFix_chart_second (n : ℕ) (c : CoarseConfig n) (f : Fluctuation n)
    (l : Link 4 n) : gaugeFix (chart n (c,f)) (blockEdge l 1) = c l := by
  have h := congrFun (block_gaugeFix (chart n (c,f))) l
  rw [block_chart] at h
  change gaugeFix (chart n (c,f)) (blockEdge l 0) *
    gaugeFix (chart n (c,f)) (blockEdge l 1) = c l at h
  simpa only [gaugeFix_tree _ _ (isTree_first l),one_mul] using h

theorem gaugeFix_chart (n : ℕ) (c : CoarseConfig n) (t : Coordinates n) (v : Field n) :
    gaugeFix (chart n (c,rawJoin n (t,v))) = sectionField n c (cotreeShift n t v) := by
  funext l
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · rw [blockIndexEquiv_first, gaugeFix_tree _ _ (isTree_first i)]
    simp only [sectionField, chart_first, rawJoin_first, Pi.one_apply]
  · rw [blockIndexEquiv_second]
    have hb := gaugeFix_chart_second n c (rawJoin n (t,v)) i
    simpa only [sectionField, chart_second, rawJoin_first, Pi.one_apply, inv_one, one_mul] using hb
  · rw [blockIndexEquiv_unused]
    by_cases hj : IsTree j.val
    · rw [gaugeFix_tree _ _ hj]
      simp [sectionField, rawJoin_tree n (1,1) _ j hj]
    · change WilsonDyadicGeometry.gaugeAct _ _ j.val = _
      rw [coordinateGauge_chart]
      simp only [WilsonDyadicGeometry.gaugeAct, chart_unused, rawJoin_cotree n t v j hj,
        sectionField, rawJoin_cotree n (1,1) _ j hj, cotreeShift]

/-- Exact Haar reduction of the field-dependent gauge fixing. The tree
coordinates are integrated out only after the measure-preserving skew product. -/
theorem integral_gaugeFix (n : ℕ) (c : CoarseConfig n) (F : C(FineConfig n, ℝ)) :
    (∫ f : Fluctuation n, F (gaugeFix (chart n (c,f)))) =
      ∫ v : Field n, F (sectionField n c v) := by
  rw [← (measurePreserving_rawJoin n).integral_comp'
    (fun f => F (gaugeFix (chart n (c,f))))]
  change (∫ p : Coordinates n × Field n, F (gaugeFix
    (chart n (c,rawJoin n (p.1,p.2)))) ∂volume.prod volume) = _
  simp_rw [gaugeFix_chart]
  let H : C(Coordinates n × Field n, ℝ) :=
    ⟨fun p => F (sectionField n c p.2), F.continuous.comp
      ((continuous_sectionField n c).comp continuous_snd)⟩
  have hm := measurePreserving_shift n
  have hi := integral_map_of_stronglyMeasurable
    (μ := (volume : Measure (Coordinates n)).prod (volume : Measure (Field n))) hm.measurable H.continuous.stronglyMeasurable
  rw [hm.map_eq] at hi
  change (∫ p, H (p.1,cotreeShift n p.1 p.2) ∂volume.prod volume) = _
  rw [← hi]
  change (∫ p : Coordinates n × Field n, (fun v => F (sectionField n c v)) p.2
    ∂volume.prod volume) = _
  simpa using (integral_fun_snd (μ := (volume : Measure (Coordinates n)))
    (ν := (volume : Measure (Field n))) (fun v => F (sectionField n c v)))

/-- Gauge-invariant observables have the same integral on the rooted section.
The retained field is arbitrary and the full group-valued density can be included. -/
theorem integral_invariant (n : ℕ) (c : CoarseConfig n) (F : C(FineConfig n, ℝ))
    (hF : ∀ (g : Site 4 (doubleIndex n) → SU2) U,
      F (WilsonDyadicGeometry.gaugeAct g U) = F U) :
    (∫ f : Fluctuation n, F (chart n (c,f))) = ∫ v : Field n, F (sectionField n c v) := by
  have h := integral_gaugeFix n c F
  simpa only [gaugeFix, hF] using h

/-- The exact generated Wilson weight on the co-tree section. -/
def reducedWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) : C(Field n, ℝ) :=
  ⟨fun v => fineDensity n β (sectionField n c v),
    (fineDensity n β).continuous.comp (continuous_sectionField n c)⟩

theorem reducedWeight_pos (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    ∀ v, 0 < reducedWeight n β c v := fun v => fineDensity_pos n β (sectionField n c v)

theorem integral_reducedWeight (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    (∫ v, reducedWeight n β c v) = coarseDensity n β c :=
  (integral_invariant n c (fineDensity n β) (fineDensity_gauge n β)).symm

/-- Haar gauge reduction keeps the original conditional normalizer exactly. -/
def reducedLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) : Measure (Field n) :=
  normalizedLaw volume (reducedWeight n β c)

instance (n : ℕ) (β : ℝ) (c : CoarseConfig n) : IsProbabilityMeasure (reducedLaw n β c) :=
  isProbabilityMeasure_normalizedLaw volume (reducedWeight n β c) (reducedWeight_pos n β c)

theorem reducedLaw_eq (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    reducedLaw n β c = volume.withDensity
      (fun v => ENNReal.ofReal (fineDensity n β (sectionField n c v) / coarseDensity n β c)) := by
  unfold reducedLaw normalizedLaw
  rw [integral_reducedWeight]
  rfl

def restrictMark (n : ℕ) (c : CoarseConfig n) (F : C(FineConfig n, ℝ)) : C(Field n, ℝ) :=
  ⟨fun v => F (sectionField n c v), F.continuous.comp (continuous_sectionField n c)⟩

/-- Normalized conditional Wilson expectations agree with the rooted Haar law. -/
theorem integral_conditional_invariant (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (F : C(FineConfig n, ℝ))
    (hF : ∀ (g : Site 4 (doubleIndex n) → SU2) U,
      F (WilsonDyadicGeometry.gaugeAct g U) = F U) :
    (∫ f, F (chart n (c,f)) ∂conditionalLaw n β c) =
      ∫ v, F (sectionField n c v) ∂reducedLaw n β c := by
  rw [integral_conditionalLaw]
  rw [show (∫ v, F (sectionField n c v) ∂reducedLaw n β c) =
      expectation volume (reducedWeight n β c) (restrictMark n c F) from
    integral_normalizedLaw volume (reducedWeight n β c) (reducedWeight_pos n β c) (restrictMark n c F)]
  change (∫ f : Fluctuation n, fineDensity n β (chart n (c,f)) * F (chart n (c,f))) /
      coarseDensity n β c = _
  unfold WilsonBlockElimination.expectation
  rw [integral_reducedWeight]
  congr 1
  exact integral_invariant n c (fineDensity n β * F)
    (fun g U => by simp only [ContinuousMap.mul_apply, fineDensity_gauge, hF])

/-- The actual conditional covariance is unchanged by removal of the redundant
coordinates. Both sides use the full normalized Wilson weight. -/
theorem covariance_conditional_invariant (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (F G : C(FineConfig n, ℝ))
    (hF : ∀ (g : Site 4 (doubleIndex n) → SU2) U,
      F (WilsonDyadicGeometry.gaugeAct g U) = F U)
    (hG : ∀ (g : Site 4 (doubleIndex n) → SU2) U,
      G (WilsonDyadicGeometry.gaugeAct g U) = G U) :
    ProbabilityTheory.covariance (fun f => F (chart n (c,f)))
      (fun f => G (chart n (c,f))) (conditionalLaw n β c) =
    ProbabilityTheory.covariance (restrictMark n c F) (restrictMark n c G) (reducedLaw n β c) := by
  unfold ProbabilityTheory.covariance
  rw [integral_conditional_invariant n β c F hF, integral_conditional_invariant n β c G hG]
  let a := ∫ v, F (sectionField n c v) ∂reducedLaw n β c
  let b := ∫ v, G (sectionField n c v) ∂reducedLaw n β c
  let H : C(FineConfig n, ℝ) := (F - ContinuousMap.const _ a) * (G - ContinuousMap.const _ b)
  exact integral_conditional_invariant n β c H
    (fun g U => by simp only [H, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, hF, hG])

open StrongCouplingCrossing SU2WilsonBlockPilot WilsonDyadicGeometry WilsonBlockGauge
open WilsonBlockElimination CompactTransferGap
open Mettapedia.ProbabilityTheory.ConditionalMoments

/-- Gauge-reduced coordinates, with the redundant tree variables integrated
through the exact Haar-preserving triangular change of coordinates. -/
def rootedCoordinates (n : ℕ) (f : Fluctuation n) : Field n :=
  cotreeShift n ((rawJoin n).symm f).1 ((rawJoin n).symm f).2

lemma continuous_rawJoin_symm (n : ℕ) : Continuous (rawJoin n).symm := by
  change Continuous (fun f : Fluctuation n => ((f.1,fun l : TreeUnusedLink n => f.2 l.val),
    fun l : CoTreeLink n => f.2 l.val))
  fun_prop

lemma continuous_rootedCoordinates (n : ℕ) : Continuous (rootedCoordinates n) :=
  (continuous_cotreeShift n).comp (continuous_rawJoin_symm n)

lemma measurePreserving_rootedCoordinates (n : ℕ) :
    MeasurePreserving (rootedCoordinates n) (volume : Measure (Fluctuation n)) (volume : Measure (Field n)) := by
  have h := ((measurePreserving_snd (μ:= (volume : Measure (Coordinates n)))
    (ν:= (volume : Measure (Field n)))).comp (measurePreserving_shift n)).comp (measurePreserving_rawJoin n).symm
  exact h

lemma sectionField_rootedCoordinates (n : ℕ) (c : CoarseConfig n) (f : Fluctuation n) :
    sectionField n c (rootedCoordinates n f)=gaugeFix (chart n (c,f)) := by
  have h := gaugeFix_chart n c ((rawJoin n).symm f).1 ((rawJoin n).symm f).2
  simpa only [rootedCoordinates,Prod.mk.eta,MeasurableEquiv.apply_symm_apply] using h.symm

lemma reducedWeight_rootedCoordinates (n : ℕ) (β : ℝ) (c : CoarseConfig n) (f : Fluctuation n) :
    reducedWeight n β c (rootedCoordinates n f)=fineDensity n β (chart n (c,f)) := by
  change fineDensity n β (sectionField n c (rootedCoordinates n f))=_
  rw [sectionField_rootedCoordinates]
  exact fineDensity_gauge n β (coordinateGauge (chart n (c,f))) (chart n (c,f))

/-- Exact normalized gauge reduction for every measurable field event. -/
theorem measurePreserving_rooted_conditionalLaw (n : ℕ) (β : ℝ) (c : CoarseConfig n) :
    MeasurePreserving (rootedCoordinates n) (conditionalLaw n β c) (reducedLaw n β c) := by
  have h := measurePreserving_tilted_measurable (measurePreserving_rootedCoordinates n)
    (fun v => Real.log (reducedWeight n β c v)) (reducedWeight n β c).continuous.measurable.log
  have he : (fun v => Real.log (reducedWeight n β c v)) ∘ rootedCoordinates n=
      (fun f => logFiberDensity n β (c,f)) := by
    funext f
    simp only [Function.comp_apply,reducedWeight_rootedCoordinates,logFiberDensity]
  rw [he,←conditionalLaw_eq_tilted_logFiberDensity] at h
  rw [reducedLaw,normalizedLaw_eq_tilted_log _ _ (reducedWeight_pos n β c)]
  exact h


end TreeGauge

namespace SkeletonGauge
open WilsonBlockGauge

abbrev Field (n : ℕ) := UnusedLink 4 n → SU2

def sectionField (n : ℕ) (c : CoarseConfig n) (v : Field n) : FineConfig n :=
  chart n (c,(1,v))

@[fun_prop] theorem continuous_sectionField (n : ℕ) (c : CoarseConfig n) :
    Continuous (sectionField n c) := by
  exact (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))

theorem integral_section_gaugeFix (n : ℕ) (c : CoarseConfig n) (F : C(FineConfig n,ℝ)) :
    (∫ v : Field n, F (gaugeFix (sectionField n c v))) =
      ∫ v : TreeGauge.Field n, F (TreeGauge.sectionField n c v) := by
  rw [← (volume_preserving_piEquivPiSubtypeProd (fun _ : UnusedLink 4 n => SU2)
    (fun l => IsTree l.val)).symm.integral_comp' (fun v => F (gaugeFix (sectionField n c v)))]
  change (∫ p : (TreeGauge.TreeUnusedLink n → SU2) × TreeGauge.Field n,
    F (gaugeFix (chart n (c,TreeGauge.rawJoin n ((1,p.1),p.2)))) ∂volume.prod volume) = _
  simp_rw [TreeGauge.gaugeFix_chart]
  have harg : Continuous (fun p : (TreeGauge.TreeUnusedLink n → SU2) × TreeGauge.Field n =>
      (((1:CoarseConfig n),p.1),p.2)) := by fun_prop
  have hs := (TreeGauge.continuous_cotreeShift n).comp harg
  have hc : Continuous (fun p : (TreeGauge.TreeUnusedLink n → SU2) × TreeGauge.Field n =>
      F (TreeGauge.sectionField n c (TreeGauge.cotreeShift n (1,p.1) p.2))) :=
    F.continuous.comp ((TreeGauge.continuous_sectionField n c).comp hs)
  rw [integral_prod _ (IntegralKernel.integrable_continuous_fun _ hc)]
  have he (t : TreeGauge.TreeUnusedLink n → SU2) :
      (∫ v, F (TreeGauge.sectionField n c (TreeGauge.cotreeShift n (1,t) v))) =
        ∫ v, F (TreeGauge.sectionField n c v) := by
    have hm := TreeGauge.measurePreserving_cotreeShift n (1,t)
    have h := integral_map_of_stronglyMeasurable (μ := (volume : Measure (TreeGauge.Field n)))
      hm.measurable (F.continuous.comp (TreeGauge.continuous_sectionField n c)).stronglyMeasurable
    rw [hm.map_eq] at h
    exact h.symm
  simp_rw [he]
  simp

/-- Gauge-invariant marks can pin all coarse skeleton links without changing
any Haar normalization or deleting the unused-link interactions. -/
theorem integral_section_invariant (n : ℕ) (c : CoarseConfig n) (F : C(FineConfig n,ℝ))
    (hF : ∀ (g : Site 4 (doubleIndex n) → SU2) U, F (WilsonDyadicGeometry.gaugeAct g U)=F U) :
    (∫ f : Fluctuation n, F (chart n (c,f))) = ∫ v : Field n, F (sectionField n c v) := by
  rw [TreeGauge.integral_invariant n c F hF]
  have h := integral_section_gaugeFix n c F
  simpa only [gaugeFix,hF] using h.symm

/-- Pin both links of every retained pair, leaving every unused link explicit. -/
def pin (n : ℕ) (U : FineConfig n) : FineConfig n := sectionField n 1 (fun l => U l.val)

@[fun_prop] theorem continuous_pin (n : ℕ) : Continuous (pin n) := by
  apply (continuous_sectionField n 1).comp
  fun_prop

theorem pin_apply (n : ℕ) (U : FineConfig n) (l : Link 4 (doubleIndex n)) :
    pin n U l = if l ∈ Set.range (blockPair (d := 4) (n := n)) then 1 else U l := by
  obtain ⟨j,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases j with (j | j) | j
  · have h : blockEdge j 0 ∈ Set.range (blockPair (d := 4) (n := n)) := ⟨.inl j,rfl⟩
    simp only [blockIndexEquiv_first,pin,sectionField,chart_first,Pi.one_apply,h,ite_true]
  · have h : blockEdge j 1 ∈ Set.range (blockPair (d := 4) (n := n)) := ⟨.inr j,rfl⟩
    simp only [blockIndexEquiv_second,pin,sectionField,chart_second,Pi.one_apply,inv_one,one_mul,h,ite_true]
  · simp only [blockIndexEquiv_unused,pin,sectionField,chart_unused,j.property,ite_false]

theorem integral_pin (n : ℕ) (F : C(FineConfig n,ℝ)) :
    (∫ U : FineConfig n, F (pin n U)) = ∫ v : Field n, F (sectionField n 1 v) := by
  rw [← (measurePreserving_chart n).integral_comp' (fun U => F (pin n U))]
  change (∫ p : CoarseConfig n × Fluctuation n,
    F (sectionField n 1 (fun l : UnusedLink 4 n => chart n p l.val)) ∂volume.prod volume) = _
  simp_rw [chart_unused]
  change (∫ p : CoarseConfig n × Fluctuation n, F (sectionField n 1 p.2.2) ∂volume.prod volume) = _
  rw [integral_fun_snd (fun f : Fluctuation n => F (sectionField n 1 f.2))]
  simp only [probReal_univ,one_smul]
  change (∫ p : CoarseConfig n × Field n, F (sectionField n 1 p.2) ∂volume.prod volume) = _
  rw [integral_fun_snd (fun v : Field n => F (sectionField n 1 v))]
  simp

/-- Exact equality between the constrained fiber and the pinned full product
integral for gauge-invariant observables. -/
theorem integral_pin_invariant (n : ℕ) (F : C(FineConfig n,ℝ))
    (hF : ∀ (g : Site 4 (doubleIndex n) → SU2) U, F (WilsonDyadicGeometry.gaugeAct g U)=F U) :
    (∫ f : Fluctuation n, F (chart n (1,f))) = ∫ U : FineConfig n, F (pin n U) := by
  rw [integral_pin,integral_section_invariant n 1 F hF]

theorem integral_pin_density (n : ℕ) (β : ℝ) :
    (∫ U : FineConfig n, fineDensity n β (pin n U)) = coarseDensity n β 1 := by
  exact (integral_pin_invariant n (fineDensity n β) (fineDensity_gauge n β)).symm

/-- Pinned Wilson expectations retain the exact conditional normalizer. -/
theorem integral_conditional_pin (n : ℕ) (β : ℝ) (F : C(FineConfig n,ℝ))
    (hF : ∀ (g : Site 4 (doubleIndex n) → SU2) U, F (WilsonDyadicGeometry.gaugeAct g U)=F U) :
    (∫ f, F (chart n (1,f)) ∂conditionalLaw n β 1) =
      (∫ U : FineConfig n, fineDensity n β (pin n U) * F (pin n U)) /
        (∫ U : FineConfig n, fineDensity n β (pin n U)) := by
  rw [integral_conditionalLaw,integral_pin_density]
  change (∫ f : Fluctuation n, fineDensity n β (chart n (1,f)) * F (chart n (1,f))) /
    coarseDensity n β 1 = _
  congr 1
  exact integral_pin_invariant n (fineDensity n β * F)
    (fun g U => by simp only [ContinuousMap.mul_apply,fineDensity_gauge,hF])

end SkeletonGauge



variable {n : ℕ}

open SU2BoundaryResponse

/-- Coarse rotations lift to the second half of each ordered path. -/
def liftPatch (S : Finset (Link 4 n)) : Finset (Link 4 (doubleIndex n)) :=
  S.image (fun l ↦ blockEdge l 1)

@[simp] theorem mem_liftPatch_second (S : Finset (Link 4 n)) (l : Link 4 n) :
    blockEdge l 1 ∈ liftPatch S ↔ l ∈ S := by
  constructor
  · rintro h
    obtain ⟨k, hk, he⟩ := mem_image.mp h
    have hkl := congrArg Prod.fst (@blockEdge_injective 4 n (k, 1) (l, 1) he)
    change k = l at hkl
    exact hkl ▸ hk
  · intro h
    exact mem_image.mpr ⟨l, h, rfl⟩

@[simp] theorem not_mem_liftPatch_first (S : Finset (Link 4 n)) (l : Link 4 n) :
    blockEdge l 0 ∉ liftPatch S := by
  rintro h
  obtain ⟨k, _, he⟩ := mem_image.mp h
  have hf := congrArg Prod.snd (@blockEdge_injective 4 n (k, 1) (l, 0) he)
  exact (by decide : (1 : Fin 2) ≠ 0) hf

@[simp] theorem not_mem_liftPatch_unused (S : Finset (Link 4 n)) (l : UnusedLink 4 n) :
    l.val ∉ liftPatch S := by
  rintro h
  obtain ⟨k, _, he⟩ := mem_image.mp h
  exact l.property ⟨.inr k, he⟩

@[simp] theorem card_liftPatch (S : Finset (Link 4 n)) : (liftPatch S).card = S.card := by
  apply card_image_of_injective
  intro l k h
  exact congrArg Prod.fst (@blockEdge_injective 4 n (l, 1) (k, 1) h)

def liftFrame (q : CoarseConfig n) (f : Fluctuation n) : FineConfig n :=
  fun l ↦ match (blockIndexEquiv 4 n).symm l with
    | .inl (.inr k) => (f.1 k)⁻¹ * q k
    | _ => 1

@[simp] theorem liftFrame_second (q : CoarseConfig n) (f : Fluctuation n) (l : Link 4 n) :
    liftFrame q f (blockEdge l 1) = (f.1 l)⁻¹ * q l := by
  rw [← blockIndexEquiv_second]
  simp only [liftFrame, Equiv.symm_apply_apply]

theorem continuous_liftFrame (q : CoarseConfig n) : Continuous (liftFrame q) := by
  apply continuous_pi
  intro l
  dsimp only [liftFrame]
  split
  · exact (((continuous_apply _).comp continuous_fst).inv).mul continuous_const
  · exact continuous_const

theorem chart_boundaryCurve (S : Finset (Link 4 n)) (q c : CoarseConfig n)
    (f : Fluctuation n) (t : ℝ) :
    chart n (boundaryCurve S q c t, f) =
      boundaryCurve (liftPatch S) (liftFrame q f) (chart n (c, f)) t := by
  funext l
  obtain ⟨s, rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i | i) | j
  · rw [blockIndexEquiv_first, chart_first]
    simp only [boundaryCurve, not_mem_liftPatch_first, ↓reduceIte, chart_first]
  · rw [blockIndexEquiv_second, chart_second]
    simp only [boundaryCurve, mem_liftPatch_second, chart_second, liftFrame_second]
    by_cases h : i ∈ S
    · simp only [h, ↓reduceIte, rotationPerturbation]
      group
    · simp only [h, ↓reduceIte]
  · rw [blockIndexEquiv_unused, chart_unused]
    simp only [boundaryCurve, not_mem_liftPatch_unused, ↓reduceIte, chart_unused]


open WilsonConditionalProjection.PairedHaar SU2BoundaryResponse

theorem retainedSupport_plaquette (p : Plaquette 4 (doubleIndex n)) :
    retainedSupport (blockIndexEquiv 4 n) (support p) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro l hl
  obtain ⟨h0, h1⟩ := (mem_retainedSupport _ _ _).mp hl
  rw [blockIndexEquiv_first] at h0
  rw [blockIndexEquiv_second] at h1
  exact no_blockPair_in_support p l ⟨h0, h1⟩

theorem blocked_plaquetteTrace_eq_zero (p : Plaquette 4 (doubleIndex n)) :
    PairedLinks.blockedDensity (volume : Measure SU2) (blockIndexEquiv 4 n) (plaquetteTrace p) = 0 :=
  blockedDensity_eq_zero volume (blockIndexEquiv 4 n) (support p) (plaquetteTrace p)
    (plaquetteTrace_local p) (integral_plaquetteTrace_zero p) (retainedSupport_plaquette p)

def retainedWilsonObservable (p : Plaquette 4 n) : C(FineConfig n, ℝ) :=
  (plaquetteTrace p).comp (PairedLinks.blockMap (blockIndexEquiv 4 n))

@[simp] theorem projected_retainedWilsonObservable (β : ℝ) (p : Plaquette 4 n) :
    projected n β (retainedWilsonObservable p) = plaquetteTrace p :=
  projected_blockObservable n β (plaquetteTrace p)

theorem projected_retainedWilsonObservable_ne_zero (β : ℝ) (p : Plaquette 4 n) :
    projected n β (retainedWilsonObservable p) ≠ 0 := by
  intro h
  have he := congrArg (fun F : C(CoarseConfig n, ℝ) ↦ F (fun _ ↦ 1)) h
  rw [projected_retainedWilsonObservable, plaquetteTrace_one] at he
  norm_num at he

theorem integral_retainedWilsonObservable_zero (p : Plaquette 4 n) :
    (∫ U, retainedWilsonObservable p U) = 0 := by
  have hm := measurePreserving_blockField n
  have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure (FineConfig n)))
    hm.measurable (plaquetteTrace p).continuous.stronglyMeasurable
  rw [hm.map_eq] at hi
  exact hi.symm.trans (integral_plaquetteTrace_zero p)

def rectangleSupport (p : Plaquette 4 n) : Finset (Link 4 (doubleIndex n)) :=
  (support p).biUnion (fun l ↦ {blockEdge l 0, blockEdge l 1})

theorem retainedWilsonObservable_local (p : Plaquette 4 n) :
    WilsonLocalResponse.DependsOn (rectangleSupport p) (retainedWilsonObservable p) := by
  intro U V h
  apply plaquetteTrace_local p
  intro l hl
  change U (blockEdge l 0) * U (blockEdge l 1) = V (blockEdge l 0) * V (blockEdge l 1)
  rw [h _ (mem_biUnion.mpr ⟨l, hl, by simp⟩), h _ (mem_biUnion.mpr ⟨l, hl, by simp⟩)]

theorem plaquetteTrace_gauge (p : Plaquette 4 n) (g : Site 4 n → SU2) (U : CoarseConfig n) :
    plaquetteTrace p (WilsonDyadicGeometry.gaugeAct g U) = plaquetteTrace p U := by
  change SU2WilsonBlockIntegration.traceScore (holonomy (fun i ↦
    WilsonDyadicGeometry.gaugeAct g U (linkAt p i))) = _
  rw [holonomy_gaugeAct, SU2WilsonBlockIntegration.traceScore_eq_potential_sub_one]
  change _ = SU2WilsonBlockIntegration.traceScore _
  rw [SU2WilsonBlockIntegration.traceScore_eq_potential_sub_one]
  exact congrArg (fun x : ℝ ↦ x - 1)
    ((specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant (g p.1) _)

theorem retainedWilsonObservable_gauge (p : Plaquette 4 n)
    (g : Site 4 (doubleIndex n) → SU2) (U : FineConfig n) :
    retainedWilsonObservable p (WilsonDyadicGeometry.gaugeAct g U) = retainedWilsonObservable p U := by
  change plaquetteTrace p (blockField (WilsonDyadicGeometry.gaugeAct g U)) = plaquetteTrace p (blockField U)
  rw [blockField_gaugeAct]
  exact plaquetteTrace_gauge p _ _

theorem blocked_wilsonInteraction_zero (n : ℕ) (β : ℝ) :
    blockedInteraction (volume : Measure SU2) (WilsonDyadicGeometry.blockIndexEquiv 4 n)
      (wilsonInteraction (WilsonDyadicGeometry.doubleIndex n) β) = 0 := by
  funext T
  unfold blockedInteraction regroupInteraction
  apply Finset.sum_eq_zero
  intro S _
  change (blockedDensityLinear (volume : Measure SU2) (WilsonDyadicGeometry.blockIndexEquiv 4 n))
    (∑ p ∈ univ.filter (fun p : Plaquette 4 (WilsonDyadicGeometry.doubleIndex n) ↦ support p = S),
      (-β) • plaquetteTrace p) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [map_smul]
  change (-β) • WilsonBlockElimination.PairedLinks.blockedDensity
    (volume : Measure SU2) (WilsonDyadicGeometry.blockIndexEquiv 4 n) (plaquetteTrace p) = 0
  rw [blocked_plaquetteTrace_eq_zero, smul_zero]

/-! The dependency geometry for integration uses the independent fluctuation
coordinates. Both halves of a coarse link share one such coordinate. -/

abbrev FluctuationLink (n : ℕ) := Link 4 n ⊕ UnusedLink 4 n

instance fluctuationFintype (n : ℕ) : Fintype (FluctuationLink n) :=
  inferInstanceAs (Fintype (Link 4 n ⊕ UnusedLink 4 n))

instance fluctuationPseudoMetricSpace (n : ℕ) : PseudoMetricSpace (FluctuationLink n) :=
  PseudoMetricSpace.induced (fluctuationRepresentative (blockIndexEquiv 4 n)) inferInstance

def fluctuationPlaquetteSupport {n : ℕ} (p : Plaquette 4 (doubleIndex n)) : Finset (FluctuationLink n) :=
  fluctuationSupport (blockIndexEquiv 4 n) (support p)

theorem fluctuationPlaquetteSupport_nonempty {n : ℕ} (p : Plaquette 4 (doubleIndex n)) :
    (fluctuationPlaquetteSupport p).Nonempty := fluctuationSupport_nonempty _ (support_nonempty p)

theorem card_fluctuationPlaquetteSupport_le {n : ℕ} (p : Plaquette 4 (doubleIndex n)) :
    (fluctuationPlaquetteSupport p).card ≤ 4 := (card_fluctuationSupport_le _ _).trans (card_support_le p)

theorem dist_fluctuationRepresentative_le {n : ℕ} (x : Link 4 (doubleIndex n)) :
    dist x (fluctuationRepresentative (blockIndexEquiv 4 n) (fluctuationIndex (blockIndexEquiv 4 n) x)) ≤ 1 := by
  obtain ⟨s, rfl⟩ := (blockIndexEquiv 4 n).surjective x
  rcases s with (i | i) | j
  · change dist ((blockIndexEquiv 4 n) (.inl (.inl i)))
      (fluctuationRepresentative (blockIndexEquiv 4 n)
        (fluctuationIndex (blockIndexEquiv 4 n) ((blockIndexEquiv 4 n) (.inl (.inl i))))) ≤ 1
    rw [fluctuationIndex_first]
    simp only [fluctuationRepresentative, dist_self]
    norm_num
  · change dist ((blockIndexEquiv 4 n) (.inl (.inr i)))
      (fluctuationRepresentative (blockIndexEquiv 4 n)
        (fluctuationIndex (blockIndexEquiv 4 n) ((blockIndexEquiv 4 n) (.inl (.inr i))))) ≤ 1
    rw [fluctuationIndex_second]
    simp only [fluctuationRepresentative, blockIndexEquiv_first, blockIndexEquiv_second]
    rw [dist_comm]
    exact dist_blockEdge_halves_le i
  · change dist ((blockIndexEquiv 4 n) (.inr j))
      (fluctuationRepresentative (blockIndexEquiv 4 n)
        (fluctuationIndex (blockIndexEquiv 4 n) ((blockIndexEquiv 4 n) (.inr j)))) ≤ 1
    rw [fluctuationIndex_unused]
    simp only [fluctuationRepresentative, dist_self]
    norm_num

theorem diam_fluctuationPlaquetteSupport_le {n : ℕ} (p : Plaquette 4 (doubleIndex n)) :
    polymerDiam (fluctuationPlaquetteSupport p) ≤ 3 := by
  have h := diam_fluctuationSupport_le (blockIndexEquiv 4 n) (by norm_num : (0 : ℝ) ≤ 1)
    dist_fluctuationRepresentative_le (support p)
  exact h.trans (by linarith [diam_support_le p])

set_option maxHeartbeats 400000 in
theorem card_incident_fluctuationPlaquetteSupport_le (n : ℕ) (y : FluctuationLink n) :
    ((univ : Finset (Plaquette 4 (doubleIndex n))).filter
      (fun p ↦ y ∈ fluctuationPlaquetteSupport p)).card ≤ 128 := by
  have hD (x : Link 4 (doubleIndex n)) :
      ((univ : Finset (Plaquette 4 (doubleIndex n))).filter (fun p ↦ x ∈ support p)).card ≤ 64 := by
    exact card_incident_le 4 (doubleIndex n) x
  have hh := card_incident_fluctuationSupport_le (Pl := Plaquette 4 (doubleIndex n))
    (D := 64) (blockIndexEquiv 4 n) support hD y
  convert hh using 1
  congr 1
  unfold fluctuationPlaquetteSupport
  congr 1

/-! A pair of scale changes has independent coordinates from both fibers.
The representatives live on the original lattice, so separation is measured
before either elimination. -/

abbrev TwoFluctuationLink (n : ℕ) := FluctuationLink (doubleIndex n) ⊕ FluctuationLink n

instance twoFluctuationPseudoMetricSpace (n : ℕ) : PseudoMetricSpace (TwoFluctuationLink n) :=
  PseudoMetricSpace.induced
    (twoFluctuationRepresentative (blockIndexEquiv 4 (doubleIndex n)) (blockIndexEquiv 4 n)) inferInstance

theorem dist_second_outerRepresentative_le {n : ℕ} (i : Link 4 (doubleIndex n)) :
    dist ((blockIndexEquiv 4 (doubleIndex n)) (.inl (.inr i)))
      ((blockIndexEquiv 4 (doubleIndex n)) (.inl (.inl
        (fluctuationRepresentative (blockIndexEquiv 4 n) (fluctuationIndex (blockIndexEquiv 4 n) i))))) ≤ 3 := by
  simp only [blockIndexEquiv_first, blockIndexEquiv_second]
  let v := fluctuationRepresentative (blockIndexEquiv 4 n) (fluctuationIndex (blockIndexEquiv 4 n) i)
  change dist (blockEdge i 1) (blockEdge v 0) ≤ 3
  have ht := dist_triangle (blockEdge i 1) (blockEdge i 0) (blockEdge v 0)
  rw [dist_blockEdge_zero, dist_comm (blockEdge i 1) (blockEdge i 0)] at ht
  have hs : dist i v ≤ 1 := dist_fluctuationRepresentative_le i
  linarith [dist_blockEdge_halves_le i]

def twoFluctuationPlaquetteSupport {n : ℕ} (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    Finset (TwoFluctuationLink n) :=
  twoFluctuationSupport (blockIndexEquiv 4 (doubleIndex n)) (blockIndexEquiv 4 n) (support p)

theorem twoFluctuationPlaquetteSupport_nonempty {n : ℕ}
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) : (twoFluctuationPlaquetteSupport p).Nonempty :=
  twoFluctuationSupport_nonempty _ _ (support_nonempty p)

theorem card_twoFluctuationPlaquetteSupport_le {n : ℕ}
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) : (twoFluctuationPlaquetteSupport p).card ≤ 8 := by
  have h := card_twoFluctuationSupport_le (blockIndexEquiv 4 (doubleIndex n)) (blockIndexEquiv 4 n) (support p)
  have hc := card_support_le p
  change (twoFluctuationSupport _ _ _).card ≤ 8
  omega

theorem diam_twoFluctuationPlaquetteSupport_le {n : ℕ}
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) : polymerDiam (twoFluctuationPlaquetteSupport p) ≤ 7 := by
  have h := diam_twoFluctuationSupport_le (blockIndexEquiv 4 (doubleIndex n)) (blockIndexEquiv 4 n)
    (by norm_num : (0 : ℝ) ≤ 3)
    (fun x => (dist_fluctuationRepresentative_le x).trans (by norm_num : (1 : ℝ) ≤ 3))
    dist_second_outerRepresentative_le (support p)
  exact h.trans (by linarith [diam_support_le p])

theorem dist_twoFluctuationSupport_ge_six {n : ℕ}
    (S T : Finset (Link 4 (doubleIndex (doubleIndex n)))) (hS : S.Nonempty) (hT : T.Nonempty) :
    polymerDist S T - 6 ≤ polymerDist
      (twoFluctuationSupport (blockIndexEquiv 4 (doubleIndex n)) (blockIndexEquiv 4 n) S)
      (twoFluctuationSupport (blockIndexEquiv 4 (doubleIndex n)) (blockIndexEquiv 4 n) T) := by
  simpa only [show (2 : ℝ)*3 = 6 by norm_num] using
    dist_twoFluctuationSupport_ge (blockIndexEquiv 4 (doubleIndex n)) (blockIndexEquiv 4 n)
      (fun x => (dist_fluctuationRepresentative_le x).trans (by norm_num : (1 : ℝ) ≤ 3))
      dist_second_outerRepresentative_le S T hS hT

set_option maxHeartbeats 400000 in
theorem card_incident_twoFluctuationPlaquetteSupport_le (n : ℕ) (y : TwoFluctuationLink n) :
    ((univ : Finset (Plaquette 4 (doubleIndex (doubleIndex n)))).filter
      (fun p => y ∈ twoFluctuationPlaquetteSupport p)).card ≤ 128 := by
  cases y with
  | inl y =>
    simp only [twoFluctuationPlaquetteSupport, mem_twoFluctuationSupport_inl]
    exact card_incident_fluctuationPlaquetteSupport_le (doubleIndex n) y
  | inr y =>
    simp only [twoFluctuationPlaquetteSupport, mem_twoFluctuationSupport_inr]
    cases y with
    | inl i =>
      let u := (blockIndexEquiv 4 (doubleIndex n)) (.inl (.inr ((blockIndexEquiv 4 n) (.inl (.inl i)))))
      let v := (blockIndexEquiv 4 (doubleIndex n)) (.inl (.inr ((blockIndexEquiv 4 n) (.inl (.inr i)))))
      have he : (univ.filter (fun p : Plaquette 4 (doubleIndex (doubleIndex n)) =>
          Sum.inl i ∈ fluctuationSupport (blockIndexEquiv 4 n)
            (coarseDependencySupport (blockIndexEquiv 4 (doubleIndex n)) (support p)))) =
          (univ.filter (fun p => u ∈ support p)) ∪ (univ.filter (fun p => v ∈ support p)) := by
        ext p
        simp [u, v]
      rw [he]
      have hu := card_incident_le 4 (doubleIndex (doubleIndex n)) u
      have hv := card_incident_le 4 (doubleIndex (doubleIndex n)) v
      have hh := card_union_le
        (univ.filter (fun p : Plaquette 4 (doubleIndex (doubleIndex n)) => u ∈ support p))
        (univ.filter (fun p : Plaquette 4 (doubleIndex (doubleIndex n)) => v ∈ support p))
      norm_num only at hu hv
      omega
    | inr j =>
      simp only [mem_fluctuationSupport_inr, mem_coarseDependencySupport]
      exact (card_incident_le 4 (doubleIndex (doubleIndex n))
        ((blockIndexEquiv 4 (doubleIndex n)) (.inl (.inr ((blockIndexEquiv 4 n) (.inr j)))))).trans (by norm_num)

set_option maxHeartbeats 400000 in
theorem degree_fluctuationPlaquetteGraph_le (n : ℕ) (p : Plaquette 4 (doubleIndex n)) :
    (plaquetteGraph (fluctuationPlaquetteSupport (n := n))).degree p ≤ 512 := by
  have hD (y : FluctuationLink n) :
      ((univ : Finset (Plaquette 4 (doubleIndex n))).filter
        (fun q ↦ y ∈ fluctuationPlaquetteSupport q)).card ≤ 128 :=
    card_incident_fluctuationPlaquetteSupport_le n y
  have hh := degree_plaquetteGraph_le_of_incidence (s := 4) (D := 128)
    (fluctuationPlaquetteSupport (n := n)) card_fluctuationPlaquetteSupport_le
    (fun y ↦ by
      convert hD y using 1
      congr 1
      ext q
      simp only [mem_filter]) p
  convert hh using 1
  congr 1
  exact Subsingleton.elim _ _



open StrongCouplingCrossing WilsonBlockElimination WilsonConditionalProjection.PairedHaar
open WilsonDyadicGeometry SU2WilsonBlockPilot
open Mettapedia.Combinatorics.PolymerGas
variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
  (supp : P → Finset (Link 4 (doubleIndex n))) (Φ : P → C(FineConfig n, ℝ))

theorem clusterActivity_gauge
    (hΦ : ∀ p (g : Site 4 (doubleIndex n) → SU2) U, Φ p (gaugeAct g U) = Φ p U)
    (C : Finset P) (g : Site 4 n → SU2) (c : CoarseConfig n) :
    clusterActivity volume (blockIndexEquiv 4 n) supp Φ C (gaugeAct g c) =
      clusterActivity volume (blockIndexEquiv 4 n) supp Φ C c := by
  classical
  unfold clusterActivity
  split_ifs
  · apply blockedDensity_gauge
    intro gf U
    simp only [ContinuousMap.prod_apply, interactionFactor, ContinuousMap.coe_mk]
    apply prod_congr rfl
    intro p hp
    rw [hΦ]
  · rfl



theorem effectiveInteraction_gauge
    (Φ : Finset (Link 4 (doubleIndex n)) → C(FineConfig n, ℝ))
    (hsmall : interactionNorm 8 Φ ≤ 1/2)
    (hΦ : ∀ S (g : Site 4 (doubleIndex n) → SU2) U, Φ S (gaugeAct g U) = Φ S U)
    (T : Finset (Link 4 n)) (g : Site 4 n → SU2) (c : CoarseConfig n) :
    effectiveInteraction volume (blockIndexEquiv 4 n) Φ hsmall T (gaugeAct g c) =
      effectiveInteraction volume (blockIndexEquiv 4 n) Φ hsmall T c := by
  apply effectiveInteraction_eval_eq
  intro C
  exact clusterActivity_gauge (fun S : {S : Finset (Link 4 (doubleIndex n)) // S.Nonempty} ↦ S.val)
    (fun S ↦ Φ S.val) (fun S ↦ hΦ S.val) C g c

theorem wilsonInteraction_gauge (n : ℕ) (β : ℝ) (S : Finset (Link 4 n))
    (g : Site 4 n → SU2) (U : Link 4 n → SU2) :
    wilsonInteraction n β S (gaugeAct g U) = wilsonInteraction n β S U := by
  simp only [wilsonInteraction, regroupInteraction, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro p hp
  rw [plaquetteTrace_gauge]



open StrongCouplingCrossing WilsonBlockElimination WilsonConditionalProjection.PairedHaar
open WilsonDyadicGeometry SU2WilsonBlockPilot WilsonLocalResponse
open Mettapedia.GSLT.Ultrainfinite WilsonEliminationRoutes

/-- A full local interaction with a separate vacuum contribution. -/
structure InteractionState (n : ℕ) where
  terms : Finset (Link 4 n) → C(Link 4 n → SU2, ℝ)
  locality : ∀ S, DependsOn S (terms S)
  centered : ∀ S, (∫ U, terms S U) = 0
  empty : terms ∅ = 0
  gauge : ∀ S (g : Site 4 n → SU2) U, terms S (gaugeAct g U) = terms S U
  small : interactionNorm 8 terms ≤ 1/2
  vacuum : ℝ

namespace InteractionState
variable {n : ℕ}

def density (A : InteractionState n) : C(Link 4 n → SU2, ℝ) :=
  Real.exp A.vacuum • interactionDensity A.terms

@[simp] theorem density_apply (A : InteractionState n) (U : Link 4 n → SU2) :
    A.density U = Real.exp (A.vacuum + ∑ S, A.terms S U) := by
  simp only [density, ContinuousMap.smul_apply, smul_eq_mul, interactionDensity,
    ContinuousMap.coe_mk, Real.exp_add]

theorem density_pos (A : InteractionState n) (U : Link 4 n → SU2) : 0 < A.density U := by
  rw [density_apply]
  positivity

/-- Spatial polymer clustering for the complete generated law, including its
vacuum factor. The contraction radius needs no further reduction. -/
theorem covariance_spatial_le {η : ℝ} (hη : 0 ≤ η) {n : ℕ}
    (A : InteractionState n) (hA : spatialInteractionNorm 8 η A.terms ≤ 1/2)
    (S T : Finset (Link 4 n)) (hS : S.Nonempty) (F G : C(Link 4 n → SU2, ℝ))
    (hF : DependsOn S F) (hG : DependsOn T G) (B C : ℝ)
    (hB : ∀ U, |F U| ≤ B) (hC : ∀ U, |G U| ≤ C) :
    |covariance volume A.density F G| ≤
      3 * B * C * Real.exp (3 * S.card + 3 * T.card) * Real.exp (-η * polymerDist S T) := by
  rw [density, covariance_smul_density volume _ _ _ (Real.exp_pos A.vacuum).ne']
  exact covariance_interactionDensity_le A.terms volume hη A.locality A.empty hA S T hS F G hF hG B C hB hC


def block (A : InteractionState (doubleIndex n)) : InteractionState n where
  terms := effectiveInteraction volume (blockIndexEquiv 4 n) A.terms A.small
  locality := effectiveInteraction_local volume (blockIndexEquiv 4 n) A.terms A.small A.locality
  centered := effectiveInteraction_centered volume (blockIndexEquiv 4 n) A.terms A.small
  empty := effectiveInteraction_empty_eq_zero volume (blockIndexEquiv 4 n) A.terms A.small A.locality
  gauge := effectiveInteraction_gauge A.terms A.small A.gauge
  small := (effectiveInteraction_norm_le volume (blockIndexEquiv 4 n) A.terms A.small).trans (by
    have hq : 0 ≤ 4 * Real.exp (-2) := by positivity
    have h := mul_le_mul_of_nonneg_left A.small hq
    have hq1 := exp_reserve_lt_one
    linarith)
  vacuum := A.vacuum + effectiveVacuum volume (blockIndexEquiv 4 n) A.terms A.small

theorem norm_block_le (A : InteractionState (doubleIndex n)) :
    interactionNorm 8 A.block.terms ≤ (4 * Real.exp (-2)) * interactionNorm 8 A.terms := by
  simpa only [block] using effectiveInteraction_norm_le volume (blockIndexEquiv 4 n) A.terms A.small

theorem spatial_norm_block_le {η : ℝ} (hη : 0 ≤ η)
    (A : InteractionState (doubleIndex n)) (hA : spatialInteractionNorm 8 η A.terms ≤ 1/2) :
    spatialInteractionNorm 8 η A.block.terms ≤ (4 * Real.exp (-2)) * spatialInteractionNorm 8 η A.terms := by
  have hfirst (i : Link 4 n) : halfLink (blockIndexEquiv 4 n (.inl (.inl i))) = i :=
    halfLink_blockEdge i 0
  have hsecond (i : Link 4 n) : halfLink (blockIndexEquiv 4 n (.inl (.inr i))) = i :=
    halfLink_blockEdge i 1
  simpa only [block] using effectiveInteraction_spatial_norm_le (blockIndexEquiv 4 n) halfLink
    hfirst hsecond dist_halfLink_le volume hη A.terms A.small hA

theorem spatial_small_block {η : ℝ} (hη : 0 ≤ η)
    (A : InteractionState (doubleIndex n)) (hA : spatialInteractionNorm 8 η A.terms ≤ 1/2) :
    spatialInteractionNorm 8 η A.block.terms ≤ 1/2 := by
  have h := spatial_norm_block_le hη A hA
  have h' := mul_le_mul_of_nonneg_left hA (show 0 ≤ 4 * Real.exp (-2) by positivity)
  have hq := exp_reserve_lt_one
  linarith

theorem density_block (A : InteractionState (doubleIndex n)) :
    A.block.density = PairedLinks.blockedDensity volume (blockIndexEquiv 4 n) A.density := by
  ext c
  have he := effectiveInteraction_reconstruct volume (blockIndexEquiv 4 n)
    A.terms A.small A.locality A.empty c
  calc
    _ = Real.exp A.vacuum * Real.exp (effectiveVacuum volume (blockIndexEquiv 4 n) A.terms A.small +
        ∑ S, effectiveInteraction volume (blockIndexEquiv 4 n) A.terms A.small S c) := by
      rw [density_apply]
      simp only [block, add_assoc, Real.exp_add]
    _ = Real.exp A.vacuum * PairedLinks.blockedDensity volume (blockIndexEquiv 4 n)
        (interactionDensity A.terms) c := congrArg (Real.exp A.vacuum * ·) he.symm
    _ = _ := by
      change _ = ∫ f, Real.exp A.vacuum * interactionDensity A.terms (chart n (c, f))
      rw [integral_const_mul]
      rfl

theorem density_gauge (A : InteractionState n) (g : Site 4 n → SU2) (U : Link 4 n → SU2) :
    A.density (gaugeAct g U) = A.density U := by
  rw [density_apply, density_apply]
  congr 2
  exact sum_congr rfl (fun S _ ↦ A.gauge S g U)

abbrev weightedState (A : InteractionState n) : WilsonEliminationRoutes.State :=
  WilsonProjectionComposition.coordinateState (volume : Measure SU2) A.density A.density_pos

/-- The quantitative contraction is attached to the actual Haar integral. -/
def step (A : InteractionState (doubleIndex n)) : Step A.weightedState A.block.weightedState where
  project := PairedLinks.blockedProjectLinear volume (blockIndexEquiv 4 n) A.density A.density_pos
  expectation := fun F ↦ by
    change expectation volume A.block.density _ = expectation volume A.density F
    rw [density_block]
    exact PairedLinks.expectation_blockedProject volume (blockIndexEquiv 4 n) A.density A.density_pos F
  contract := fun F _ hF ↦ PairedLinks.abs_blockedProject_le volume (blockIndexEquiv 4 n)
    A.density A.density_pos F hF

end InteractionState


/-- A positive, volume-independent interval for the full nonlinear iteration. -/
def iterationBeta : ℝ := 1 / (128 * Real.exp 32)

theorem iterationBeta_pos : 0 < iterationBeta := by unfold iterationBeta; positivity

theorem wilsonInteraction_empty (n : ℕ) (β : ℝ) : wilsonInteraction n β ∅ = 0 := by
  ext U
  have he (W : Link 4 n → SU2) : wilsonInteraction n β ∅ W = wilsonInteraction n β ∅ U :=
    wilsonInteraction_local n β ∅ W U (by simp)
  have hi := wilsonInteraction_centered n β ∅
  simp_rw [he] at hi
  simpa using hi

def wilsonState (n : ℕ) (β : ℝ) (hβ : |β| ≤ iterationBeta) : InteractionState n where
  terms := wilsonInteraction n β
  locality := wilsonInteraction_local n β
  centered := wilsonInteraction_centered n β
  empty := wilsonInteraction_empty n β
  gauge := wilsonInteraction_gauge n β
  small := wilsonInteraction_entry 8 (1/2) (by norm_num) n β (by
    convert hβ using 1
    unfold iterationBeta
    norm_num
    ring)
  vacuum := -β * Fintype.card (Plaquette 4 n)

theorem wilsonState_density (n : ℕ) (β : ℝ) (hβ : |β| ≤ iterationBeta) :
    (wilsonState n β hβ).density =
      realDensity (SU2BoundaryResponse.model n univ) (SU2BoundaryResponse.model_continuous n univ) β := by
  ext U
  rw [InteractionState.density_apply, realDensity_eq_wilsonInteraction]
  simp only [wilsonState, ContinuousMap.sum_apply]


def strongIterationBeta : ℝ := min iterationBeta (StrongCouplingCrossing.beta0 4)

theorem strongIterationBeta_pos : 0 < strongIterationBeta :=
  lt_min iterationBeta_pos (StrongCouplingCrossing.beta0_pos 4)

theorem abs_le_iterationBeta {β : ℝ} (hβ : 0 ≤ β) (hβ0 : β ≤ strongIterationBeta) :
    |β| ≤ iterationBeta := by
  rw [abs_of_nonneg hβ]
  exact hβ0.trans (min_le_left _ _)

/-- Spatial Wilson entry, with the rate fixed before the volume. -/

def spatialIterationBeta (η : ℝ) : ℝ := 1 / (128 * Real.exp (32+4*η))

theorem spatialIterationBeta_pos (η : ℝ) : 0 < spatialIterationBeta η := by unfold spatialIterationBeta; positivity

theorem spatialIterationBeta_le {η : ℝ} (hη : 0 ≤ η) : spatialIterationBeta η ≤ iterationBeta := by
  apply one_div_le_one_div_of_le (by positivity : 0 < 128 * Real.exp 32)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  linarith

theorem wilsonState_spatial_small {η : ℝ} (hη : 0 ≤ η) (n : ℕ) (β : ℝ)
    (hβ : |β| ≤ iterationBeta) (hsp : |β| ≤ spatialIterationBeta η) :
    spatialInteractionNorm 8 η (wilsonState n β hβ).terms ≤ 1/2 := by
  apply wilsonInteraction_spatial_entry 8 η (1/2) (by norm_num) hη
  convert hsp using 1
  unfold spatialIterationBeta
  norm_num
  ring

theorem wilsonPlaquette_spatial_row_small {η β : ℝ} (hη : 0 ≤ η)
    (hβ : |β| ≤ spatialIterationBeta η) (n : ℕ) (l : Link 4 n) :
    (∑ p ∈ univ.filter (fun p : Plaquette 4 n => l ∈ support p),
      Real.exp (8*(support p).card+η*treeLength (support p)) * ‖(-β) • plaquetteTrace p‖) ≤ 1/2 := by
  apply (wilsonPlaquette_spatial_row_le n β 8 η (by norm_num) hη l).trans
  have h := (le_div_iff₀ (by positivity : 0 < 128*Real.exp (32+4*η))).mp hβ
  norm_num only at *
  nlinarith

set_option maxHeartbeats 1200000 in
set_option linter.defProp false in
-- Inferring this private proof's type preserves the finite-set instance
-- arguments of the generic positivity theorem without expensive conversions.
private def wilsonPlaquette_partition_pos (n : ℕ) (β : ℝ) (hβ : |β| ≤ iterationBeta) :=
  clusterActivity_partition_pos volume (blockIndexEquiv 4 n) support
    (fun p : Plaquette 4 (doubleIndex n) => (-β) • plaquetteTrace p) support_nonempty
    (R := 1/2) (by norm_num) le_rfl (by
      intro l
      have hb : |β| ≤ spatialIterationBeta 0 := by
        simpa [spatialIterationBeta, iterationBeta] using hβ
      simpa only [zero_mul, add_zero] using
        wilsonPlaquette_spatial_row_small (by norm_num) hb (doubleIndex n) l)

set_option maxHeartbeats 1200000 in
/-- The complete generated logarithm indexed by original plaquette labels.
Keeping these labels identifies which generated coefficients contain a source. -/
def plaquetteLogFamily (n : ℕ) (β : ℝ) (hβ : |β| ≤ iterationBeta) :
    Finset (Finset (Plaquette 4 (doubleIndex n))) → C(CoarseConfig n, ℝ) :=
  clusterLogFamily volume (blockIndexEquiv 4 n) support
    (fun p : Plaquette 4 (doubleIndex n) => (-β) • plaquetteTrace p)
    (wilsonPlaquette_partition_pos n β hβ)

theorem plaquetteLogFamily_local (n : ℕ) (β : ℝ) (hβ : |β| ≤ iterationBeta)
    (A : Finset (Finset (Plaquette 4 (doubleIndex n)))) :
    DependsOn (A.biUnion (clusterRetainedSupport (blockIndexEquiv 4 n) support))
      (plaquetteLogFamily n β hβ A) :=
  clusterLogFamily_local volume (blockIndexEquiv 4 n) support
    (fun p : Plaquette 4 (doubleIndex n) => (-β) • plaquetteTrace p)
    (fun p U V h => congrArg (fun x : ℝ => -β*x) (plaquetteTrace_local p U V h))
    (wilsonPlaquette_partition_pos n β hβ) A

theorem plaquetteLogCoefficient_local (n : ℕ) (β : ℝ) (hβ : |β| ≤ iterationBeta)
    (A : Finset (Finset (Plaquette 4 (doubleIndex n)))) :
    DependsOn (A.biUnion (clusterRetainedSupport (blockIndexEquiv 4 n) support))
      (SubsetExpansion.coefficient (A := C(CoarseConfig n, ℝ)) (plaquetteLogFamily n β hβ) A) :=
  coefficient_local _ _ (plaquetteLogFamily_local n β hβ) A

set_option maxHeartbeats 1200000 in
/-- Exact relation to the first Wilson marginal, including the vacuum factor. -/
theorem log_coarseDensity_eq_plaquetteLogFamily (n : ℕ) (β : ℝ)
    (hβ : |β| ≤ iterationBeta) (c : CoarseConfig n) :
    Real.log (coarseDensity n β c) =
      -β * Fintype.card (Plaquette 4 (doubleIndex n)) + plaquetteLogFamily n β hβ univ c := by
  let Φ := fun p : Plaquette 4 (doubleIndex n) => (-β) • plaquetteTrace p
  have hl := clusterLogFamily_univ volume (blockIndexEquiv 4 n) support Φ
    (wilsonPlaquette_partition_pos n β hβ) support_nonempty
    (fun p U V h => congrArg (fun x : ℝ => -β*x) (plaquetteTrace_local p U V h)) c
  change plaquetteLogFamily n β hβ univ c =
    Real.log (blockedDensity volume (blockIndexEquiv 4 n) (interactionDensity Φ) c) at hl
  rw [hl]
  have he : coarseDensity n β c = Real.exp (-β * Fintype.card (Plaquette 4 (doubleIndex n))) *
      blockedDensity volume (blockIndexEquiv 4 n) (interactionDensity Φ) c := by
    change (∫ f : Fluctuation n, fineDensity n β (chart n (c,f))) =
      Real.exp (-β * Fintype.card (Plaquette 4 (doubleIndex n))) *
        ∫ f : Fluctuation n, Real.exp (∑ p, -β * plaquetteTrace p (chart n (c,f)))
    simp_rw [fineDensity, realDensity_eq_wilsonInteraction, sum_wilsonInteraction]
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, Real.exp_add]
    rw [integral_const_mul]
  rw [he, Real.log_mul (Real.exp_pos _).ne'
    (blockedDensity_pos volume (blockIndexEquiv 4 n) _ (interactionDensity_pos Φ) c).ne', Real.log_exp]

theorem log_coarseDensity_eq_sum_plaquetteCoefficients (n : ℕ) (β : ℝ)
    (hβ : |β| ≤ iterationBeta) (c : CoarseConfig n) :
    Real.log (coarseDensity n β c) = -β * Fintype.card (Plaquette 4 (doubleIndex n)) +
      ∑ A, SubsetExpansion.coefficient (plaquetteLogFamily n β hβ) A c := by
  rw [log_coarseDensity_eq_plaquetteLogFamily n β hβ c]
  congr 1
  have h := congrArg (fun F : C(CoarseConfig n, ℝ) => F c)
    (SubsetExpansion.zeta_coefficient (plaquetteLogFamily n β hβ) univ)
  simpa only [SubsetExpansion.zeta, powerset_univ, ContinuousMap.sum_apply] using h.symm

set_option maxHeartbeats 1200000 in
/-- Every generated logarithmic coefficient carrying a designated original
Wilson plaquette has a volume-uniform spatial budget, with its location retained. -/
theorem plaquetteLogFamily_marked_spatial_budget {η β : ℝ} (hη : 0 ≤ η)
    (hβ : |β| ≤ spatialIterationBeta η) (n : ℕ) (p : Plaquette 4 (doubleIndex n)) :
    ∑ A ∈ univ.filter (fun A : Finset (Finset (Plaquette 4 (doubleIndex n))) => p ∈ A.biUnion id),
      Real.exp (8*(A.biUnion (clusterRetainedSupport (blockIndexEquiv 4 n) support)).card +
        η*treeLength (A.biUnion (clusterRetainedSupport (blockIndexEquiv 4 n) support) ∪
          (support p).image halfLink)) *
        ‖SubsetExpansion.coefficient (plaquetteLogFamily n β (hβ.trans (spatialIterationBeta_le hη))) A‖ ≤
      2 * |β| * Real.exp (24+4*η) := by
  have h := clusterLogFamily_marked_spatial_budget (blockIndexEquiv 4 n) halfLink
    (fun i => halfLink_blockEdge i 0) (fun i => halfLink_blockEdge i 1) dist_halfLink_le volume support
    (fun p : Plaquette 4 (doubleIndex n) => (-β) • plaquetteTrace p)
    (wilsonPlaquette_partition_pos n β (hβ.trans (spatialIterationBeta_le hη))) hη support_nonempty
    (R := 1/2) (by norm_num) le_rfl (wilsonPlaquette_spatial_row_small hη hβ (doubleIndex n)) p
  apply h.trans
  have hc : ((support p).card : ℝ) ≤ 4 := by exact_mod_cast card_support_le p
  have ht := treeLength_support_le p
  have hn : ‖(-β) • plaquetteTrace p‖ ≤ |β| := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    exact (mul_le_mul_of_nonneg_left (norm_plaquetteTrace_le p) (abs_nonneg β)).trans_eq (mul_one _)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left hn (by norm_num)
  · exact Real.exp_le_exp.mpr (by nlinarith)
  · positivity
  · positivity


end ScaleTwo

#print axioms integral_assemble
#print axioms secondDensity_staged
#print axioms partition_staged
#print axioms expectation_route
#print axioms covariance_route
end Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly

/-! ## Local Wilson energies and exact coarse-curvature transport -/

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.ScaleTwo
open StrongCouplingCrossing SU2WilsonBlockPilot WilsonDyadicGeometry WilsonBlockGauge
open WilsonBlockElimination CompactTransferGap
open scoped Classical Matrix.Norms.Frobenius

/-- One nonnegative local action, including its Wilson vacuum term. -/
def plaquetteAction {n : ℕ} (p : Plaquette 4 n) : C(Link 4 n → SU2, ℝ) :=
  SU2BoundaryResponse.plaquetteTrace p + 1

@[simp] theorem plaquetteAction_apply {n : ℕ} (p : Plaquette 4 n) (U : Link 4 n → SU2) :
    plaquetteAction p U = SU2WilsonBlockIntegration.potential (holonomy (fun i => U (linkAt p i))) := by
  simp only [plaquetteAction, ContinuousMap.add_apply, ContinuousMap.one_apply,
    SU2BoundaryResponse.plaquetteTrace, ContinuousMap.coe_mk,
    SU2WilsonBlockIntegration.traceScore_eq_potential_sub_one, sub_add_cancel]

theorem plaquetteAction_gauge {n : ℕ} (p : Plaquette 4 n) (g : Site 4 n → SU2) (U : Link 4 n → SU2) :
    plaquetteAction p (WilsonDyadicGeometry.gaugeAct g U) = plaquetteAction p U := by
  simp only [plaquetteAction, ContinuousMap.add_apply, ContinuousMap.one_apply,
    plaquetteTrace_gauge]

lemma plaquetteAction_blockField_le (n : ℕ) (U : FineConfig n) (p : Plaquette 4 n) :
    plaquetteAction p (blockField U)≤4*∑j : Fin 2 × Fin 2,plaquetteAction (blockPlaquetteTile p j) U := by
  simpa only [plaquetteAction_apply] using potential_holonomy_blockField_le U p

lemma scaled_plaquetteAction_blockField_pow_le (n : ℕ) {β : ℝ} (hβ : 0≤β)
    (U : FineConfig n) (p : Plaquette 4 n) (k : ℕ) :
    (β*plaquetteAction p (blockField U))^(k+1)≤
      (4:ℝ)^(2*k+1)*∑j : Fin 2 × Fin 2,(β*plaquetteAction (blockPlaquetteTile p j) U)^(k+1) := by
  let X (j : Fin 2 × Fin 2) := β*plaquetteAction (blockPlaquetteTile p j) U
  have hX (j : Fin 2 × Fin 2) : 0≤X j :=
    mul_nonneg hβ (by simpa only [plaquetteAction_apply] using (SU2WilsonBlockIntegration.potential_bounds _).1)
  have hp : β*plaquetteAction p (blockField U)≤4*∑j,X j := by
    have h := mul_le_mul_of_nonneg_left (plaquetteAction_blockField_le n U p) hβ
    simpa only [X,Finset.mul_sum,mul_left_comm β 4] using h
  have hp0 : 0≤β*plaquetteAction p (blockField U) :=
    mul_nonneg hβ (by simpa only [plaquetteAction_apply] using (SU2WilsonBlockIntegration.potential_bounds _).1)
  have hs := pow_sum_le_card_mul_sum_pow (s:=Finset.univ) (f:=X) (fun j _ => hX j) k
  norm_num only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at hs
  calc
    _ ≤ (4*∑j,X j)^(k+1) := pow_le_pow_left₀ hp0 hp _
    _ = (4:ℝ)^(k+1)*(∑j,X j)^(k+1) := mul_pow _ _ _
    _ ≤ (4:ℝ)^(k+1)*((4:ℝ)^k*∑j,X j^(k+1)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [←mul_assoc,←pow_add];congr 2;omega

lemma integral_coarseLaw_block (n : ℕ) (β : ℝ) (F : C(CoarseConfig n,ℝ)) :
    (∫c,F c ∂coarseLaw n β)=∫U,F (blockField U) ∂fineLaw n β := by
  have hm := measurePreserving_blockField_coarseLaw n β
  have hi := integral_map_of_stronglyMeasurable (μ:=fineLaw n β) hm.measurable F.continuous.stronglyMeasurable
  rw [hm.map_eq] at hi
  exact hi

/-- Physical coarse-curvature moments are paid by their actual fine Wilson
moments, with no restriction on the retained field or the lattice volume. -/
theorem coarseLaw_scaled_plaquette_moment_le (n : ℕ) {β : ℝ} (hβ : 0≤β)
    (p : Plaquette 4 n) (k : ℕ) :
    (∫c,(β*plaquetteAction p c)^(k+1) ∂coarseLaw n β)≤
      (4:ℝ)^(2*k+1)*∑j : Fin 2 × Fin 2,
        ∫U,(β*plaquetteAction (blockPlaquetteTile p j) U)^(k+1) ∂fineLaw n β := by
  let F : C(CoarseConfig n,ℝ) := ⟨fun c => (β*plaquetteAction p c)^(k+1),by fun_prop⟩
  change (∫c,F c ∂coarseLaw n β)≤_
  rw [integral_coarseLaw_block]
  have hi (j : Fin 2 × Fin 2) : Integrable
      (fun U : FineConfig n => (β*plaquetteAction (blockPlaquetteTile p j) U)^(k+1)) (fineLaw n β) :=
    IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hf : Integrable (fun U : FineConfig n => F (blockField U)) (fineLaw n β) :=
    IntegralKernel.integrable_continuous_fun _ (F.continuous.comp (by unfold blockField;fun_prop))
  have h := integral_mono hf ((integrable_finsetSum _ (fun j _ => hi j)).const_mul ((4:ℝ)^(2*k+1)))
    (fun U => scaled_plaquetteAction_blockField_pow_le n hβ U p k)
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j)] at h
  exact h

/-- The complete Wilson action, with each positive plaquette counted once. -/
def totalAction (n : ℕ) : C(Link 4 n → SU2, ℝ) :=
  ∑ p : Plaquette 4 n, plaquetteAction p

theorem totalAction_apply (n : ℕ) (U : Link 4 n → SU2) :
    totalAction n U = ∑ p : Plaquette 4 n,
      SU2WilsonBlockIntegration.potential (holonomy (fun i => U (linkAt p i))) := by
  simp only [totalAction, plaquetteAction, ContinuousMap.sum_apply, ContinuousMap.add_apply,
    ContinuousMap.one_apply, SU2BoundaryResponse.plaquetteTrace, ContinuousMap.coe_mk,
    SU2WilsonBlockIntegration.traceScore_eq_potential_sub_one, sub_add_cancel]

theorem totalAction_nonneg (n : ℕ) (U : Link 4 n → SU2) : 0 ≤ totalAction n U := by
  rw [totalAction_apply]
  exact Finset.sum_nonneg fun p _ => (SU2WilsonBlockIntegration.potential_bounds _).1

section CartanAction
open SU2WilsonBlockIntegration WilsonMaxwellBlock

theorem totalAction_cartanConnection_le (n : ℕ) (A : Link 4 n → ℝ) :
    totalAction n (cartanConnection A)≤(∑ p : Plaquette 4 n,curl A p^2)/2 := by
  rw [totalAction_apply]
  simp_rw [holonomy_cartanConnection]
  rw [sum_div]
  exact sum_le_sum fun p _ => potential_cartan_le _

theorem plaquette_potential_le_totalAction (n : ℕ) (U : Link 4 n → SU2) (p : Plaquette 4 n) :
    potential (holonomy (fun i=>U (linkAt p i)))≤totalAction n U := by
  rw [totalAction_apply]
  exact Finset.single_le_sum
    (f:=fun q : Plaquette 4 n=>potential (holonomy (fun i=>U (linkAt q i))))
    (s:=univ) (a:=p)
    (fun q _=>(potential_bounds (holonomy (fun i=>U (linkAt q i)))).1) (mem_univ p)

end CartanAction

theorem log_fineDensity_totalAction (n : ℕ) (β : ℝ) (U : FineConfig n) :
    Real.log (fineDensity n β U) = -β * totalAction (doubleIndex n) U := by
  rw [totalAction_apply, neg_mul, ← neg_log_fineDensity, neg_neg]

theorem fineDensity_le_one (n : ℕ) {β : ℝ} (hβ : 0≤β) (U : FineConfig n) : fineDensity n β U≤1 := by
  rw [←Real.exp_log (fineDensity_pos n β U),log_fineDensity_totalAction]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (totalAction_nonneg _ _))

theorem totalAction_gauge (n : ℕ) (g : Site 4 n → SU2) (U : Link 4 n → SU2) :
    totalAction n (WilsonDyadicGeometry.gaugeAct g U) = totalAction n U := by
  simp only [totalAction, plaquetteAction, ContinuousMap.sum_apply, ContinuousMap.add_apply,
    ContinuousMap.one_apply, plaquetteTrace_gauge]

open SU2WilsonBlockIntegration

theorem totalAction_referenceLift (n : ℕ) (c : CoarseConfig n) :
    totalAction (doubleIndex n) (referenceLift c)=4*totalAction n c := by
  simp only [totalAction_apply]
  exact sum_holonomy_referenceLift c potential (by
    have h := traceScore_eq_potential_sub_one (1:SU2)
    rw [traceScore_one] at h
    linarith)

theorem totalAction_blockField_le (n : ℕ) (U : FineConfig n) :
    totalAction n (blockField U)≤4*totalAction (doubleIndex n) U := by
  simp only [totalAction_apply]
  calc
    _ ≤ ∑p : Plaquette 4 n,4*∑i : Fin 2 × Fin 2,potential (holonomy (fun j => U (linkAt (blockPlaquetteTile p i) j))) :=
      Finset.sum_le_sum (fun p _ => potential_holonomy_blockField_le U p)
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      have h := sum_blockPlaquetteTile_le (n:=n)
        (fun p => potential (holonomy (fun i => U (linkAt p i))))
        (fun p => (potential_bounds (holonomy (fun i => U (linkAt p i)))).1)
      exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- The original Wilson partition function on a torus of side n+3. -/
def wilsonPartition (n : ℕ) (β : ℝ) : ℝ :=
  ∫U : Link 4 n → SU2,Real.exp (-β*totalAction n U)

theorem wilsonPartition_pos (n : ℕ) (β : ℝ) : 0<wilsonPartition n β :=
  WilsonBlockElimination.partition_pos (volume : Measure (Link 4 n → SU2))
    ⟨fun U => Real.exp (-β*totalAction n U),by fun_prop⟩ (fun _ => Real.exp_pos _)

theorem wilsonPartition_doubleIndex (n : ℕ) (β : ℝ) :
    wilsonPartition (doubleIndex n) β=∫c,coarseDensity n β c := by
  rw [partition_preserved]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun U => by
    change Real.exp (-β*totalAction (doubleIndex n) U)=fineDensity n β U
    rw [←log_fineDensity_totalAction,Real.exp_log (fineDensity_pos n β U)])

namespace Translation
variable {n : ℕ}

def linkEquiv {k : ℕ} (y : Site 4 k) : Link 4 k ≃ Link 4 k :=
  (Equiv.addLeft y).prodCongr (Equiv.refl _)

def plaquetteEquiv {k : ℕ} (y : Site 4 k) : Plaquette 4 k ≃ Plaquette 4 k :=
  (Equiv.addLeft y).prodCongr (Equiv.refl _)

@[simp] theorem linkEquiv_apply {k : ℕ} (y : Site 4 k) (l : Link 4 k) :
    linkEquiv y l = (y+l.1,l.2) := rfl

@[simp] theorem plaquetteEquiv_apply {k : ℕ} (y : Site 4 k) (p : Plaquette 4 k) :
    plaquetteEquiv y p = (y+p.1,p.2) := rfl

theorem linkEquiv_blockEdge (y : Site 4 n) (l : Link 4 n) (b : Fin 2) :
    linkEquiv (doubleSite y) (blockEdge l b) = blockEdge (linkEquiv y l) b := by
  simp only [linkEquiv_apply, blockEdge, doubleSite_add, add_assoc]

theorem mem_range_blockPair (y : Site 4 n) (l : Link 4 (doubleIndex n))
    (hl : l ∈ Set.range (blockPair (d := 4) (n := n))) :
    linkEquiv (doubleSite y) l ∈ Set.range (blockPair (d := 4) (n := n)) := by
  obtain ⟨k,rfl⟩ := hl
  rcases k with k|k
  · exact ⟨.inl (linkEquiv y k), (linkEquiv_blockEdge y k 0).symm⟩
  · exact ⟨.inr (linkEquiv y k), (linkEquiv_blockEdge y k 1).symm⟩

theorem mem_range_blockPair_iff (y : Site 4 n) (l : Link 4 (doubleIndex n)) :
    l ∈ Set.range (blockPair (d := 4) (n := n)) ↔
      linkEquiv (doubleSite y) l ∈ Set.range (blockPair (d := 4) (n := n)) := by
  constructor
  · exact mem_range_blockPair y l
  · intro h
    have hh := mem_range_blockPair (-y) _ h
    have he : linkEquiv (doubleSite (-y)) (linkEquiv (doubleSite y) l) = l := by
      ext i <;> simp [linkEquiv, doubleSite, map_neg]
    rwa [he] at hh

def unusedEquiv (y : Site 4 n) : UnusedLink 4 n ≃ UnusedLink 4 n :=
  Equiv.subtypeEquiv (linkEquiv (doubleSite y)) (fun l => not_congr (mem_range_blockPair_iff y l))

@[simp] theorem unusedEquiv_val (y : Site 4 n) (l : UnusedLink 4 n) :
    (unusedEquiv y l).val = linkEquiv (doubleSite y) l.val := rfl

def fineMap (y : Site 4 n) (U : FineConfig n) : FineConfig n :=
  fun l => U (linkEquiv (doubleSite y) l)

def fluctuationMap (y : Site 4 n) (f : Fluctuation n) : Fluctuation n :=
  (fun l => f.1 (linkEquiv y l), fun l => f.2 (unusedEquiv y l))

@[fun_prop] theorem continuous_fineMap (y : Site 4 n) : Continuous (fineMap y) := by
  apply continuous_pi
  intro l
  exact continuous_apply _

theorem measurePreserving_fluctuationMap (y : Site 4 n) :
    MeasurePreserving (fluctuationMap y) (volume : Measure (Fluctuation n)) volume := by
  exact ((volume_measurePreserving_piCongrLeft (fun _ : Link 4 n => SU2) (linkEquiv y)).symm).prod
    ((volume_measurePreserving_piCongrLeft (fun _ : UnusedLink 4 n => SU2) (unusedEquiv y)).symm)

theorem chart_translation (y : Site 4 n) (c : CoarseConfig n) (f : Fluctuation n) :
    fineMap y (chart n (c,f)) = chart n ((fun l => c (linkEquiv y l)), fluctuationMap y f) := by
  funext l
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · simp only [fineMap, blockIndexEquiv_first, linkEquiv_blockEdge, chart_first, fluctuationMap]
  · simp only [fineMap, blockIndexEquiv_second, linkEquiv_blockEdge, chart_second, fluctuationMap]
  · simp only [fineMap, blockIndexEquiv_unused, ← unusedEquiv_val, chart_unused, fluctuationMap]

theorem linkAt_translation {k : ℕ} (y : Site 4 k) (p : Plaquette 4 k) (i : Fin 4) :
    linkEquiv y (linkAt p i) = linkAt (plaquetteEquiv y p) i := by
  fin_cases i <;> simp [linkAt, add_assoc]

theorem holonomy_translation (y : Site 4 n) (U : FineConfig n) (p : Plaquette 4 (doubleIndex n)) :
    holonomy (fun i => fineMap y U (linkAt p i)) =
      holonomy (fun i => U (linkAt (plaquetteEquiv (doubleSite y) p) i)) := by
  simp only [fineMap, linkAt_translation]

theorem fineDensity_translation (y : Site 4 n) (β : ℝ) (U : FineConfig n) :
    fineDensity n β (fineMap y U) = fineDensity n β U := by
  apply Real.log_injOn_pos (fineDensity_pos n β _) (fineDensity_pos n β _)
  have hs := Equiv.sum_comp (plaquetteEquiv (doubleSite y))
    (fun p => SU2WilsonBlockIntegration.potential (holonomy (fun i => U (linkAt p i))))
  have h1 := neg_log_fineDensity n β (fineMap y U)
  simp_rw [holonomy_translation] at h1
  rw [hs] at h1
  exact neg_injective (h1.trans (neg_log_fineDensity n β U).symm)

/-- Coarse translations preserve the exact conditional law at identity retained
field. No unrestricted single-site translation of the block chart is assumed. -/
theorem projected_translation (y : Site 4 n) (β : ℝ) (F : C(FineConfig n, ℝ)) :
    projected n β (F.comp ⟨fineMap y, continuous_fineMap y⟩) 1 = projected n β F 1 := by
  let H : C(Fluctuation n, ℝ) :=
    ⟨fun f => fineDensity n β (chart n (1,f)) * F (chart n (1,f)), by
      apply Continuous.mul
      · exact (fineDensity n β).continuous.comp
          ((PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp
            (continuous_const.prodMk continuous_id))
      · exact F.continuous.comp
          ((PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp
            (continuous_const.prodMk continuous_id))⟩
  have hm := measurePreserving_fluctuationMap y
  have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure (Fluctuation n)))
    hm.measurable H.continuous.stronglyMeasurable
  rw [hm.map_eq] at hi
  change (∫ f, fineDensity n β (chart n (1,f)) * F (fineMap y (chart n (1,f)))) /
      coarseDensity n β 1 = (∫ f, fineDensity n β (chart n (1,f)) * F (chart n (1,f))) /
      coarseDensity n β 1
  congr 1
  have hchart (f : Fluctuation n) : chart n (1,fluctuationMap y f) = fineMap y (chart n (1,f)) :=
    (chart_translation y 1 f).symm
  change (∫ f, H f) = ∫ f, fineDensity n β (chart n (1,fluctuationMap y f)) *
    F (chart n (1,fluctuationMap y f)) at hi
  simp_rw [hchart, fineDensity_translation] at hi
  exact hi.symm

theorem plaquetteAction_translation (y : Site 4 n) (p : Plaquette 4 (doubleIndex n)) :
    (plaquetteAction p).comp ⟨fineMap y, continuous_fineMap y⟩ =
      plaquetteAction (plaquetteEquiv (doubleSite y) p) := by
  ext U
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, plaquetteAction_apply, holonomy_translation]

theorem integral_plaquetteAction_translation (y : Site 4 n) (β : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    (∫ f, plaquetteAction (plaquetteEquiv (doubleSite y) p) (chart n (1,f)) ∂conditionalLaw n β 1) =
      ∫ f, plaquetteAction p (chart n (1,f)) ∂conditionalLaw n β 1 := by
  rw [integral_conditionalLaw, integral_conditionalLaw]
  rw [← plaquetteAction_translation]
  exact projected_translation y β _

theorem translated_plaquette_injective (p : Plaquette 4 (doubleIndex n)) :
    Function.Injective (fun y : Site 4 n => plaquetteEquiv (doubleSite y) p) := by
  intro y z h
  apply doubleSite_injective
  exact add_right_cancel (congrArg Prod.fst h)

theorem sum_translated_plaquette_le (p : Plaquette 4 (doubleIndex n)) (U : FineConfig n) :
    (∑ y : Site 4 n, plaquetteAction (plaquetteEquiv (doubleSite y) p) U) ≤
      totalAction (doubleIndex n) U := by
  rw [totalAction_apply]
  simp only [plaquetteAction_apply]
  apply Finset.sum_le_sum_of_injOn (fun y : Site 4 n => plaquetteEquiv (doubleSite y) p)
  · exact fun x _ y _ h => translated_plaquette_injective p h
  · exact Finset.subset_univ _
  · exact fun _ _ => le_rfl
  · intro q _ _
    exact (SU2WilsonBlockIntegration.potential_bounds _).1

theorem integral_plaquetteAction_le_mean (n : ℕ) (β : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    (∫ f, plaquetteAction p (chart n (1,f)) ∂conditionalLaw n β 1) ≤
      (∫ f, totalAction (doubleIndex n) (chart n (1,f)) ∂conditionalLaw n β 1) /
        Fintype.card (Site 4 n) := by
  have hc : Continuous (fun f : Fluctuation n => chart n (1,f)) :=
    (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp
      (continuous_const.prodMk continuous_id)
  have hi (y : Site 4 n) : Integrable
      (fun f => plaquetteAction (plaquetteEquiv (doubleSite y) p) (chart n (1,f)))
        (conditionalLaw n β 1) :=
    IntegralKernel.integrable_continuous_fun _ ((plaquetteAction _).continuous.comp hc)
  have ht := IntegralKernel.integrable_continuous_fun (conditionalLaw n β 1)
    ((totalAction (doubleIndex n)).continuous.comp hc)
  have hs := integral_mono (integrable_finsetSum Finset.univ (fun y _ => hi y)) ht
    (fun f => sum_translated_plaquette_le p (chart n (1,f)))
  rw [integral_finsetSum Finset.univ (fun y _ => hi y)] at hs
  simp only [integral_plaquetteAction_translation, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hN : (0:ℝ) < Fintype.card (Site 4 n) := by exact_mod_cast Fintype.card_pos
  exact (le_div_iff₀ hN).mpr (by simpa only [mul_comm, Function.comp_apply] using hs)

end Translation

namespace TreeGauge

/-- Chordal Haar-ball mass, independent of lattice volume. -/
def smallBall (r : ℝ) : Set SU2 := {U | length U < r}
def smallBallMass (r : ℝ) : ℝ := (volume : Measure SU2).real (smallBall r)

@[fun_prop] theorem continuous_length : Continuous (fun U : SU2 => length U) := by
  change Continuous (fun U : SU2 => ‖U.val - 1‖)
  fun_prop

theorem isOpen_smallBall (r : ℝ) : IsOpen (smallBall r) :=
  isOpen_lt continuous_length continuous_const

theorem smallBallMass_pos {r : ℝ} (hr : 0 < r) : 0 < smallBallMass r := by
  apply ENNReal.toReal_pos
  · exact ((isOpen_smallBall r).measure_pos volume ⟨1,by simpa [smallBall] using hr⟩).ne'
  · exact measure_ne_top _ _

theorem smallBallMass_le_one (r : ℝ) : smallBallMass r ≤ 1 := measureReal_le_one

def smallFields (n : ℕ) (r : ℝ) : Set (Field n) := Set.pi Set.univ (fun _ => smallBall r)

theorem mem_smallFields (n : ℕ) (r : ℝ) (v : Field n) :
    v ∈ smallFields n r ↔ ∀ l, length (v l) < r := by
  simp [smallFields, smallBall, Set.mem_pi]

theorem measurableSet_smallFields (n : ℕ) (r : ℝ) : MeasurableSet (smallFields n r) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => (isOpen_smallBall r).measurableSet)

theorem measure_smallFields (n : ℕ) (r : ℝ) :
    (volume : Measure (Field n)).real (smallFields n r) =
      (smallBallMass r) ^ Fintype.card (CoTreeLink n) := by
  simp only [smallFields, measureReal_def, volume_pi_pi, Finset.prod_const,
    Finset.card_univ, ENNReal.toReal_pow, smallBallMass]

theorem sectionField_length_le (n : ℕ) (v : Field n) {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ l, length (v l) ≤ r) (l : Link 4 (doubleIndex n)) :
    length (sectionField n 1 v l) ≤ r := by
  obtain ⟨s,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · simpa only [blockIndexEquiv_first, sectionField, chart_first, rawJoin_first,
      Pi.one_apply, map_one_eq_zero] using hr
  · simpa only [blockIndexEquiv_second, sectionField, chart_second, rawJoin_first,
      Pi.one_apply, inv_one, one_mul, map_one_eq_zero] using hr
  · rw [blockIndexEquiv_unused]
    by_cases hj : IsTree j.val
    · simpa only [sectionField, chart_unused, rawJoin_tree n (1,1) v j hj,
        Pi.one_apply, map_one_eq_zero] using hr
    · simpa only [sectionField, chart_unused, rawJoin_cotree n (1,1) v j hj] using hv ⟨j,hj⟩

theorem length_holonomy_le (v : Fin 4 → SU2) {r : ℝ} (hv : ∀ i, length (v i) ≤ r) :
    length (holonomy v) ≤ 4*r := by
  have h0 := map_mul_le_add length (v 0) (v 1)
  have h1 := map_mul_le_add length (v 0*v 1) ((v 2)⁻¹)
  have h2 := map_mul_le_add length (v 0*v 1*(v 2)⁻¹) ((v 3)⁻¹)
  simp only [map_inv_eq_map] at h1 h2
  change length (v 0*v 1*(v 2)⁻¹*(v 3)⁻¹) ≤ _
  linarith [hv 0,hv 1,hv 2,hv 3]

theorem section_potential_le (n : ℕ) (v : Field n) {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ l, length (v l) ≤ r) (p : Plaquette 4 (doubleIndex n)) :
    SU2WilsonBlockIntegration.potential (holonomy (fun i => sectionField n 1 v (linkAt p i))) ≤
      4*r^2 := by
  have h := length_holonomy_le _ (fun i => sectionField_length_le n v hr hv (linkAt p i))
  have hsq := sq_le_sq₀ (apply_nonneg length (holonomy (fun i => sectionField n 1 v (linkAt p i)))) (by positivity : 0 ≤ 4*r)
  have he := hsq.mpr h
  rw [length_sq_potential] at he
  nlinarith

theorem card_fineSite (n : ℕ) :
    Fintype.card (Site 4 (doubleIndex n)) = 16 * Fintype.card (Site 4 n) := by
  have h := Fintype.card_congr (WilsonMaxwellBlock.siteEquiv n)
  simpa [Fintype.card_fun, Nat.mul_comm] using h.symm

theorem card_fineLink (n : ℕ) :
    Fintype.card (Link 4 (doubleIndex n)) = 64 * Fintype.card (Site 4 n) := by
  rw [Fintype.card_prod, card_fineSite]
  norm_num
  ring

theorem card_finePlaquette (n : ℕ) :
    Fintype.card (Plaquette 4 (doubleIndex n)) = 96 * Fintype.card (Site 4 n) := by
  rw [Fintype.card_prod, card_fineSite, show Fintype.card (Plane 4) = 6 by decide]
  ring

theorem card_coTree_le (n : ℕ) : Fintype.card (CoTreeLink n) ≤ 64 * Fintype.card (Site 4 n) := by
  have h := Fintype.card_le_of_injective (fun l : CoTreeLink n => l.val.val)
    (Subtype.val_injective.comp Subtype.val_injective)
  simpa only [card_fineLink] using h

/-! ### Thermal action comparison on the rooted section -/

open SU2WilsonBlockIntegration


private theorem potential_one : potential (1 : SU2) = 0 := by
  have h := traceScore_eq_potential_sub_one (1 : SU2)
  rw [traceScore_one] at h
  linarith

/-- The independent co-tree energy has no redundant gauge coordinates. -/
def coordinateAction (n : ℕ) : C(Field n, ℝ) :=
  ⟨fun v => ∑ l, potential (v l), by fun_prop⟩

theorem sum_section_potential (n : ℕ) (v : Field n) :
    (∑ l : Link 4 (doubleIndex n), potential (sectionField n 1 v l)) = coordinateAction n v := by
  rw [← (blockIndexEquiv 4 n).sum_comp (fun l => potential (sectionField n 1 v l))]
  simp only [Fintype.sum_sum_type, blockIndexEquiv_first,blockIndexEquiv_second,
    blockIndexEquiv_unused,sectionField,chart_first,chart_second,chart_unused,rawJoin_first,
    Pi.one_apply,inv_one,one_mul,potential_one,Finset.sum_const_zero,zero_add]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j : UnusedLink 4 n => IsTree j.val)
    (fun j => potential ((rawJoin n ((1,1),v)).2 j))]
  have ht (j : TreeUnusedLink n) : (rawJoin n ((1,1),v)).2 j.val = 1 := by
    rw [rawJoin_tree n (1,1) v j.val j.property]
    rfl
  have hc (j : CoTreeLink n) : (rawJoin n ((1,1),v)).2 j.val = v j :=
    rawJoin_cotree n (1,1) v j.val j.property
  change (∑ j : TreeUnusedLink n, potential ((rawJoin n ((1,1),v)).2 j.val)) +
    (∑ j : CoTreeLink n, potential ((rawJoin n ((1,1),v)).2 j.val)) = _
  simp only [ht,hc,potential_one,Finset.sum_const_zero,zero_add]
  rfl

theorem sum_section_length_sq (n : ℕ) (v : Field n) :
    (∑l : Link 4 (doubleIndex n),length (sectionField n 1 v l)^2)=∑l : CoTreeLink n,length (v l)^2 := by
  simp only [length_sq_potential,←Finset.mul_sum,sum_section_potential]
  rfl

theorem sum_section_pair_length_sq (n : ℕ) (c : CoarseConfig n) (v w : Field n) :
    (∑l : Link 4 (doubleIndex n),length (sectionField n c v l*(sectionField n c w l)⁻¹)^2)=
      ∑l : CoTreeLink n,length (v l*(w l)⁻¹)^2 := by
  simp only [sectionField_difference,sum_section_length_sq]
  rfl

theorem sum_section_relative_pair_length_sq (n : ℕ) (c : CoarseConfig n) (v w : Field n) :
    (∑l : Link 4 (doubleIndex n),length (sectionField n c (v*referenceField n c) l*
      (sectionField n c (w*referenceField n c) l)⁻¹)^2)=
      ∑l : CoTreeLink n,length (v l*(w l)⁻¹)^2 := by
  rw [sum_section_pair_length_sq]
  apply Finset.sum_congr rfl
  intro l _
  refine congrArg (fun z : SU2 => length z ^ 2) ?_
  change (v l*referenceField n c l)*(w l*referenceField n c l)⁻¹=v l*(w l)⁻¹
  group

def relativeCoordinateAction (n : ℕ) (c : CoarseConfig n) : C(Field n,ℝ) :=
  ⟨fun v => coordinateAction n (v*(referenceField n c)⁻¹), by
    have hm : Continuous (fun v : Field n => v * (referenceField n c)⁻¹) :=
      continuous_id.fun_mul continuous_const
    exact (coordinateAction n).continuous.comp hm⟩

theorem relativeCoordinateAction_eq_sum (n : ℕ) (c : CoarseConfig n) (v : Field n) :
    relativeCoordinateAction n c v=∑l : Link 4 (doubleIndex n),
      potential (sectionField n c v l*(referenceLift c l)⁻¹) := by
  rw [←sectionField_referenceField]
  simp only [sectionField_difference,sum_section_potential]
  rfl

theorem relativeCoordinateAction_le_totalAction (n : ℕ) (c : CoarseConfig n) (v : Field n) :
    relativeCoordinateAction n c v≤4096*totalAction (doubleIndex n) (sectionField n c v) := by
  have h := gaugeFix_relative_energy_le length length_conjugate (sectionField n c v)
  rw [gaugeFix_sectionField,block_sectionField] at h
  simp only [curvatureEnergy,length_sq_potential,←Finset.mul_sum] at h
  rw [←relativeCoordinateAction_eq_sum] at h
  rw [totalAction_apply]
  linarith

theorem relativeCoordinateAction_nonneg (n : ℕ) (c : CoarseConfig n) (v : Field n) :
    0≤relativeCoordinateAction n c v :=
  Finset.sum_nonneg (fun _ _ => (potential_bounds _).1)

theorem totalAction_le_relativeCoordinateAction (n : ℕ) (c : CoarseConfig n) (v : Field n) :
    totalAction (doubleIndex n) (sectionField n c v)≤512*relativeCoordinateAction n c v+8*totalAction n c := by
  let U := sectionField n c v
  let R := referenceLift c
  have hp := pair_curvatureEnergy_le_linkEnergy length length_conjugate U R
  simp only [length_sq_potential,←Finset.mul_sum] at hp
  have hd : (∑p : Plaquette 4 (doubleIndex n),potential
      (holonomy (fun i => U (linkAt p i))*(holonomy (fun i => R (linkAt p i)))⁻¹))≤
      256*relativeCoordinateAction n c v := by
    rw [relativeCoordinateAction_eq_sum]
    dsimp only [U,R] at hp ⊢
    linarith
  have hsum : totalAction (doubleIndex n) U≤
      2*(∑p : Plaquette 4 (doubleIndex n),potential
        (holonomy (fun i => U (linkAt p i))*(holonomy (fun i => R (linkAt p i)))⁻¹))+
      2*totalAction (doubleIndex n) R := by
    simp only [totalAction_apply,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    have h := potential_mul_le (holonomy (fun i => U (linkAt p i))*(holonomy (fun i => R (linkAt p i)))⁻¹)
      (holonomy (fun i => R (linkAt p i)))
    rw [inv_mul_cancel_right] at h
    linarith
  change totalAction (doubleIndex n) U≤_
  change totalAction (doubleIndex n) U≤_ at hsum
  dsimp only [R] at hsum
  rw [totalAction_referenceLift] at hsum
  linarith

theorem totalAction_ge_coarse_relative (n : ℕ) (c : CoarseConfig n) (v : Field n) :
    totalAction n c/8+relativeCoordinateAction n c v/8192≤
      totalAction (doubleIndex n) (sectionField n c v) := by
  have h1 := relativeCoordinateAction_le_totalAction n c v
  have h2 := totalAction_blockField_le n (sectionField n c v)
  rw [block_sectionField] at h2
  linarith

/-- Two rooted sections retain the ordered products at both lattice scales. -/
def twoSectionField (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n)) :
    FineConfig (doubleIndex n) := sectionField (doubleIndex n) (sectionField n c v) w

@[simp] lemma block_twoSectionField (n : ℕ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) :
    blockField (twoSectionField n c v w)=sectionField n c v :=
  block_sectionField (doubleIndex n) _ w

@[simp] lemma block_block_twoSectionField (n : ℕ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) :
    blockField (blockField (twoSectionField n c v w))=c := by
  rw [block_twoSectionField,block_sectionField]

/-- The actual nonlinear fine action pays both relative coordinate energies
and the final coarse action, uniformly in volume and retained field. -/
theorem twoSectionAction_lower (n : ℕ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) :
    totalAction n c/64+relativeCoordinateAction n c v/65536+
      relativeCoordinateAction (doubleIndex n) (sectionField n c v) w/8192≤
        totalAction (doubleIndex (doubleIndex n)) (twoSectionField n c v w) := by
  have h1:=totalAction_ge_coarse_relative n c v
  have h0:=totalAction_ge_coarse_relative (doubleIndex n) (sectionField n c v) w
  dsimp only [twoSectionField]
  linarith

/-- The matching upper comparison keeps the coarse action explicitly. -/
theorem twoSectionAction_upper (n : ℕ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) :
    totalAction (doubleIndex (doubleIndex n)) (twoSectionField n c v w)≤
      512*relativeCoordinateAction (doubleIndex n) (sectionField n c v) w+
        4096*relativeCoordinateAction n c v+64*totalAction n c := by
  have h1:=totalAction_le_relativeCoordinateAction n c v
  have h0:=totalAction_le_relativeCoordinateAction (doubleIndex n) (sectionField n c v) w
  dsimp only [twoSectionField]
  linarith

/-- Reference-relative co-tree coordinates at both actual scales. -/
def twoRelativeSection (n : ℕ) (c : CoarseConfig n) (v : Field n) (w : Field (doubleIndex n)) :
    FineConfig (doubleIndex n) :=
  let v':=v*referenceField n c
  let c':=sectionField n c v'
  twoSectionField n c v' (w*referenceField (doubleIndex n) c')

@[simp] lemma block_block_twoRelativeSection (n : ℕ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) :
    blockField (blockField (twoRelativeSection n c v w))=c := by
  simp only [twoRelativeSection,block_block_twoSectionField]

@[simp] lemma relativeCoordinateAction_mul_reference (n : ℕ) (c : CoarseConfig n) (v : Field n) :
    relativeCoordinateAction n c (v*referenceField n c)=coordinateAction n v := by
  change coordinateAction n ((v*referenceField n c)*(referenceField n c)⁻¹)=_
  rw [mul_inv_cancel_right]

/-- Translation separates the two coordinate energies without changing
any noncommutative multiplication order in the Wilson field. -/
theorem twoRelativeAction_lower (n : ℕ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) :
    totalAction n c/64+coordinateAction n v/65536+coordinateAction (doubleIndex n) w/8192≤
      totalAction (doubleIndex (doubleIndex n)) (twoRelativeSection n c v w) := by
  simpa only [twoRelativeSection,relativeCoordinateAction_mul_reference] using
    twoSectionAction_lower n c (v*referenceField n c)
      (w*referenceField (doubleIndex n) (sectionField n c (v*referenceField n c)))

theorem twoRelativeAction_upper (n : ℕ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) :
    totalAction (doubleIndex (doubleIndex n)) (twoRelativeSection n c v w)≤
      512*coordinateAction (doubleIndex n) w+4096*coordinateAction n v+64*totalAction n c := by
  simpa only [twoRelativeSection,relativeCoordinateAction_mul_reference] using
    twoSectionAction_upper n c (v*referenceField n c)
      (w*referenceField (doubleIndex n) (sectionField n c (v*referenceField n c)))


/-- The two relative fluctuations remain in their original noncommutative
order. The reference carries precisely the twice-retained field. -/
lemma twoRelativeSection_eq_ordered (n : ℕ) (c : CoarseConfig n)
    (v : Field n) (w : Field (doubleIndex n)) :
    twoRelativeSection n c v w=
      sectionField (doubleIndex n) 1 w*referenceLift (sectionField n 1 v)*referenceLift (referenceLift c) := by
  simp only [twoRelativeSection,twoSectionField,sectionField_relative,referenceLift_mul,mul_assoc]

@[simp] lemma twoRelativeSection_one_one (n : ℕ) (c : CoarseConfig n) :
    twoRelativeSection n c 1 1=referenceLift (referenceLift c) :=by
  simp only [twoRelativeSection_eq_ordered,sectionField_one,referenceLift_one,one_mul]

lemma twoRelativeSection_tree (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (w : Field (doubleIndex n)) (l : Link 4 (doubleIndex (doubleIndex n)))
    (hl : IsTree l) : twoRelativeSection n c v w l=1 :=
  sectionField_tree (doubleIndex n) _ _ l hl

lemma block_twoRelativeSection_tree (n : ℕ) (c : CoarseConfig n) (v : Field n)
    (w : Field (doubleIndex n)) (l : Link 4 (doubleIndex n))
    (hl : IsTree l) : blockField (twoRelativeSection n c v w) l=1 := by
  simp only [twoRelativeSection,twoSectionField,block_sectionField]
  exact sectionField_tree n c _ l hl

/-- Two actual scale-four section fields obey the nonlinear comparison.
Only the reference plaquettes at changed bridges must have small curvature. -/
theorem twoRelativeSection_pair_energy_le (n : ℕ) (c : CoarseConfig n)
    (v v' : Field n) (w w' : Field (doubleIndex n))
    (hcurv : ∀p : Plaquette 4 (doubleIndex n),
      twoRelativeSection n c v w (blockPlaquetteBridge p)≠
        twoRelativeSection n c v' w' (blockPlaquetteBridge p) →
      length (holonomy (fun i => twoRelativeSection n c v' w'
        (linkAt (blockPlaquetteTile p (1,1)) i)))≤1/6553600) :
    (∑l,length (twoRelativeSection n c v w l*(twoRelativeSection n c v' w' l)⁻¹)^2)≤
      2684367667200*∑p : Plaquette 4 (doubleIndex (doubleIndex n)),length
        (holonomy (fun i => twoRelativeSection n c v w (linkAt p i))*
          (holonomy (fun i => twoRelativeSection n c v' w' (linkAt p i)))⁻¹)^2 := by
  exact twice_rooted_pair_energy_le n _ _
    (twoRelativeSection_tree n c v w) (twoRelativeSection_tree n c v' w')
    (block_twoRelativeSection_tree n c v w) (block_twoRelativeSection_tree n c v' w')
    (by simp only [block_block_twoRelativeSection]) hcurv

/-- The independent coordinates at both scales have a volume-independent
comparison with the actual fine-field chordal distance. -/
theorem twoRelative_coordinate_pair_energy_le (n : ℕ) (c : CoarseConfig n)
    (v v' : Field n) (w w' : Field (doubleIndex n)) :
    (∑l : CoTreeLink n,length (v l*(v' l)⁻¹)^2)+
      (∑l : CoTreeLink (doubleIndex n),length (w l*(w' l)⁻¹)^2)≤
      19*∑l : Link 4 (doubleIndex (doubleIndex n)),
        length (twoRelativeSection n c v w l*(twoRelativeSection n c v' w' l)⁻¹)^2 := by
  let C:=sectionField n c (v*referenceField n c)
  let D:=sectionField n c (v'*referenceField n c)
  let U:=twoRelativeSection n c v w
  let V:=twoRelativeSection n c v' w'
  have hUC : U=sectionField (doubleIndex n) 1 w*referenceLift C :=
    sectionField_relative (doubleIndex n) C w
  have hVD : V=sectionField (doubleIndex n) 1 w'*referenceLift D :=
    sectionField_relative (doubleIndex n) D w'
  have hw : sectionField (doubleIndex n) 1 w=U*(referenceLift C)⁻¹ :=by rw [hUC,mul_inv_cancel_right]
  have hw' : sectionField (doubleIndex n) 1 w'=V*(referenceLift D)⁻¹ :=by rw [hVD,mul_inv_cancel_right]
  have hsumw:=sum_length_quotient_pair_le U V (referenceLift C) (referenceLift D)
  have hwAt (l : Link 4 (doubleIndex (doubleIndex n))) :
      U l*(referenceLift C l)⁻¹=sectionField (doubleIndex n) 1 w l :=(congrFun hw l).symm
  have hwAt' (l : Link 4 (doubleIndex (doubleIndex n))) :
      V l*(referenceLift D l)⁻¹=sectionField (doubleIndex n) 1 w' l :=(congrFun hw' l).symm
  simp only [hwAt,hwAt'] at hsumw
  rw [sum_section_pair_length_sq] at hsumw
  have href : (∑l : Link 4 (doubleIndex (doubleIndex n)),length (referenceLift C l*(referenceLift D l)⁻¹)^2)=
      8*∑l : Link 4 (doubleIndex n),length (C l*(D l)⁻¹)^2 := by
    have h:=sum_referenceLift (C*D⁻¹) (fun U => length U^2) (by simp)
    simpa only [referenceLift_mul,referenceLift_inv,Pi.mul_apply,Pi.inv_apply] using h
  rw [href] at hsumw
  have hv : (∑l : Link 4 (doubleIndex n),length (C l*(D l)⁻¹)^2)=
      ∑l : CoTreeLink n,length (v l*(v' l)⁻¹)^2 :=sum_section_relative_pair_length_sq n c v v'
  have hmid :=rooted_block_energy_le (pairDifference length length_conjugate)
    (fun l => (U l,V l))
    (fun l hl => Prod.ext (twoRelativeSection_tree n c v w l hl) (twoRelativeSection_tree n c v' w' l hl))
  change (∑l : Link 4 (doubleIndex n),length (blockField U l*(blockField V l)⁻¹)^2)≤
    ∑l : Link 4 (doubleIndex (doubleIndex n)),length (U l*(V l)⁻¹)^2 at hmid
  have hBU : blockField U=C :=block_twoSectionField n c _ _
  have hBV : blockField V=D :=block_twoSectionField n c _ _
  rw [hBU,hBV] at hmid
  change _≤19*∑l : Link 4 (doubleIndex (doubleIndex n)),length (U l*(V l)⁻¹)^2
  linarith

theorem twoRelative_coordinate_curvature_energy_le (n : ℕ) (c : CoarseConfig n)
    (v v' : Field n) (w w' : Field (doubleIndex n))
    (hcurv : ∀p : Plaquette 4 (doubleIndex n),
      twoRelativeSection n c v w (blockPlaquetteBridge p)≠
        twoRelativeSection n c v' w' (blockPlaquetteBridge p) →
      length (holonomy (fun i => twoRelativeSection n c v' w'
        (linkAt (blockPlaquetteTile p (1,1)) i)))≤1/6553600) :
    (∑l : CoTreeLink n,length (v l*(v' l)⁻¹)^2)+
      (∑l : CoTreeLink (doubleIndex n),length (w l*(w' l)⁻¹)^2)≤
      51002985676800*∑p : Plaquette 4 (doubleIndex (doubleIndex n)),length
        (holonomy (fun i => twoRelativeSection n c v w (linkAt p i))*
          (holonomy (fun i => twoRelativeSection n c v' w' (linkAt p i)))⁻¹)^2 := by
  have h1:=twoRelative_coordinate_pair_energy_le n c v v' w w'
  have h2:=twoRelativeSection_pair_energy_le n c v v' w w' hcurv
  linarith

/-- The true independent coordinates of the two-level section inherit the
coercive differential estimate. This is a holonomy estimate, not yet a bound
for the Hessian of the Wilson action. -/
theorem twoRelative_coordinate_tangent_energy_le (n : ℕ) (c : CoarseConfig n)
    (v : ℝ → Field n) (w : ℝ → Field (doubleIndex n))
    (A : CoTreeLink n → Matrix (Fin 2) (Fin 2) ℂ)
    (B : CoTreeLink (doubleIndex n) → Matrix (Fin 2) (Fin 2) ℂ)
    (C : Plaquette 4 (doubleIndex (doubleIndex n)) → Matrix (Fin 2) (Fin 2) ℂ)
    (hcurv : ∀t,∀p : Plaquette 4 (doubleIndex n),
      twoRelativeSection n c (v t) (w t) (blockPlaquetteBridge p)≠
        twoRelativeSection n c (v 0) (w 0) (blockPlaquetteBridge p) →
      length (holonomy (fun i => twoRelativeSection n c (v 0) (w 0)
        (linkAt (blockPlaquetteTile p (1,1)) i)))≤1/6553600)
    (hA : ∀l,HasDerivAt (fun t => (v t l).val) (A l) 0)
    (hB : ∀l,HasDerivAt (fun t => (w t l).val) (B l) 0)
    (hC : ∀p,HasDerivAt (fun t => (holonomy (fun i =>
      twoRelativeSection n c (v t) (w t) (linkAt p i))).val) (C p) 0) :
    (∑l,‖A l‖^2)+(∑l,‖B l‖^2)≤51002985676800*∑p,‖C p‖^2 := by
  classical
  letI : Fintype (CoTreeLink n ⊕ CoTreeLink (doubleIndex n)) :=
    ⟨Finset.univ.disjSum Finset.univ,by rintro (i|i) <;> simp⟩
  let f : CoTreeLink n ⊕ CoTreeLink (doubleIndex n) → ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    Sum.elim (fun l t => (v t l).val) (fun l t => (w t l).val)
  have hf (l : CoTreeLink n ⊕ CoTreeLink (doubleIndex n)) :
      HasDerivAt (f l) (Sum.elim A B l) 0 := by
    cases l with
    | inl l => exact hA l
    | inr l => exact hB l
  have h:=sum_sq_deriv_le_of_sum_sq_sub_le f
    (fun p t => (holonomy (fun i => twoRelativeSection n c (v t) (w t) (linkAt p i))).val)
    (Sum.elim A B) C 51002985676800 hf hC (by
      intro t
      simpa only [f,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,length_mul_inv] using
        twoRelative_coordinate_curvature_energy_le n c (v t) (v 0) (w t) (w 0) (hcurv t))
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using h


/-- Both redundant gauge trees are integrated with their exact Haar factors.
The first marginal is gauge invariant because the original integrand is. -/
theorem integral_twoSection_invariant (n : ℕ) (c : CoarseConfig n)
    (F : C(FineConfig (doubleIndex n),ℝ))
    (hF : ∀(g : Site 4 (doubleIndex (doubleIndex n)) → SU2) U,
      F (gaugeAct g U)=F U) :
    (∫f : Fluctuation n,∫g : Fluctuation (doubleIndex n),
      F (chart (doubleIndex n) (chart n (c,f),g)))=
    ∫v : Field n,∫w : Field (doubleIndex n),F (twoSectionField n c v w) := by
  let D:=PairedLinks.blockedDensity volume (blockIndexEquiv 4 (doubleIndex n)) F
  have hD : ∀(g : Site 4 (doubleIndex n) → SU2) U,D (gaugeAct g U)=D U :=
    blockedDensity_gauge (doubleIndex n) F hF
  change (∫f : Fluctuation n,D (chart n (c,f)))=_
  rw [integral_invariant n c D hD]
  apply integral_congr_ae
  filter_upwards [] with v
  exact integral_invariant (doubleIndex n) (sectionField n c v) F hF

/-- The background-dependent triangular translations retain product Haar;
the finer reference is allowed to depend on the coarser fluctuation. -/
theorem integral_twoRelativeSection (n : ℕ) (c : CoarseConfig n)
    (F : C(FineConfig (doubleIndex n),ℝ)) :
    (∫v : Field n,∫w : Field (doubleIndex n),F (twoRelativeSection n c v w))=
    ∫v : Field n,∫w : Field (doubleIndex n),F (twoSectionField n c v w) := by
  have hinner (v : Field n) :
      (∫w : Field (doubleIndex n),F (twoRelativeSection n c v w))=
      ∫w : Field (doubleIndex n),F (twoSectionField n c (v*referenceField n c) w) := by
    exact integral_mul_right_eq_self
      (fun w : Field (doubleIndex n) => F (twoSectionField n c (v*referenceField n c) w))
      (referenceField (doubleIndex n) (sectionField n c (v*referenceField n c)))
  simp_rw [hinner]
  exact integral_mul_right_eq_self
    (fun v : Field n => ∫w : Field (doubleIndex n),F (twoSectionField n c v w))
    (referenceField n c)

theorem integral_twoRelativeSection_invariant (n : ℕ) (c : CoarseConfig n)
    (F : C(FineConfig (doubleIndex n),ℝ))
    (hF : ∀(g : Site 4 (doubleIndex (doubleIndex n)) → SU2) U,
      F (gaugeAct g U)=F U) :
    (∫f : Fluctuation n,∫g : Fluctuation (doubleIndex n),
      F (chart (doubleIndex n) (chart n (c,f),g)))=
    ∫v : Field n,∫w : Field (doubleIndex n),F (twoRelativeSection n c v w) := by
  rw [integral_twoRelativeSection]
  exact integral_twoSection_invariant n c F hF


theorem coordinateAction_le_totalAction (n : ℕ) (v : Field n) :
    coordinateAction n v ≤ 4096*totalAction (doubleIndex n) (sectionField n 1 v) := by
  have h := gaugeFix_energy_le length length_conjugate (sectionField n 1 v) (block_sectionField n 1 v)
  rw [gaugeFix_sectionField] at h
  simp only [curvatureEnergy,length_sq_potential,← Finset.mul_sum] at h
  rw [sum_section_potential] at h
  rw [totalAction_apply]
  nlinarith

private theorem potential_holonomy_le (v : Fin 4 → SU2) :
    potential (holonomy v) ≤ 4 * ∑ i : Fin 4, potential (v i) := by
  have h := seminorm_holonomy_sq_le length v
  simp only [length_sq_potential,←Finset.mul_sum] at h
  linarith

private theorem sum_linkAt_potential_le (n : ℕ) (U : FineConfig n) (i : Fin 4) :
    (∑ p : Plaquette 4 (doubleIndex n), potential (U (linkAt p i))) ≤
      16 * ∑ l : Link 4 (doubleIndex n), potential (U l) := by
  convert! sum_linkAt_weight_le (fun l => potential (U l))
    (fun l => (potential_bounds (U l)).1) i using 1 <;> norm_num

theorem totalAction_le_coordinateAction (n : ℕ) (v : Field n) :
    totalAction (doubleIndex n) (sectionField n 1 v) ≤ 256*coordinateAction n v := by
  rw [totalAction_apply]
  calc
    _ ≤ ∑ p : Plaquette 4 (doubleIndex n), 4*∑ i : Fin 4, potential (sectionField n 1 v (linkAt p i)) :=
      Finset.sum_le_sum (fun p _ => potential_holonomy_le _)
    _ = 4*∑ i : Fin 4, ∑ p : Plaquette 4 (doubleIndex n), potential (sectionField n 1 v (linkAt p i)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4*∑ _i : Fin 4, 16*∑ l, potential (sectionField n 1 v l) := by
      gcongr with i _
      exact sum_linkAt_potential_le n _ i
    _ = _ := by rw [sum_section_potential]; simp; ring




theorem integral_exp_coordinateAction (n : ℕ) (t : ℝ) :
    (∫ v : Field n, Real.exp (-t*coordinateAction n v)) =
      (Thermal.laplace t)^Fintype.card (CoTreeLink n) := by
  change (∫ v : Field n, Real.exp (-t*∑ l, potential (v l))) = _
  simp_rw [Finset.mul_sum,Real.exp_sum]
  change (∫ v : Field n, ∏ l, Real.exp (-t*potential (v l))
    ∂Measure.pi (fun _ : CoTreeLink n => (volume : Measure SU2))) = _
  simpa only [Thermal.laplace,Finset.prod_const,Finset.card_univ] using
    (integral_fintype_prod_eq_prod (μ := fun _ : CoTreeLink n => (volume : Measure SU2))
      (fun _ : CoTreeLink n => fun U : SU2 => Real.exp (-t*potential U)))

theorem reducedWeight_eq_exp_action (n : ℕ) (β : ℝ) (c : CoarseConfig n) (v : Field n) :
    reducedWeight n β c v = Real.exp (-β*totalAction (doubleIndex n) (sectionField n c v)) := by
  rw [← log_fineDensity_totalAction n β,Real.exp_log (fineDensity_pos n β _)]
  rfl

/-- The exact fiber partition function is sandwiched between product-Haar
one-link integrals, with coupling changes independent of volume. -/
theorem identity_partition_comparison (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (Thermal.laplace (256*β))^Fintype.card (CoTreeLink n) ≤ coarseDensity n β 1 ∧
      coarseDensity n β 1 ≤ (Thermal.laplace (β/4096))^Fintype.card (CoTreeLink n) := by
  rw [← integral_reducedWeight, ← integral_exp_coordinateAction, ← integral_exp_coordinateAction]
  have int {f : Field n → ℝ} (hf : Continuous f) : Integrable f volume :=
    IntegralKernel.integrable_continuous_fun _ hf
  constructor
  · apply integral_mono (int (by fun_prop)) (int (reducedWeight n β 1).continuous)
    intro v
    rw [reducedWeight_eq_exp_action]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (totalAction_le_coordinateAction n v) hβ]
  · apply integral_mono (int (reducedWeight n β 1).continuous) (int (by fun_prop))
    intro v
    rw [reducedWeight_eq_exp_action]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (coordinateAction_le_totalAction n v) hβ]

theorem integral_exp_relativeCoordinateAction (n : ℕ) (c : CoarseConfig n) (t : ℝ) :
    (∫v : Field n,Real.exp (-t*relativeCoordinateAction n c v))=
      (Thermal.laplace t)^Fintype.card (CoTreeLink n) := by
  change (∫v : Field n,Real.exp (-t*coordinateAction n (v*(referenceField n c)⁻¹)))=_
  rw [integral_mul_right_eq_self (fun v : Field n => Real.exp (-t*coordinateAction n v))
    ((referenceField n c)⁻¹),integral_exp_coordinateAction]

theorem integral_exp_affine_relativeCoordinateAction (n : ℕ) (c : CoarseConfig n) (t b : ℝ) :
    (∫v : Field n,Real.exp (-t*relativeCoordinateAction n c v-b))=
      Real.exp (-b)*(Thermal.laplace t)^Fintype.card (CoTreeLink n) := by
  have he (v : Field n) : Real.exp (-t*relativeCoordinateAction n c v-b)=
      Real.exp (-b)*Real.exp (-t*relativeCoordinateAction n c v) := by
    rw [←Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_exp_relativeCoordinateAction]

/-- The exact retained-field normalizer retains its coarse curvature cost. -/
theorem retained_partition_comparison (n : ℕ) {β : ℝ} (hβ : 0≤β) (c : CoarseConfig n) :
    Real.exp (-8*β*totalAction n c)*(Thermal.laplace (512*β))^Fintype.card (CoTreeLink n)≤
      coarseDensity n β c ∧
    coarseDensity n β c≤Real.exp (-(β/8)*totalAction n c)*
      (Thermal.laplace (β/8192))^Fintype.card (CoTreeLink n) := by
  have int {f : Field n → ℝ} (hf : Continuous f) : Integrable f volume :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf
  rw [←integral_reducedWeight]
  constructor
  · calc
      _ = ∫v : Field n,Real.exp (-(512*β)*relativeCoordinateAction n c v-8*β*totalAction n c) := by
        rw [integral_exp_affine_relativeCoordinateAction]
        congr 2 <;> ring
      _ ≤ _ := by
        apply integral_mono (int (by fun_prop)) (int (reducedWeight n β c).continuous)
        intro v
        rw [reducedWeight_eq_exp_action]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left (totalAction_le_relativeCoordinateAction n c v) hβ]
  · calc
      _ ≤ ∫v : Field n,Real.exp (-(β/8192)*relativeCoordinateAction n c v-(β/8)*totalAction n c) := by
        apply integral_mono (int (reducedWeight n β c).continuous) (int (by fun_prop))
        intro v
        rw [reducedWeight_eq_exp_action]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left (totalAction_ge_coarse_relative n c v) hβ]
      _ = _ := by simpa only [neg_mul] using integral_exp_affine_relativeCoordinateAction n c (β/8192) ((β/8)*totalAction n c)

/-- A beta-independent logarithmic partition-ratio cost per independent link. -/
theorem log_identity_partition_ratio_le (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    Real.log (coarseDensity n (β/2) 1) - Real.log (coarseDensity n β 1) ≤
      (Fintype.card (CoTreeLink n) : ℝ)*(8*Real.log 2097152) := by
  have h1 := (identity_partition_comparison n (show 0 ≤ β/2 by positivity)).2
  have h2 := (identity_partition_comparison n hβ.le).1
  have h3 := Thermal.laplace_le_ratio_pow_mul (a := (β/2)/4096) (b := 256*β)
    (by positivity) (by linarith)
  have he : (256*β)/((β/2)/4096) = 2097152 := by field_simp; ring
  rw [he] at h3
  have hpow := pow_le_pow_left₀ (Thermal.laplace_pos _).le h3 (Fintype.card (CoTreeLink n))
  rw [mul_pow] at hpow
  have hZ : coarseDensity n (β/2) 1 ≤ (2097152^8:ℝ)^Fintype.card (CoTreeLink n) *
      coarseDensity n β 1 := h1.trans (hpow.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have hlog := Real.log_le_log (coarseDensity_pos n (β/2) 1) hZ
  rw [Real.log_mul (by positivity) (coarseDensity_pos n β 1).ne',Real.log_pow,Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

/-- The logarithmic partition cost per fine unit cell is uniform in volume. -/
theorem log_identity_partition_ratio_per_fineSite_le (n : ℕ) {β : ℝ} (hβ : 0<β) :
    (Real.log (coarseDensity n (β/2) 1)-Real.log (coarseDensity n β 1)) /
      Fintype.card (Site 4 (doubleIndex n)) ≤ 32*Real.log 2097152 := by
  have hN : (0:ℝ)<Fintype.card (Site 4 n) := by exact_mod_cast Fintype.card_pos
  have hcnt : (Fintype.card (CoTreeLink n):ℝ) ≤64*Fintype.card (Site 4 n) := by
    exact_mod_cast card_coTree_le n
  have hlog : 0≤Real.log (2097152:ℝ) := Real.log_nonneg (by norm_num)
  rw [card_fineSite,Nat.cast_mul,Nat.cast_ofNat]
  apply (div_le_iff₀ (by positivity)).mpr
  have hb := log_identity_partition_ratio_le n hβ
  nlinarith [mul_le_mul_of_nonneg_right hcnt hlog]

/-- Uniform thermal action per coarse cell under the actual nonlinear law. -/
theorem scaled_mean_action_per_cell_le (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    β*(∫ v, totalAction (doubleIndex n) (sectionField n 1 v) ∂reducedLaw n β 1) /
      Fintype.card (Site 4 n) ≤ 1024*Real.log 2097152 := by
  let W := reducedWeight n β 1
  let V := reducedWeight n (β/2) 1
  let S := restrictMark n 1 (totalAction (doubleIndex n))
  have h := boltzmann_mean_action_le_log_partition_ratio volume W V S
    (reducedWeight_pos n β 1) (reducedWeight_pos n (β/2) 1) β (β/2)
    (fun v => log_fineDensity_totalAction n β _) (fun v => log_fineDensity_totalAction n (β/2) _)
  change (β-β/2)*expectation volume W S ≤
    Real.log (∫ v, reducedWeight n (β/2) 1 v) - Real.log (∫ v, reducedWeight n β 1 v) at h
  rw [integral_reducedWeight, integral_reducedWeight] at h
  have hb := h.trans (log_identity_partition_ratio_le n hβ)
  have hcnt : (Fintype.card (CoTreeLink n) : ℝ) ≤ 64*(Fintype.card (Site 4 n):ℝ) :=
    by exact_mod_cast card_coTree_le n
  have hlog : 0 ≤ Real.log (2097152:ℝ) := Real.log_nonneg (by norm_num)
  have hN : (0:ℝ) < Fintype.card (Site 4 n) := by exact_mod_cast Fintype.card_pos
  have he : (∫ v, totalAction (doubleIndex n) (sectionField n 1 v) ∂reducedLaw n β 1) =
      expectation volume W S := integral_normalizedLaw volume W (reducedWeight_pos n β 1) S
  rw [he]
  apply (div_le_iff₀ hN).mpr
  nlinarith [mul_le_mul_of_nonneg_right hcnt hlog]



theorem totalAction_section_le (n : ℕ) (v : Field n) {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ l, length (v l) ≤ r) :
    totalAction (doubleIndex n) (sectionField n 1 v) ≤
      (Fintype.card (Site 4 n) : ℝ)*(384*r^2) := by
  rw [totalAction_apply]
  calc
    _ ≤ ∑ _p : Plaquette 4 (doubleIndex n), 4*r^2 :=
      Finset.sum_le_sum fun p _ => section_potential_le n v hr hv p
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                card_finePlaquette, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- A genuine mean-action bound under the normalized identity-fiber law.
The extensive event is used only to bound log partition per cell. -/
theorem mean_action_per_cell_le (n : ℕ) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    (∫ v, totalAction (doubleIndex n) (sectionField n 1 v) ∂reducedLaw n β 1) /
      Fintype.card (Site 4 n) ≤ 384*r^2 - 64*Real.log (smallBallMass r)/β := by
  let W := reducedWeight n β 1
  let S := restrictMark n 1 (totalAction (doubleIndex n))
  have hS : ∀ v ∈ smallFields n r, S v ≤
      (Fintype.card (Site 4 n) : ℝ)*(384*r^2) := by
    intro v hv
    exact totalAction_section_le n v hr.le (fun l => ((mem_smallFields n r v).mp hv l).le)
  have hlog : ∀ v, Real.log (W v) = -β*S v := fun v => log_fineDensity_totalAction n β _
  have hmean := boltzmann_mean_action_le volume W S (reducedWeight_pos n β 1)
    hβ hlog (smallFields n r) (measurableSet_smallFields n r)
    (by rw [measure_smallFields]; exact pow_pos (smallBallMass_pos hr) _) hS
  rw [measure_smallFields, Real.log_pow] at hmean
  have hcnt : (Fintype.card (CoTreeLink n) : ℝ) ≤
      64*(Fintype.card (Site 4 n) : ℝ) := by exact_mod_cast card_coTree_le n
  have hl : Real.log (smallBallMass r) ≤ 0 :=
    Real.log_nonpos (smallBallMass_pos hr).le (smallBallMass_le_one r)
  have hN : (0:ℝ) < Fintype.card (Site 4 n) := by exact_mod_cast Fintype.card_pos
  have he : (∫ v, totalAction (doubleIndex n) (sectionField n 1 v) ∂reducedLaw n β 1) =
      expectation volume W S := integral_normalizedLaw volume W (reducedWeight_pos n β 1) S
  rw [he]
  apply (div_le_iff₀ hN).mpr
  have hcost := div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_right hcnt hl) hβ.le
  calc
    _ ≤ (Fintype.card (Site 4 n) : ℝ)*(384*r^2) -
        (Fintype.card (CoTreeLink n) : ℝ)*Real.log (smallBallMass r)/β := hmean
    _ ≤ (Fintype.card (Site 4 n) : ℝ)*(384*r^2) -
        64*(Fintype.card (Site 4 n) : ℝ)*Real.log (smallBallMass r)/β :=
      sub_le_sub_left hcost _
    _ = _ := by ring

/-- A local entropy budget with all constants chosen independently of volume. -/
def entropyBudget (β r : ℝ) : ℝ := 384*r^2 - 64*Real.log (smallBallMass r)/β

theorem entropyBudget_nonneg {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) :
    0 ≤ entropyBudget β r := by
  have hlog := Real.log_nonpos (smallBallMass_pos hr).le (smallBallMass_le_one r)
  exact sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hlog) hβ).trans (by positivity))

/-- A volume-uniform bound for each actual Wilson plaquette on the identity
fiber. The extensive partition lower bound has been paid per cell. -/
theorem conditional_plaquette_mean_le (n : ℕ) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (p : Plaquette 4 (doubleIndex n)) :
    (∫ f, plaquetteAction p (chart n (1,f)) ∂conditionalLaw n β 1) ≤ entropyBudget β r := by
  apply (Translation.integral_plaquetteAction_le_mean n β p).trans
  rw [integral_conditional_invariant n β 1 (totalAction (doubleIndex n)) (totalAction_gauge _)]
  exact mean_action_per_cell_le n hβ hr

/-- An explicit weak-coupling threshold for unscaled local energy. No rate
for beta-normalized energy covariance follows from this concentration bound. -/
def localEnergyThreshold (ε : ℝ) : ℝ :=
  max 1 (-128 * Real.log (smallBallMass (Real.sqrt (ε/768))) / ε)

theorem localEnergyThreshold_pos (ε : ℝ) : 0 < localEnergyThreshold ε :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem entropyBudget_le_epsilon {ε : ℝ} (hε : 0 < ε) {β : ℝ}
    (hβ : localEnergyThreshold ε ≤ β) :
    entropyBudget β (Real.sqrt (ε/768)) ≤ ε := by
  have hβpos := (localEnergyThreshold_pos ε).trans_le hβ
  have hr : 0 < Real.sqrt (ε/768) := Real.sqrt_pos.mpr (by positivity)
  unfold entropyBudget
  rw [Real.sq_sqrt (by positivity : 0 ≤ ε/768)]
  have hthr : -128*Real.log (smallBallMass (Real.sqrt (ε/768)))/ε ≤ β :=
    (le_max_right _ _).trans hβ
  have ht := (div_le_iff₀ hε).mp hthr
  have hcost : -64*Real.log (smallBallMass (Real.sqrt (ε/768)))/β ≤ ε/2 := by
    apply (div_le_iff₀ hβpos).mpr
    nlinarith
  calc
    _ = ε/2 + (-64*Real.log (smallBallMass (Real.sqrt (ε/768)))/β) := by ring
    _ ≤ ε/2 + ε/2 := add_le_add le_rfl hcost
    _ = ε := by ring


theorem conditional_plaquette_mean_le_epsilon {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {β : ℝ} (hβ : localEnergyThreshold ε ≤ β) (p : Plaquette 4 (doubleIndex n)) :
    (∫ f, plaquetteAction p (chart n (1,f)) ∂conditionalLaw n β 1) ≤ ε :=
  (conditional_plaquette_mean_le n ((localEnergyThreshold_pos ε).trans_le hβ)
    (Real.sqrt_pos.mpr (by positivity : 0 < ε/768)) p).trans
      (entropyBudget_le_epsilon hε hβ)

/-- The entire gauge-fixed law, tested against arbitrary continuous marks,
is the exact rooted conditional Haar law. -/
theorem integral_conditional_gaugeFix (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (F : C(FineConfig n, ℝ)) :
    (∫ f, F (gaugeFix (chart n (c,f))) ∂conditionalLaw n β c) =
      ∫ v, F (sectionField n c v) ∂reducedLaw n β c := by
  let FG : C(FineConfig n, ℝ) := F.comp ⟨gaugeFix, continuous_gaugeFix⟩
  change (∫ f, FG (chart n (c,f)) ∂conditionalLaw n β c) = _
  rw [integral_conditionalLaw]
  rw [show (∫ v, F (sectionField n c v) ∂reducedLaw n β c) =
      expectation volume (reducedWeight n β c) (restrictMark n c F) from
    integral_normalizedLaw volume (reducedWeight n β c) (reducedWeight_pos n β c) (restrictMark n c F)]
  change (∫ f : Fluctuation n, fineDensity n β (chart n (c,f)) *
      F (gaugeFix (chart n (c,f)))) / coarseDensity n β c = _
  unfold WilsonBlockElimination.expectation
  rw [integral_reducedWeight]
  congr 1
  have h := integral_gaugeFix n c (fineDensity n β * F)
  simpa only [ContinuousMap.mul_apply, gaugeFix, fineDensity_gauge, reducedWeight, restrictMark,
    ContinuousMap.coe_mk] using h

/-- A local plaquette mean budget controls the rooted link mean square. -/
theorem conditional_gaugeFix_mean_square_le_of_plaquette (n : ℕ) (β : ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hmean : ∀ p : Plaquette 4 (doubleIndex n),
      (∫ f, plaquetteAction p (chart n (1,f)) ∂conditionalLaw n β 1) ≤ C)
    (l : Link 4 (doubleIndex n)) :
    (∫ f, ‖(gaugeFix (chart n (1,f)) l).val-1‖^2 ∂conditionalLaw n β 1) ≤
      2048 * C := by
  have hc : Continuous (fun f : Fluctuation n => chart n (1,f)) :=
    (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp
      (continuous_const.prodMk continuous_id)
  have hf : Continuous (fun f : Fluctuation n => ‖(gaugeFix (chart n (1,f)) l).val-1‖^2) := by
    have hg : Continuous (fun f : Fluctuation n => gaugeFix (chart n (1,f)) l) :=
      (continuous_apply l).comp (continuous_gaugeFix.comp hc)
    exact (continuous_length.comp hg).pow 2
  have hp (f : Fluctuation n) : ‖(gaugeFix (chart n (1,f)) l).val-1‖^2 ≤
      256 * ∑ p ∈ linkNeighborhood l, plaquetteAction p (chart n (1,f)) := by
    have h := su2_gaugeFix_local_le (chart n (1,f)) (block_chart n _) l
    change length (gaugeFix (chart n (1,f)) l)^2 ≤
      64*∑ p ∈ linkNeighborhood l, length (holonomy (fun i => chart n (1,f) (linkAt p i)))^2 at h
    simp only [length_sq_potential, ← plaquetteAction_apply, ← Finset.mul_sum] at h
    change length (gaugeFix (chart n (1,f)) l)^2 ≤ _
    rw [length_sq_potential]
    convert h using 1 <;> ring
  have hi (p : Plaquette 4 (doubleIndex n)) : Integrable
      (fun f => plaquetteAction p (chart n (1,f))) (conditionalLaw n β 1) :=
    IntegralKernel.integrable_continuous_fun _ ((plaquetteAction p).continuous.comp hc)
  have hs : Integrable (fun f : Fluctuation n =>
      256 * ∑ p ∈ linkNeighborhood l, plaquetteAction p (chart n (1,f))) (conditionalLaw n β 1) :=
    (integrable_finsetSum (linkNeighborhood l) (fun p _ => hi p)).const_mul 256
  have h := integral_mono (IntegralKernel.integrable_continuous_fun _ hf) hs hp
  rw [integral_const_mul, integral_finsetSum _ (fun p _ => hi p)] at h
  apply h.trans
  calc
    _ ≤ 256 * ∑ _p ∈ linkNeighborhood l, C := by
      gcongr with p _
      exact hmean p
    _ = 256 * ((linkNeighborhood l).card : ℝ) * C := by simp; ring
    _ ≤ 256 * 8 * C := by
      gcongr
      exact_mod_cast card_linkNeighborhood_le l
    _ = _ := by ring


/-- Local mean-square fluctuation control under the actual normalized law. -/
theorem conditional_gaugeFix_mean_square_le (n : ℕ) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (l : Link 4 (doubleIndex n)) :
    (∫ f, ‖(gaugeFix (chart n (1,f)) l).val-1‖^2 ∂conditionalLaw n β 1) ≤
      2048 * entropyBudget β r :=
  conditional_gaugeFix_mean_square_le_of_plaquette n β (entropyBudget_nonneg hβ.le hr)
    (fun p => conditional_plaquette_mean_le n hβ hr p) l

/-- A volume- and coupling-independent plaquette energy budget. -/
def thermalPlaquetteBudget : ℝ := 1024*Real.log 2097152

/-- Rooted link budget in squared Hilbert--Schmidt normalization. -/
def thermalLinkBudget : ℝ := 2048*thermalPlaquetteBudget

theorem thermalPlaquetteBudget_pos : 0 < thermalPlaquetteBudget :=
  mul_pos (by norm_num) (Real.log_pos (by norm_num))

theorem thermalLinkBudget_pos : 0 < thermalLinkBudget :=
  mul_pos (by norm_num) thermalPlaquetteBudget_pos

/-- Actual beta-normalized local Wilson energy, with its constant fixed
before positive coupling, volume and plaquette position. -/
theorem conditional_scaled_plaquette_mean_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (p : Plaquette 4 (doubleIndex n)) :
    (∫ f, β*plaquetteAction p (chart n (1,f)) ∂conditionalLaw n β 1) ≤ thermalPlaquetteBudget := by
  rw [integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (Translation.integral_plaquetteAction_le_mean n β p) hβ.le
  rw [integral_conditional_invariant n β 1 (totalAction (doubleIndex n)) (totalAction_gauge _),
    ← mul_div_assoc] at h
  exact h.trans (scaled_mean_action_per_cell_le n hβ)

/-- The first thermal-scale moment of the actual rooted Wilson fluctuation.
No small-field event, Gaussian replacement or volume-dependent constant is used. -/
theorem conditional_scaled_gaugeFix_mean_square_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (l : Link 4 (doubleIndex n)) :
    (∫ f, β*‖(gaugeFix (chart n (1,f)) l).val-1‖^2 ∂conditionalLaw n β 1) ≤ thermalLinkBudget := by
  have hm (p : Plaquette 4 (doubleIndex n)) :
      (∫ f, plaquetteAction p (chart n (1,f)) ∂conditionalLaw n β 1) ≤ thermalPlaquetteBudget/β := by
    have h := conditional_scaled_plaquette_mean_le n hβ p
    rw [integral_const_mul] at h
    apply (le_div_iff₀ hβ).mpr
    simpa only [mul_comm] using h
  have h := conditional_gaugeFix_mean_square_le_of_plaquette n β
    (div_nonneg thermalPlaquetteBudget_pos.le hβ.le) hm l
  rw [integral_const_mul]
  calc
    _ ≤ β*(2048*(thermalPlaquetteBudget/β)) := mul_le_mul_of_nonneg_left h hβ.le
    _ = thermalLinkBudget := by unfold thermalLinkBudget; field_simp

/-- The same physical moment under the exact co-tree Haar law. -/
theorem reduced_scaled_link_mean_square_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (l : Link 4 (doubleIndex n)) :
    (∫ v, β*‖(sectionField n 1 v l).val-1‖^2 ∂reducedLaw n β 1) ≤ thermalLinkBudget := by
  let F : C(FineConfig n, ℝ) := ⟨fun U => β*length (U l)^2, by fun_prop⟩
  have he := integral_conditional_gaugeFix n β 1 F
  have h := conditional_scaled_gaugeFix_mean_square_le n hβ l
  exact he.ge.trans h

/-- An identity-centered retained link has a deterministic background cost. -/
theorem conditional_scaled_retained_link (n : ℕ) (β : ℝ) (c : CoarseConfig n)
    (l : Link 4 n) :
    (∫ f, β*‖(gaugeFix (chart n (c,f)) (blockEdge l 1)).val-1‖^2 ∂conditionalLaw n β c) =
      β*‖(c l).val-1‖^2 := by
  simp only [gaugeFix_chart_second]
  simp

theorem plaquetteAction_const {n : ℕ} (p : Plaquette 4 n) (g : SU2) :
    plaquetteAction p (fun _=>g)=0 := by
  rw [plaquetteAction_apply]
  have hh : holonomy (fun _ : Fin 4 => g)=1 := by unfold holonomy;group
  rw [hh]
  have h := SU2WilsonBlockIntegration.traceScore_eq_potential_sub_one (1:SU2)
  rw [SU2WilsonBlockIntegration.traceScore_one] at h
  linarith

/-- Even a flat retained field obstructs identity-centered estimates in the
fixed coarse-anchor gauge. A relative background is indispensable. -/
theorem not_uniform_identity_centered_flat_background (n : ℕ) (β₀ C : ℝ) :
    ∃ (β : ℝ) (c : CoarseConfig n) (l : Link 4 n), 0<β ∧ β₀≤β ∧
      (∀ p : Plaquette 4 n,plaquetteAction p c=0) ∧
      C < (∫ f,β*‖(gaugeFix (chart n (c,f)) (blockEdge l 1)).val-1‖^2 ∂conditionalLaw n β c) := by
  refine ⟨|β₀|+|C|+1,fun _=>su2CartanElement Real.pi,(0,0),
    by positivity,by linarith [le_abs_self β₀,abs_nonneg C],
    fun p=>plaquetteAction_const p _,?_⟩
  rw [conditional_scaled_retained_link]
  have hlength : length (su2CartanElement Real.pi)^2=8 := by
    rw [length_sq_potential]
    have h := SU2WilsonBlockIntegration.traceScore_flip (1 : SU2)
    rw [mul_one,SU2WilsonBlockIntegration.traceScore_one,
      SU2WilsonBlockIntegration.traceScore_eq_potential_sub_one] at h
    linarith
  change C < (|β₀|+|C|+1)*length (su2CartanElement Real.pi)^2
  rw [hlength]
  linarith [le_abs_self C,abs_nonneg C,abs_nonneg β₀]


/-- No coupling threshold makes identity-centered thermal bounds uniform
over arbitrary retained fields. Relative centering or a controlled background
is necessary. -/
theorem not_uniform_identity_centered_background (n : ℕ) (β₀ C : ℝ) :
    ∃ (β : ℝ) (c : CoarseConfig n) (l : Link 4 n), 0 < β ∧ β₀ ≤ β ∧
      C < (∫ f, β*‖(gaugeFix (chart n (c,f)) (blockEdge l 1)).val-1‖^2
        ∂conditionalLaw n β c) := by
  obtain ⟨β,c,l,hβ,hβ₀,_,h⟩ := not_uniform_identity_centered_flat_background n β₀ C
  exact ⟨β,c,l,hβ,hβ₀,h⟩


open WilsonMaxwellBlock WilsonMaxwellBlock.LocalRemainder

/-- The genuine quadratic plaquette evaluated on the rooted group increments,
under the nonlinear measure. It is not a change to Gaussian coordinates. -/
def quadraticPlaquetteAction (n : ℕ) (p : Plaquette 4 (doubleIndex n)) : C(FineConfig n, ℝ) :=
  ⟨fun U => (1/4:ℝ)*matrixSquare (linearPlaquette (fun i => gaugeFix U (linkAt p i))), by
    have hc (i : Fin 4) : Continuous (fun U : FineConfig n => increment (gaugeFix U (linkAt p i))) := by
      unfold increment
      have ht := (continuous_apply (linkAt p i)).comp (continuous_gaugeFix (n := n) (E := SU2))
      have hs := (continuous_subtype_val.comp ht).sub (continuous_const (y := 1))
      exact hs
    have hl : Continuous (fun U : FineConfig n => linearPlaquette (fun i => gaugeFix U (linkAt p i))) :=
      ((hc 0).add (hc 1)).sub (hc 2) |>.sub (hc 3)
    simp_rw [← norm_sq_eq_matrixSquare]
    exact (continuous_const (y := (1/4:ℝ))).mul (hl.norm.pow 2)⟩

/-- A vanishing integrated error for bounded Lipschitz tests of normalized
local energies. Both energies are evaluated under the actual Wilson law.
The bound includes all large-field configurations and all lattice volumes. -/
private theorem bounded_energy_test_error_cube (n : ℕ) {s : ℝ} (hs : 0 < s)
    (p : Plaquette 4 (doubleIndex n)) (Φ : ℝ → ℝ) (hΦ : LipschitzWith 1 Φ)
    (hbound : ∀ x, |Φ x| ≤ 1) :
    (∫ f, |Φ (s^3*plaquetteAction p (chart n (1,f))) -
      Φ (s^3*quadraticPlaquetteAction n p (chart n (1,f)))| ∂conditionalLaw n (s^3) 1) ≤
        1092*thermalLinkBudget/s := by
  let v (f : Fluctuation n) (i : Fin 4) := gaugeFix (chart n (1,f)) (linkAt p i)
  let r (f : Fluctuation n) := ∑ i : Fin 4, length (v f i)
  have hc : Continuous (fun f : Fluctuation n => chart n (1,f)) :=
    (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp (continuous_const.prodMk continuous_id)
  have hv (i : Fin 4) : Continuous (fun f : Fluctuation n => v f i) :=
    (continuous_apply _).comp (continuous_gaugeFix.comp hc)
  have hr (f : Fluctuation n) : 0 ≤ r f := Finset.sum_nonneg (fun i _ => apply_nonneg length _)
  have hincr (f : Fluctuation n) (i : Fin 4) : ‖increment (v f i)‖ ≤ r f :=
    Finset.single_le_sum (fun j _ => apply_nonneg length _) (Finset.mem_univ i)
  have hquad (f : Fluctuation n) :
      (s^3/4)*matrixSquare (linearPlaquette (v f)) = s^3*quadraticPlaquetteAction n p (chart n (1,f)) := by
    change (s^3/4)*matrixSquare (linearPlaquette (v f)) = s^3*((1/4:ℝ)*matrixSquare (linearPlaquette (v f)))
    ring
  have hg (f : Fluctuation n) : SU2WilsonBlockIntegration.potential (holonomy (v f)) =
      plaquetteAction p (chart n (1,f)) := by
    change SU2WilsonBlockIntegration.potential (holonomy (fun i => gaugeFix (chart n (1,f)) (linkAt p i))) = _
    rw [← plaquetteAction_apply]
    exact plaquetteAction_gauge p _ _
  have hp (f : Fluctuation n) :
      |Φ (s^3*plaquetteAction p (chart n (1,f))) - Φ (s^3*quadraticPlaquetteAction n p (chart n (1,f)))| ≤
        273*s^2*∑ i : Fin 4, length (v f i)^2 := by
    have h := bounded_test_quadratic_error_le (v f) (hr f) hs.le (hincr f) Φ hΦ hbound
    rw [hg,hquad] at h
    have hcauchy := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin 4 => length (v f i))
    simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at hcauchy
    have hmul := mul_le_mul_of_nonneg_left hcauchy (show 0 ≤ (273/4:ℝ)*s^2 by positivity)
    exact h.trans (by dsimp only [r]; nlinarith)
  have hφc := hΦ.continuous
  have hi (i : Fin 4) : Integrable (fun f => length (v f i)^2) (conditionalLaw n (s^3) 1) :=
    IntegralKernel.integrable_continuous_fun _ ((continuous_length.comp (hv i)).pow 2)
  have hleft : Integrable (fun f => |Φ (s^3*plaquetteAction p (chart n (1,f))) -
      Φ (s^3*quadraticPlaquetteAction n p (chart n (1,f)))|) (conditionalLaw n (s^3) 1) :=
    IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hright : Integrable (fun f => 273*s^2*∑ i : Fin 4, length (v f i)^2) (conditionalLaw n (s^3) 1) :=
    (integrable_finsetSum _ (fun i _ => hi i)).const_mul _
  have h := integral_mono hleft hright hp
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)] at h
  apply h.trans
  have hi' (i : Fin 4) : (∫ f, length (v f i)^2 ∂conditionalLaw n (s^3) 1) ≤ thermalLinkBudget/s^3 := by
    apply (le_div_iff₀ (pow_pos hs 3)).mpr
    have hh := conditional_scaled_gaugeFix_mean_square_le n (pow_pos hs 3) (linkAt p i)
    rw [integral_const_mul] at hh
    change (∫ f, ‖(gaugeFix (chart n (1,f)) (linkAt p i)).val-1‖^2 ∂conditionalLaw n (s^3) 1)*s^3 ≤ thermalLinkBudget
    simpa only [mul_comm] using hh
  calc
    _ ≤ 273*s^2*∑ _i : Fin 4, thermalLinkBudget/s^3 := by gcongr with i _; exact hi' i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp; ring


/-- A normalized covariance comparison for bounded local energy tests, uniform
in volume and positions. Both covariances use the same nonlinear Wilson law;
no spatial decay or Gaussian-measure comparison is inferred. -/
private theorem bounded_energy_covariance_error_cube (n : ℕ) {s : ℝ} (hs : 0 < s)
    (p q : Plaquette 4 (doubleIndex n)) (Φ Ψ : ℝ → ℝ)
    (hΦ : LipschitzWith 1 Φ) (hΨ : LipschitzWith 1 Ψ)
    (hΦbound : ∀ x, |Φ x| ≤ 1) (hΨbound : ∀ x, |Ψ x| ≤ 1) :
    |ProbabilityTheory.covariance
        (fun f => Φ (s^3*plaquetteAction p (chart n (1,f))))
        (fun f => Ψ (s^3*plaquetteAction q (chart n (1,f)))) (conditionalLaw n (s^3) 1) -
      ProbabilityTheory.covariance
        (fun f => Φ (s^3*quadraticPlaquetteAction n p (chart n (1,f))))
        (fun f => Ψ (s^3*quadraticPlaquetteAction n q (chart n (1,f)))) (conditionalLaw n (s^3) 1)| ≤
      4368*thermalLinkBudget/s := by
  have hc : Continuous (fun f : Fluctuation n => chart n (1,f)) :=
    (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp (continuous_const.prodMk continuous_id)
  have hΦc := hΦ.continuous
  have hΨc := hΨ.continuous
  let F : C(Fluctuation n, ℝ) := ⟨fun f => Φ (s^3*plaquetteAction p (chart n (1,f))), by fun_prop⟩
  let G : C(Fluctuation n, ℝ) := ⟨fun f => Ψ (s^3*plaquetteAction q (chart n (1,f))), by fun_prop⟩
  let f : C(Fluctuation n, ℝ) := ⟨fun f => Φ (s^3*quadraticPlaquetteAction n p (chart n (1,f))), by fun_prop⟩
  let g : C(Fluctuation n, ℝ) := ⟨fun f => Ψ (s^3*quadraticPlaquetteAction n q (chart n (1,f))), by fun_prop⟩
  let H : C(Fluctuation n, ℝ) := ⟨fun x => |F x-f x|, by fun_prop⟩
  let J : C(Fluctuation n, ℝ) := ⟨fun x => |G x-g x|, by fun_prop⟩
  let W := fiberWeight n (s^3) 1
  have hW := fiberWeight_pos n (s^3) 1
  have h := abs_covariance_sub_le_mean_envelopes volume W F G f g H J hW
    (fun x => hΦbound _) (fun x => hΨbound _) (fun _ => le_rfl) (fun _ => le_rfl)
  have hH : expectation volume W H ≤ 1092*thermalLinkBudget/s := by
    rw [← integral_normalizedLaw volume W hW H]
    exact bounded_energy_test_error_cube n hs p Φ hΦ hΦbound
  have hJ : expectation volume W J ≤ 1092*thermalLinkBudget/s := by
    rw [← integral_normalizedLaw volume W hW J]
    exact bounded_energy_test_error_cube n hs q Ψ hΨ hΨbound
  change |ProbabilityTheory.covariance F G (normalizedLaw volume W) -
    ProbabilityTheory.covariance f g (normalizedLaw volume W)| ≤ _
  rw [covariance_normalizedLaw volume W hW F G,covariance_normalizedLaw volume W hW f g]
  exact h.trans (by nlinarith [show 4368*thermalLinkBudget/s = 4*(1092*thermalLinkBudget/s) by ring])

/-- Uniform integrated comparison of bounded Lipschitz energy tests at the
physical normalization beta. Both marks use the actual nonlinear fiber law. -/
theorem conditional_bounded_energy_test_error (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (p : Plaquette 4 (doubleIndex n)) (Φ : ℝ → ℝ) (hΦ : LipschitzWith 1 Φ)
    (hbound : ∀ x, |Φ x| ≤ 1) :
    (∫ f, |Φ (β*plaquetteAction p (chart n (1,f))) -
      Φ (β*quadraticPlaquetteAction n p (chart n (1,f)))| ∂conditionalLaw n β 1) ≤
        1092*thermalLinkBudget/β^(1/3:ℝ) := by
  have hs : 0 < β^(1/3:ℝ) := Real.rpow_pos_of_pos hβ _
  have he : (β^(1/3:ℝ))^3=β := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hβ.le]
    norm_num
  simpa only [he] using bounded_energy_test_error_cube n hs p Φ hΦ hbound

/-- A beta-normalized bounded-observable covariance comparison under one
actual Wilson law. The bound has no spatial weight and no Gaussian law. -/
theorem conditional_bounded_energy_covariance_error (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (p q : Plaquette 4 (doubleIndex n)) (Φ Ψ : ℝ → ℝ)
    (hΦ : LipschitzWith 1 Φ) (hΨ : LipschitzWith 1 Ψ)
    (hΦbound : ∀ x, |Φ x| ≤ 1) (hΨbound : ∀ x, |Ψ x| ≤ 1) :
    |ProbabilityTheory.covariance
        (fun f => Φ (β*plaquetteAction p (chart n (1,f))))
        (fun f => Ψ (β*plaquetteAction q (chart n (1,f)))) (conditionalLaw n β 1) -
      ProbabilityTheory.covariance
        (fun f => Φ (β*quadraticPlaquetteAction n p (chart n (1,f))))
        (fun f => Ψ (β*quadraticPlaquetteAction n q (chart n (1,f)))) (conditionalLaw n β 1)| ≤
      4368*thermalLinkBudget/β^(1/3:ℝ) := by
  have hs : 0 < β^(1/3:ℝ) := Real.rpow_pos_of_pos hβ _
  have he : (β^(1/3:ℝ))^3=β := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hβ.le]
    norm_num
  simpa only [he] using bounded_energy_covariance_error_cube n hs p q Φ Ψ hΦ hΨ hΦbound hΨbound

/-- Every positive local plaquette moment controls the same rooted link moment. -/
theorem conditional_scaled_link_moment_of_plaquette (n : ℕ) {β C : ℝ}
    (hβ : 0 ≤ β) (hC : 0 ≤ C) (k : ℕ)
    (hmean : ∀ p : Plaquette 4 (doubleIndex n),
      (∫ f, (β*plaquetteAction p (chart n (1,f)))^(k+1) ∂conditionalLaw n β 1) ≤ C)
    (l : Link 4 (doubleIndex n)) :
    (∫ f, (β*‖(gaugeFix (chart n (1,f)) l).val-1‖^2)^(k+1) ∂conditionalLaw n β 1) ≤
      2048^(k+1)*C := by
  have hc : Continuous (fun f : Fluctuation n => chart n (1,f)) :=
    (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp (continuous_const.prodMk continuous_id)
  have hg : Continuous (fun f : Fluctuation n => gaugeFix (chart n (1,f)) l) :=
    (continuous_apply l).comp (continuous_gaugeFix.comp hc)
  have hp (f : Fluctuation n) : β*length (gaugeFix (chart n (1,f)) l)^2 ≤
      256*∑ p ∈ linkNeighborhood l, β*plaquetteAction p (chart n (1,f)) := by
    have h := su2_gaugeFix_local_le (chart n (1,f)) (block_chart n _) l
    change length (gaugeFix (chart n (1,f)) l)^2 ≤
      64*∑ p ∈ linkNeighborhood l, length (holonomy (fun i => chart n (1,f) (linkAt p i)))^2 at h
    simp only [length_sq_potential,← plaquetteAction_apply,← Finset.mul_sum] at h
    have hh := mul_le_mul_of_nonneg_left h hβ
    change β*length (gaugeFix (chart n (1,f)) l)^2 ≤ _
    rw [length_sq_potential,← Finset.mul_sum]
    convert hh using 1 <;> try rfl
    all_goals ring
  have hpot (p : Plaquette 4 (doubleIndex n)) (f : Fluctuation n) :
      0 ≤ β*plaquetteAction p (chart n (1,f)) :=
    by rw [plaquetteAction_apply]; exact mul_nonneg hβ (SU2WilsonBlockIntegration.potential_bounds _).1
  have hpoint (f : Fluctuation n) :
      (β*length (gaugeFix (chart n (1,f)) l)^2)^(k+1) ≤
      256^(k+1)*8^k*∑ p ∈ linkNeighborhood l, (β*plaquetteAction p (chart n (1,f)))^(k+1) := by
    have hpow := pow_le_pow_left₀ (show 0 ≤ β*length (gaugeFix (chart n (1,f)) l)^2 by positivity) (hp f) (k+1)
    have hj := pow_sum_le_card_mul_sum_pow (s := linkNeighborhood l)
      (f := fun p => β*plaquetteAction p (chart n (1,f))) (fun p _ => hpot p f) k
    have hcard : ((linkNeighborhood l).card : ℝ) ≤ 8 := by exact_mod_cast card_linkNeighborhood_le l
    calc
      _ ≤ (256*∑ p ∈ linkNeighborhood l, β*plaquetteAction p (chart n (1,f)))^(k+1) := hpow
      _ = 256^(k+1)*(∑ p ∈ linkNeighborhood l, β*plaquetteAction p (chart n (1,f)))^(k+1) := mul_pow _ _ _
      _ ≤ 256^(k+1)*(((linkNeighborhood l).card : ℝ)^k*
          ∑ p ∈ linkNeighborhood l, (β*plaquetteAction p (chart n (1,f)))^(k+1)) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
      _ ≤ 256^(k+1)*(8^k*∑ p ∈ linkNeighborhood l, (β*plaquetteAction p (chart n (1,f)))^(k+1)) := by
        gcongr
        exact Finset.sum_nonneg (fun p _ => pow_nonneg (hpot p f) _)
      _ = _ := by ring
  have hi (p : Plaquette 4 (doubleIndex n)) : Integrable
      (fun f => (β*plaquetteAction p (chart n (1,f)))^(k+1)) (conditionalLaw n β 1) :=
    IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hf : Integrable (fun f : Fluctuation n => (β*length (gaugeFix (chart n (1,f)) l)^2)^(k+1))
      (conditionalLaw n β 1) :=
    IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hh := integral_mono hf
    ((integrable_finsetSum _ (fun p _ => hi p)).const_mul (256^(k+1)*8^k)) hpoint
  rw [integral_const_mul,integral_finsetSum _ (fun p _ => hi p)] at hh
  apply hh.trans
  calc
    _ ≤ 256^(k+1)*8^k*∑ _p ∈ linkNeighborhood l, C := by gcongr with p _; exact hmean p
    _ ≤ 256^(k+1)*8^k*(8*C) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      gcongr
      exact_mod_cast card_linkNeighborhood_le l
    _ = _ := by rw [show (2048:ℝ)=256*8 by norm_num,mul_pow,pow_succ (8:ℝ)]; ring

/-- A single local source insertion retains the complete Wilson action and
its exact normalization denominator. -/
theorem plaquette_source_eq_partition_ratio (n : ℕ) (β t : ℝ) (c : CoarseConfig n)
    (p : Plaquette 4 (doubleIndex n)) :
    (∫ f, Real.exp (t*β*plaquetteAction p (chart n (c,f))) ∂conditionalLaw n β c) =
      (∫ f : Fluctuation n, fineDensity n β (chart n (c,f))*
        Real.exp (t*β*plaquetteAction p (chart n (c,f))))/coarseDensity n β c := by
  let F : C(FineConfig n,ℝ) := ⟨fun U => Real.exp (t*β*plaquetteAction p U), by fun_prop⟩
  exact integral_conditionalLaw n β c F

/-- Every positive link moment follows from one local exponential source bound.
The source bound is an explicit additional hypothesis on the actual law. -/
theorem conditional_scaled_link_moment_of_source (n : ℕ) {β t M : ℝ}
    (hβ : 0 ≤ β) (ht : 0 < t) (hM : 0 ≤ M)
    (hsource : ∀ p : Plaquette 4 (doubleIndex n),
      (∫ f, Real.exp (t*β*plaquetteAction p (chart n (1,f))) ∂conditionalLaw n β 1) ≤ M)
    (k : ℕ) (l : Link 4 (doubleIndex n)) :
    (∫ f, (β*‖(gaugeFix (chart n (1,f)) l).val-1‖^2)^(k+1) ∂conditionalLaw n β 1) ≤
      2048^(k+1)*((k+1).factorial : ℝ)*M/t^(k+1) := by
  have hc : Continuous (fun f : Fluctuation n => chart n (1,f)) :=
    (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp (continuous_const.prodMk continuous_id)
  have hp (p : Plaquette 4 (doubleIndex n)) :
      (∫ f, (β*plaquetteAction p (chart n (1,f)))^(k+1) ∂conditionalLaw n β 1) ≤
        ((k+1).factorial : ℝ)*M/t^(k+1) := by
    let H : C(Fluctuation n,ℝ) := ⟨fun f => β*plaquetteAction p (chart n (1,f)), by fun_prop⟩
    have hH (f : Fluctuation n) : 0 ≤ H f := by
      change 0 ≤ β*plaquetteAction p (chart n (1,f))
      rw [plaquetteAction_apply]
      exact mul_nonneg hβ (SU2WilsonBlockIntegration.potential_bounds _).1
    have hs : expectation volume (fiberWeight n β 1) ⟨fun f => Real.exp (t*H f), by fun_prop⟩ ≤ M := by
      rw [← integral_normalizedLaw volume _ (fiberWeight_pos n β 1)]
      change (∫ f, Real.exp (t*(β*plaquetteAction p (chart n (1,f)))) ∂conditionalLaw n β 1) ≤ M
      simpa only [mul_assoc] using hsource p
    have h := expectation_pow_le_of_exp volume (fiberWeight n β 1) H (fiberWeight_pos n β 1) hH ht hs (k+1)
    rw [← integral_normalizedLaw volume _ (fiberWeight_pos n β 1)] at h
    exact h
  have h := conditional_scaled_link_moment_of_plaquette n hβ (by positivity) k hp l
  convert h using 1 <;> try rfl
  all_goals ring

/-- Sixth rooted-link moments pay the full normalized cubic remainder in L2.
No small-field event is omitted and the measure remains the nonlinear law. -/
theorem conditional_remainder_sq_le_of_sixth (n : ℕ) {β C : ℝ} (hβ : 0 < β)
    (p : Plaquette 4 (doubleIndex n))
    (hmean : ∀ i : Fin 4,
      (∫ f, (β*‖(gaugeFix (chart n (1,f)) (linkAt p i)).val-1‖^2)^3
        ∂conditionalLaw n β 1) ≤ C) :
    (∫ f, (β*plaquetteAction p (chart n (1,f)) -
      β*quadraticPlaquetteAction n p (chart n (1,f)))^2 ∂conditionalLaw n β 1) ≤ 298116*C/β := by
  have hc : Continuous (fun f : Fluctuation n => chart n (1,f)) :=
    (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp (continuous_const.prodMk continuous_id)
  let v (f : Fluctuation n) (i : Fin 4) := gaugeFix (chart n (1,f)) (linkAt p i)
  have hv (i : Fin 4) : Continuous (fun f : Fluctuation n => v f i) :=
    (continuous_apply _).comp (continuous_gaugeFix.comp hc)
  have hi (i : Fin 4) : Integrable (fun f => (β*length (v f i)^2)^3) (conditionalLaw n β 1) :=
    IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hp (f : Fluctuation n) :
      (β*plaquetteAction p (chart n (1,f))-β*quadraticPlaquetteAction n p (chart n (1,f)))^2 ≤
        (74529/β)*∑ i : Fin 4, (β*length (v f i)^2)^3 := by
    have h := scaled_remainder_sq_le_sixth (v f) hβ
    have hg : SU2WilsonBlockIntegration.potential (holonomy (v f)) = plaquetteAction p (chart n (1,f)) := by
      change SU2WilsonBlockIntegration.potential (holonomy (fun i => gaugeFix (chart n (1,f)) (linkAt p i))) = _
      rw [← plaquetteAction_apply]
      exact plaquetteAction_gauge p _ _
    rw [hg] at h
    convert h using 1 <;> try rfl
    change (_ - β*((1/4:ℝ)*_))^2=(_-(β/4)*_)^2
    ring
  have hu := ((((plaquetteAction p).continuous.comp hc).const_mul β).sub
    (((quadraticPlaquetteAction n p).continuous.comp hc).const_mul β)).pow 2
  have h := integral_mono (IntegralKernel.integrable_continuous_fun _ hu)
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul (74529/β)) hp
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)] at h
  apply h.trans
  calc
    _ ≤ (74529/β)*∑ _i : Fin 4, C := by gcongr with i _; exact hmean i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

/-- The square-root form is the real L2 norm of the normalized remainder. -/
theorem conditional_remainder_l2_le_of_sixth (n : ℕ) {β C : ℝ} (hβ : 0 < β)
    (hC : 0 ≤ C) (p : Plaquette 4 (doubleIndex n))
    (hmean : ∀ i : Fin 4,
      (∫ f, (β*‖(gaugeFix (chart n (1,f)) (linkAt p i)).val-1‖^2)^3
        ∂conditionalLaw n β 1) ≤ C) :
    Real.sqrt (∫ f, (β*plaquetteAction p (chart n (1,f)) -
      β*quadraticPlaquetteAction n p (chart n (1,f)))^2 ∂conditionalLaw n β 1) ≤
        546*Real.sqrt C/Real.sqrt β := by
  have he : (546*Real.sqrt C/Real.sqrt β)^2 = 298116*C/β := by
    rw [div_pow,mul_pow,Real.sq_sqrt hC,Real.sq_sqrt hβ.le]
    norm_num
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [he]
  exact conditional_remainder_sq_le_of_sixth n hβ p hmean

/-- A single exponential source estimate suffices for the desired integrated
cubic comparison, under the actual nonlinear measure. -/
theorem conditional_remainder_l2_le_of_source (n : ℕ) {β t M : ℝ}
    (hβ : 0 < β) (ht : 0 < t) (hM : 0 ≤ M)
    (hsource : ∀ p : Plaquette 4 (doubleIndex n),
      (∫ f, Real.exp (t*β*plaquetteAction p (chart n (1,f))) ∂conditionalLaw n β 1) ≤ M)
    (p : Plaquette 4 (doubleIndex n)) :
    Real.sqrt (∫ f, (β*plaquetteAction p (chart n (1,f)) -
      β*quadraticPlaquetteAction n p (chart n (1,f)))^2 ∂conditionalLaw n β 1) ≤
        546*Real.sqrt (6*2048^3*M/t^3)/Real.sqrt β := by
  apply conditional_remainder_l2_le_of_sixth n hβ (by positivity) p
  intro i
  have h := conditional_scaled_link_moment_of_source n hβ.le ht hM hsource 2 (linkAt p i)
  norm_num only [Nat.reduceAdd,Nat.factorial, Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h
  convert h using 1 <;> try rfl
  all_goals ring


namespace ReflectionSource
open SU2WilsonBlockIntegration


theorem pin_eq (n : ℕ) (U : FineConfig n) :
    SkeletonGauge.pin n U = WilsonReflectionPositivity.Lattice.pin
      (WilsonReflectionPositivity.Lattice.skeleton 3 (n+1)) U := by
  funext l
  rw [SkeletonGauge.pin_apply]
  unfold WilsonReflectionPositivity.Lattice.pin WilsonReflectionPositivity.Lattice.skeleton
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,
    mem_range_blockPair_iff_transverse_even]

theorem density_eq (n : ℕ) (β : ℝ) (U : FineConfig n) :
    fineDensity n β U = WilsonReflectionPositivity.Lattice.density (d:=3) (n:=n+1) potential β U := by
  rw [← Real.exp_log (fineDensity_pos n β U),log_fineDensity_totalAction]
  simp only [totalAction_apply,WilsonReflectionPositivity.Lattice.density,← Real.exp_sum,
    ← Finset.mul_sum,WilsonReflectionPositivity.Lattice.plaquetteValue]
  rfl

theorem integral_density (n : ℕ) (β : ℝ) :
    (∫ U : FineConfig n, WilsonReflectionPositivity.Lattice.density potential β
      (WilsonReflectionPositivity.Lattice.pin (WilsonReflectionPositivity.Lattice.skeleton 3 (n+1)) U)
        ∂Measure.pi (fun _ : Link 4 (doubleIndex n) => (volume : Measure SU2))) = coarseDensity n β 1 := by
  simpa only [← pin_eq,← density_eq,← MeasureTheory.volume_pi] using SkeletonGauge.integral_pin_density n β

theorem potential_inv (U : SU2) : potential U⁻¹=potential U := by
  change 1-(Matrix.trace U.val.conjTranspose).re/2 = 1-(Matrix.trace U.val).re/2
  simp [Matrix.trace_conjTranspose]

theorem haar_map_inv : (volume : Measure SU2).map Inv.inv = volume := by
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace (volume : Measure SU2).inv volume
  have hmass := congrArg (fun μ : Measure SU2 => μ Set.univ) h
  have hm : (volume : Measure SU2).inv Set.univ = 1 := by rw [Measure.inv_apply]; simp
  rw [hm,Measure.smul_apply,measure_univ,ENNReal.smul_def,smul_eq_mul,mul_one] at hmass
  norm_cast at hmass
  change (volume : Measure SU2).inv = volume
  rw [h,← hmass]
  simp

theorem source_false (n : ℕ) (β t : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    WilsonReflectionPositivity.Lattice.Dissemination.sourcePartition (d:=3) (n:=n+1)
      volume potential β t p (fun _ => false) = coarseDensity n β 1 := by
  rw [WilsonReflectionPositivity.Lattice.Dissemination.sourcePartition_false]
  convert integral_density n β using 1 <;> try rfl

theorem source_eq (n : ℕ) (β t : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    (∫ f, Real.exp (t*β*plaquetteAction p (chart n (1,f))) ∂conditionalLaw n β 1) =
      WilsonReflectionPositivity.Lattice.Dissemination.sourcePartition (d:=3) (n:=n+1) volume potential β t p
        (fun x => decide (x=p.1)) /
      WilsonReflectionPositivity.Lattice.Dissemination.sourcePartition (d:=3) (n:=n+1) volume potential β t p (fun _ => false) := by
  let F : C(FineConfig n,ℝ) := ⟨fun U => Real.exp (t*β*plaquetteAction p U),by fun_prop⟩
  have h := SkeletonGauge.integral_conditional_pin n β F
    (fun g U => by simp only [F,ContinuousMap.coe_mk,plaquetteAction_gauge])
  rw [WilsonReflectionPositivity.Lattice.Dissemination.sourcePartition_single,
    WilsonReflectionPositivity.Lattice.Dissemination.sourcePartition_false]
  refine h.trans ?_
  apply congrArg₂ (· / ·)
  · apply integral_congr_ae
    filter_upwards with U
    rw [pin_eq, density_eq, mul_comm]
    have hV := plaquetteAction_apply p
      (WilsonReflectionPositivity.Lattice.pin (WilsonReflectionPositivity.Lattice.skeleton 3 (n+1)) U)
    exact congrArg (fun z : ℝ => Real.exp (t*β*z) *
      WilsonReflectionPositivity.Lattice.density (d:=3) (n:=n+1) potential β
        (WilsonReflectionPositivity.Lattice.pin (WilsonReflectionPositivity.Lattice.skeleton 3 (n+1)) U)) hV
  · apply integral_congr_ae
    filter_upwards with U
    rw [pin_eq, density_eq]

end ReflectionSource
/-- The exponential source scale pays the dissemination multiplicity sixteen. -/
def thermalSourceScale : ℝ := 1/32

/-- Explicit volume-independent source budget for the actual identity fiber. -/
def thermalSourceBudget : ℝ := Real.exp (32*Real.log 2097152)

theorem thermalSourceScale_pos : 0 < thermalSourceScale := by norm_num [thermalSourceScale]
theorem thermalSourceBudget_pos : 0 < thermalSourceBudget := Real.exp_pos _

/-- Physically normalized local exponential moments in the actual nonlinear
Wilson law. The constants are fixed before the volume, coupling and plaquette. -/
theorem conditional_plaquette_source_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (p : Plaquette 4 (doubleIndex n)) :
    (∫ f, Real.exp (thermalSourceScale*β*plaquetteAction p (chart n (1,f)))
      ∂conditionalLaw n β 1) ≤ thermalSourceBudget := by
  rw [ReflectionSource.source_eq]
  have h := WilsonReflectionPositivity.Lattice.Dissemination.single_source_ratio_le
    (d:=3) (n:=n+1) (volume : Measure SU2) ReflectionSource.haar_map_inv
    SU2WilsonBlockIntegration.potential.continuous
    (specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant
    ReflectionSource.potential_inv (fun U => (SU2WilsonBlockIntegration.potential_bounds U).1)
    hβ.le thermalSourceScale_pos.le (by norm_num [thermalSourceScale]) p
  apply h.trans
  apply Real.exp_le_exp.mpr
  rw [ReflectionSource.source_false,ReflectionSource.source_false]
  change (Real.log (coarseDensity n (β/2) 1)-Real.log (coarseDensity n β 1)) /
    Fintype.card (Site 4 (doubleIndex n)) ≤ 32*Real.log 2097152
  exact log_identity_partition_ratio_per_fineSite_le n hβ

/-- Uniform constants for all positive rooted-link moments. -/
def thermalLinkMoment (k : ℕ) : ℝ := 2048^k*(k.factorial:ℝ)*thermalSourceBudget/thermalSourceScale^k

theorem thermalLinkMoment_pos (k : ℕ) : 0 < thermalLinkMoment k := by
  unfold thermalLinkMoment
  have := thermalSourceBudget_pos
  have := thermalSourceScale_pos
  have : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  positivity

/-- Exponents one, two and three give second, fourth and sixth physical moments.
The statement is global on the compact group; no local tail is discarded. -/
theorem conditional_scaled_link_moment_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (k : ℕ) (l : Link 4 (doubleIndex n)) :
    (∫ f, (β*‖(gaugeFix (chart n (1,f)) l).val-1‖^2)^(k+1)
      ∂conditionalLaw n β 1) ≤ thermalLinkMoment (k+1) :=
  TreeGauge.conditional_scaled_link_moment_of_source n hβ.le thermalSourceScale_pos
    thermalSourceBudget_pos.le (conditional_plaquette_source_le n hβ) k l

/-- A volume-uniform, fully normalized cubic comparison. Both terms and all
configurations are evaluated under the same nonlinear Wilson probability law. -/
theorem conditional_remainder_sq_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (p : Plaquette 4 (doubleIndex n)) :
    (∫ f, (β*plaquetteAction p (chart n (1,f)) -
      β*TreeGauge.quadraticPlaquetteAction n p (chart n (1,f)))^2 ∂conditionalLaw n β 1) ≤
      298116*thermalLinkMoment 3/β := by
  exact TreeGauge.conditional_remainder_sq_le_of_sixth n hβ p
    (fun i => conditional_scaled_link_moment_le n hβ 2 (linkAt p i))

theorem conditional_remainder_l2_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (p : Plaquette 4 (doubleIndex n)) :
    Real.sqrt (∫ f, (β*plaquetteAction p (chart n (1,f)) -
      β*TreeGauge.quadraticPlaquetteAction n p (chart n (1,f)))^2 ∂conditionalLaw n β 1) ≤
      546*Real.sqrt (thermalLinkMoment 3)/Real.sqrt β := by
  exact TreeGauge.conditional_remainder_l2_le_of_sixth n hβ (thermalLinkMoment_pos 3).le p
    (fun i => conditional_scaled_link_moment_le n hβ 2 (linkAt p i))


/-- Positive plaquette moments with explicit factorial order dependence. -/
theorem conditional_scaled_plaquette_moment_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (k : ℕ) (p : Plaquette 4 (doubleIndex n)) :
    (∫ f, (β*plaquetteAction p (chart n (1,f)))^k ∂conditionalLaw n β 1) ≤
      (k.factorial:ℝ)*thermalSourceBudget/thermalSourceScale^k := by
  have hc : Continuous (fun f : Fluctuation n => chart n (1,f)) :=
    (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp (continuous_const.prodMk continuous_id)
  let H : C(Fluctuation n,ℝ) := ⟨fun f => β*plaquetteAction p (chart n (1,f)),by fun_prop⟩
  have hH (f : Fluctuation n) : 0≤H f := by
    change 0≤β*plaquetteAction p (chart n (1,f))
    rw [plaquetteAction_apply]
    exact mul_nonneg hβ.le (SU2WilsonBlockIntegration.potential_bounds _).1
  have hs : expectation volume (fiberWeight n β 1)
      ⟨fun f => Real.exp (thermalSourceScale*H f),by fun_prop⟩ ≤ thermalSourceBudget := by
    rw [← integral_normalizedLaw volume _ (fiberWeight_pos n β 1)]
    change (∫ f,Real.exp (thermalSourceScale*(β*plaquetteAction p (chart n (1,f))))
      ∂conditionalLaw n β 1) ≤ _
    simpa only [mul_assoc] using conditional_plaquette_source_le n hβ p
  have h := expectation_pow_le_of_exp volume (fiberWeight n β 1) H
    (fiberWeight_pos n β 1) hH thermalSourceScale_pos hs k
  rw [← integral_normalizedLaw volume _ (fiberWeight_pos n β 1)] at h
  exact h

/-- The normalized quadratic mark has a uniform second moment under the
nonlinear law, without replacing that law by a Gaussian. -/
theorem conditional_quadratic_second_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (p : Plaquette 4 (doubleIndex n)) :
    (∫ f, (β*quadraticPlaquetteAction n p (chart n (1,f)))^2 ∂conditionalLaw n β 1) ≤
      16*thermalLinkMoment 2 := by
  have hc : Continuous (fun f : Fluctuation n => chart n (1,f)) :=
    (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp (continuous_const.prodMk continuous_id)
  let v (f : Fluctuation n) (i : Fin 4) := gaugeFix (chart n (1,f)) (linkAt p i)
  have hv (i : Fin 4) : Continuous (fun f : Fluctuation n => v f i) :=
    (continuous_apply _).comp (continuous_gaugeFix.comp hc)
  have hi (i : Fin 4) : Integrable (fun f => (β*length (v f i)^2)^2) (conditionalLaw n β 1) :=
    IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hp (f : Fluctuation n) :
      (β*quadraticPlaquetteAction n p (chart n (1,f)))^2 ≤
        4*∑ i : Fin 4,(β*length (v f i)^2)^2 := by
    have hq := WilsonMaxwellBlock.LocalRemainder.quadratic_le_link_squares (v f)
    have hn : 0≤β*quadraticPlaquetteAction n p (chart n (1,f)) := by
      change 0≤β*((1/4:ℝ)*matrixSquare (linearPlaquette (v f)))
      rw [← norm_sq_eq_matrixSquare]
      positivity
    have hb : β*quadraticPlaquetteAction n p (chart n (1,f)) ≤ ∑ i : Fin 4,β*length (v f i)^2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hq hβ.le
    have hs := pow_sum_le_card_mul_sum_pow (s:=Finset.univ)
      (f:=fun i : Fin 4 => β*length (v f i)^2) (fun _ _ => by positivity) 1
    exact (pow_le_pow_left₀ hn hb 2).trans (by simpa using hs)
  have h := integral_mono (IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul 4) hp
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)] at h
  apply h.trans
  calc
    _ ≤ 4*∑ _i : Fin 4,thermalLinkMoment 2 := by
      gcongr with i _
      exact conditional_scaled_link_moment_le n hβ 1 (linkAt p i)
    _ = _ := by simp;ring

/-- A common second-moment envelope for both normalized local energy marks. -/
theorem conditional_plaquette_second_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (p : Plaquette 4 (doubleIndex n)) :
    (∫ f, (β*plaquetteAction p (chart n (1,f)))^2 ∂conditionalLaw n β 1) ≤
      16*thermalLinkMoment 2 := by
  apply (conditional_scaled_plaquette_moment_le n hβ 2 p).trans
  have hM := thermalSourceBudget_pos.le
  dsimp [thermalLinkMoment,thermalSourceScale]
  norm_num
  nlinarith

/-- Covariance error for the actual beta-normalized, unbounded-in-beta
energies. All terms use one nonlinear Wilson law; this has no spatial weight. -/
theorem conditional_energy_covariance_error (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (p q : Plaquette 4 (doubleIndex n)) :
    |ProbabilityTheory.covariance
      (fun f => β*plaquetteAction p (chart n (1,f)))
      (fun f => β*plaquetteAction q (chart n (1,f))) (conditionalLaw n β 1) -
      ProbabilityTheory.covariance
      (fun f => β*quadraticPlaquetteAction n p (chart n (1,f)))
      (fun f => β*quadraticPlaquetteAction n q (chart n (1,f))) (conditionalLaw n β 1)| ≤
      4368*Real.sqrt (thermalLinkMoment 2)*Real.sqrt (thermalLinkMoment 3)/Real.sqrt β := by
  have hc : Continuous (fun f : Fluctuation n => chart n (1,f)) :=
    (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp (continuous_const.prodMk continuous_id)
  let F : C(Fluctuation n,ℝ) := ⟨fun f => β*plaquetteAction p (chart n (1,f)),by fun_prop⟩
  let G : C(Fluctuation n,ℝ) := ⟨fun f => β*plaquetteAction q (chart n (1,f)),by fun_prop⟩
  let f : C(Fluctuation n,ℝ) := ⟨fun f => β*quadraticPlaquetteAction n p (chart n (1,f)),by fun_prop⟩
  let g : C(Fluctuation n,ℝ) := ⟨fun f => β*quadraticPlaquetteAction n q (chart n (1,f)),by fun_prop⟩
  let W := fiberWeight n β 1
  have hW := fiberWeight_pos n β 1
  let R := 546*Real.sqrt (thermalLinkMoment 3)/Real.sqrt β
  let B := 4*Real.sqrt (thermalLinkMoment 2)
  have hR : 0≤R := by dsimp [R];positivity
  have hB : 0≤B := by dsimp [B];positivity
  have hRsq : R^2=298116*thermalLinkMoment 3/β := by
    dsimp [R]
    rw [div_pow,mul_pow,Real.sq_sqrt (thermalLinkMoment_pos 3).le,Real.sq_sqrt hβ.le]
    norm_num
  have hBsq : B^2=16*thermalLinkMoment 2 := by
    dsimp [B]
    rw [mul_pow,Real.sq_sqrt (thermalLinkMoment_pos 2).le]
    norm_num
  have hF : expectation volume W ((F-f)*(F-f))≤R^2 := by
    rw [← integral_normalizedLaw volume W hW,hRsq]
    simpa only [W,conditionalLaw,F,f,ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.coe_mk,pow_two]
      using conditional_remainder_sq_le n hβ p
  have hG : expectation volume W ((G-g)*(G-g))≤R^2 := by
    rw [← integral_normalizedLaw volume W hW,hRsq]
    simpa only [W,conditionalLaw,G,g,ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.coe_mk,pow_two]
      using conditional_remainder_sq_le n hβ q
  have hf : expectation volume W (f*f)≤B^2 := by
    rw [← integral_normalizedLaw volume W hW,hBsq]
    simpa only [W,conditionalLaw,f,ContinuousMap.mul_apply,ContinuousMap.coe_mk,pow_two]
      using conditional_quadratic_second_le n hβ p
  have hG' : expectation volume W (G*G)≤B^2 := by
    rw [← integral_normalizedLaw volume W hW,hBsq]
    simpa only [W,conditionalLaw,G,ContinuousMap.mul_apply,ContinuousMap.coe_mk,pow_two]
      using conditional_plaquette_second_le n hβ q
  have h := abs_covariance_sub_le_second_moments volume W F G f g hW hR hR hB hB hF hG hf hG'
  change |ProbabilityTheory.covariance F G (normalizedLaw volume W)-
    ProbabilityTheory.covariance f g (normalizedLaw volume W)|≤_
  rw [covariance_normalizedLaw volume W hW F G,covariance_normalizedLaw volume W hW f g]
  convert h using 1 <;> try rfl
  dsimp [R,B]
  ring


open WilsonReflectionPositivity

/-- A selected family of reflected plaquettes in one unit-cell orbit. -/
def disseminatedAction {n : ℕ} (p : Plaquette 4 (doubleIndex n))
    (σ : Site 4 (doubleIndex n) → Bool) : C(FineConfig n,ℝ) :=
  ⟨fun U => Chessboard.weighted σ (fun x => plaquetteAction
    (WilsonReflectionPositivity.Lattice.Dissemination.mark (d:=3) (n:=n+1) p x) U),by
      unfold Chessboard.weighted
      apply continuous_finsetSum
      intro x _
      split_ifs <;> fun_prop⟩

private theorem disseminatedAction_source {n : ℕ} (p : Plaquette 4 (doubleIndex n))
    (σ : Site 4 (doubleIndex n) → Bool) (U : FineConfig n) :
    disseminatedAction p σ U = Chessboard.weighted σ (fun x =>
      WilsonReflectionPositivity.Lattice.plaquetteValue (d:=3) (n:=n+1)
        SU2WilsonBlockIntegration.potential
        (WilsonReflectionPositivity.Lattice.Dissemination.mark (d:=3) (n:=n+1) p x) U) := by
  exact congrArg (Chessboard.weighted σ) (funext fun x => plaquetteAction_apply
    (WilsonReflectionPositivity.Lattice.Dissemination.mark (d:=3) (n:=n+1) p x) U)

theorem disseminatedAction_gauge {n : ℕ} (p : Plaquette 4 (doubleIndex n))
    (σ : Site 4 (doubleIndex n) → Bool) (g : Site 4 (doubleIndex n) → SU2) (U : FineConfig n) :
    disseminatedAction p σ (WilsonDyadicGeometry.gaugeAct g U)=disseminatedAction p σ U := by
  simp only [disseminatedAction,ContinuousMap.coe_mk,plaquetteAction_gauge]

/-- Exact pattern-source normalization in the actual identity fiber. -/
theorem pattern_source_eq (n : ℕ) (β t : ℝ) (p : Plaquette 4 (doubleIndex n))
    (σ : Site 4 (doubleIndex n) → Bool) :
    (∫ f,Real.exp (t*β*disseminatedAction p σ (chart n (1,f))) ∂conditionalLaw n β 1) =
      WilsonReflectionPositivity.Lattice.Dissemination.sourcePartition (d:=3) (n:=n+1)
        volume SU2WilsonBlockIntegration.potential β t p σ /
      WilsonReflectionPositivity.Lattice.Dissemination.sourcePartition (d:=3) (n:=n+1)
        volume SU2WilsonBlockIntegration.potential β t p (fun _ => false) := by
  let F : C(FineConfig n,ℝ) := ⟨fun U => Real.exp (t*β*disseminatedAction p σ U),by fun_prop⟩
  have h := SkeletonGauge.integral_conditional_pin n β F
    (fun g U => by simp only [F,ContinuousMap.coe_mk,disseminatedAction_gauge])
  rw [WilsonReflectionPositivity.Lattice.Dissemination.sourcePartition_false]
  unfold WilsonReflectionPositivity.Lattice.Dissemination.sourcePartition
  refine h.trans ?_
  apply congrArg₂ (· / ·)
  · apply integral_congr_ae
    filter_upwards with U
    rw [ReflectionSource.pin_eq, ReflectionSource.density_eq, mul_comm]
    let V := WilsonReflectionPositivity.Lattice.pin (WilsonReflectionPositivity.Lattice.skeleton 3 (n+1)) U
    exact congrArg (fun z : ℝ => Real.exp (t*β*z) *
      WilsonReflectionPositivity.Lattice.density (d:=3) (n:=n+1)
        SU2WilsonBlockIntegration.potential β V) (disseminatedAction_source p σ V)
  · apply integral_congr_ae
    filter_upwards with U
    rw [ReflectionSource.pin_eq, ReflectionSource.density_eq]

/-- The logarithmic source budget grows only with the selected cells, before
any volume is chosen. This includes repeated marks according to their actual
cell multiplicity. -/
theorem conditional_pattern_source_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (p : Plaquette 4 (doubleIndex n)) (σ : Site 4 (doubleIndex n) → Bool) :
    (∫ f,Real.exp (thermalSourceScale*β*disseminatedAction p σ (chart n (1,f)))
      ∂conditionalLaw n β 1) ≤ Real.exp (Chessboard.mass σ*(32*Real.log 2097152)) := by
  rw [pattern_source_eq]
  let Z := WilsonReflectionPositivity.Lattice.Dissemination.sourcePartition (d:=3) (n:=n+1)
    volume SU2WilsonBlockIntegration.potential β thermalSourceScale p
  have hZ : ∀ τ,0<Z τ := WilsonReflectionPositivity.Lattice.Dissemination.sourcePartition_pos
    (d:=3) (n:=n+1) volume SU2WilsonBlockIntegration.potential.continuous β thermalSourceScale p
  apply (Real.log_le_iff_le_exp (div_pos (hZ σ) (hZ (fun _=>false)))).mp
  rw [Real.log_div (ne_of_gt (hZ σ)) (ne_of_gt (hZ (fun _=>false)))]
  have h := WilsonReflectionPositivity.Lattice.Dissemination.log_pattern_source_le_half
    (d:=3) (n:=n+1) (volume : Measure SU2) ReflectionSource.haar_map_inv
    SU2WilsonBlockIntegration.potential.continuous
    (specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant
    ReflectionSource.potential_inv (fun U => (SU2WilsonBlockIntegration.potential_bounds U).1)
    hβ.le thermalSourceScale_pos.le (by norm_num [thermalSourceScale]) p σ
  apply h.trans
  rw [ReflectionSource.source_false,ReflectionSource.source_false]
  have hb := log_identity_partition_ratio_per_fineSite_le n hβ
  have hh := mul_le_mul_of_nonneg_left hb (show 0≤Chessboard.mass σ by unfold Chessboard.mass;positivity)
  change Chessboard.mass σ / (Fintype.card (Site 4 (doubleIndex n)) : ℝ) *
    (Real.log (coarseDensity n (β/2) 1)-Real.log (coarseDensity n β 1)) ≤ _
  simpa only [div_mul_eq_mul_div,mul_div_assoc] using hh

/-- Exponential large-action suppression for a selected reflected family.
The normalizer and full Wilson density remain those of the actual fiber. -/
theorem conditional_pattern_tail_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (p : Plaquette 4 (doubleIndex n)) (σ : Site 4 (doubleIndex n) → Bool) (s : ℝ) :
    (conditionalLaw n β 1).real {f | Chessboard.mass σ*s ≤ disseminatedAction p σ (chart n (1,f))} ≤
      Real.exp (Chessboard.mass σ*(32*Real.log 2097152-thermalSourceScale*β*s)) := by
  have hc : Continuous (fun f : Fluctuation n => chart n (1,f)) :=
    (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun f : Fluctuation n => Real.exp
      ((thermalSourceScale*β)*disseminatedAction p σ (chart n (1,f)))) (conditionalLaw n β 1) :=
    IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have h := ProbabilityTheory.measure_ge_le_exp_mul_mgf (Chessboard.mass σ*s)
    (mul_nonneg thermalSourceScale_pos.le hβ.le) hi
  apply h.trans
  unfold ProbabilityTheory.mgf
  calc
    _ ≤ Real.exp (-(thermalSourceScale*β)*(Chessboard.mass σ*s))*
      Real.exp (Chessboard.mass σ*(32*Real.log 2097152)) := by
      exact mul_le_mul_of_nonneg_left (conditional_pattern_source_le n hβ p σ) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add];congr 1;ring

/-- Specified bad plaquettes in one reflection orbit have a cost per selected
cell. No assertion about the whole-volume union of bad events is made. -/
theorem conditional_bad_pattern_le (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (p : Plaquette 4 (doubleIndex n)) (σ : Site 4 (doubleIndex n) → Bool) (s : ℝ) :
    (conditionalLaw n β 1).real {f | ∀ x,σ x=true → s ≤
      plaquetteAction (WilsonReflectionPositivity.Lattice.Dissemination.mark (d:=3) (n:=n+1) p x)
        (chart n (1,f))} ≤
      Real.exp (Chessboard.mass σ*(32*Real.log 2097152-thermalSourceScale*β*s)) := by
  apply (measureReal_mono (μ:=conditionalLaw n β 1) ?_).trans (conditional_pattern_tail_le n hβ p σ s)
  intro f hf
  change Chessboard.mass σ*s ≤ disseminatedAction p σ (chart n (1,f))
  unfold Chessboard.mass disseminatedAction Chessboard.weighted
  simp only [ContinuousMap.coe_mk,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  cases hx : σ x
  · simp
  · simpa using hf x hx


/-- A coupling threshold fixed before any selected family or volume. -/
def plaquetteLargeFieldThreshold (s : ℝ) : ℝ := max 1 (2048*Real.log 2097152/s)

theorem plaquetteLargeFieldThreshold_pos (s : ℝ) : 0<plaquetteLargeFieldThreshold s :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- Exponential suppression per selected bad cell at an explicit coupling. -/
theorem conditional_bad_pattern_le_exp {s β : ℝ} (hs : 0<s)
    (hβ : plaquetteLargeFieldThreshold s≤β) (n : ℕ)
    (p : Plaquette 4 (doubleIndex n)) (σ : Site 4 (doubleIndex n) → Bool) :
    (conditionalLaw n β 1).real {f | ∀ x,σ x=true → s ≤
      plaquetteAction (WilsonReflectionPositivity.Lattice.Dissemination.mark (d:=3) (n:=n+1) p x)
        (chart n (1,f))} ≤ Real.exp (-β*s*Chessboard.mass σ/64) := by
  have hb : 0<β := (plaquetteLargeFieldThreshold_pos s).trans_le hβ
  apply (conditional_bad_pattern_le n hb p σ s).trans
  apply Real.exp_le_exp.mpr
  have hsmall : 2048*Real.log 2097152≤β*s :=
    (div_le_iff₀ hs).mp ((le_max_right _ _).trans hβ)
  have hm : 0≤Chessboard.mass σ := by unfold Chessboard.mass;positivity
  have h := mul_le_mul_of_nonneg_left hsmall hm
  dsimp [thermalSourceScale]
  nlinarith


open WilsonReflectionPositivity
/-- Orientation and four site parities suffice to select one dissemination family. -/
abbrev ReflectionClass := (Fin 4 × Fin 4) × (Fin 4 → Fin 2)
def reflectionClass {n : ℕ} (p : Plaquette 4 (doubleIndex n)) : ReflectionClass :=
  (p.2.val,fun i => Lattice.Dissemination.parity (n := n+1) (p.1 i))
lemma reflectionClass_card : Fintype.card ReflectionClass=256 := by
  norm_num [ReflectionClass,Fintype.card_prod,Fintype.card_fun]
lemma mark_eq_of_reflectionClass {n : ℕ} (p q : Plaquette 4 (doubleIndex n))
    (h : reflectionClass q=reflectionClass p) :
    Lattice.Dissemination.mark (d := 3) (n := n+1) p q.1=q := by
  apply Lattice.Dissemination.mark_eq_of_orientation_parity
  · exact Subtype.ext (congrArg Prod.fst h)
  · intro i
    exact congrFun (congrArg Prod.snd h) i

lemma mass_selected_sites {I : Type*} [Fintype I] [DecidableEq I] (s : Finset I) :
    Chessboard.mass (fun x => decide (x∈s))=s.card := by
  simp [Chessboard.mass]

open StrongCouplingCrossing WilsonDyadicGeometry TreeGauge
open WilsonReflectionPositivity
open CompactTransferGap WilsonBlockElimination

lemma injOn_fst_of_reflectionClass {n : ℕ} (S : Finset (Plaquette 4 (doubleIndex n)))
    (p : Plaquette 4 (doubleIndex n)) (he : ∀q∈S,reflectionClass q=reflectionClass p) :
    Set.InjOn (fun q : Plaquette 4 (doubleIndex n) => q.1) S := by
  intro q hq q' hq' hqq'
  apply Prod.ext hqq'
  apply Subtype.ext
  exact congrArg Prod.fst ((he q hq).trans (he q' hq').symm)

lemma disseminatedAction_eq_sum_sameClass (n : ℕ) (S : Finset (Plaquette 4 (doubleIndex n)))
    (p : Plaquette 4 (doubleIndex n))
    (he : ∀q∈S,reflectionClass q=reflectionClass p) (U : FineConfig n) :
    disseminatedAction p (fun x => decide (x∈S.image Prod.fst)) U=
      ∑q∈S,plaquetteAction q U := by
  have hi := injOn_fst_of_reflectionClass S p he
  simp only [disseminatedAction,ContinuousMap.coe_mk,Chessboard.weighted,←Finset.sum_filter]
  simp only [decide_eq_true_eq,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [Finset.sum_image hi]
  apply Finset.sum_congr rfl
  intro q hq
  rw [mark_eq_of_reflectionClass p q (he q hq)]

lemma conditional_sameClass_source_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (Plaquette 4 (doubleIndex n)))
    (p : Plaquette 4 (doubleIndex n)) (he : ∀q∈S,reflectionClass q=reflectionClass p) :
    (∫f,Real.exp (thermalSourceScale*β*(∑q∈S,plaquetteAction q (chart n (1,f))))
      ∂conditionalLaw n β 1)≤Real.exp ((S.card:ℝ)*(32*Real.log 2097152)) := by
  have hi := injOn_fst_of_reflectionClass S p he
  have h := conditional_pattern_source_le n hβ p (fun x => decide (x∈S.image Prod.fst))
  simp_rw [disseminatedAction_eq_sum_sameClass n S p he] at h
  rw [mass_selected_sites,Finset.card_image_of_injOn hi] at h
  exact h

/-- A simultaneous source pays all 256 orientation and parity classes. -/
def jointSourceScale : ℝ := thermalSourceScale/256
lemma jointSourceScale_pos : 0<jointSourceScale := div_pos thermalSourceScale_pos (by norm_num)

/-- Joint exponential moments of any selected plaquette set under the original
identity fiber. Convexity combines the reflected families without independence. -/
theorem conditional_plaquette_set_source_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (Plaquette 4 (doubleIndex n))) :
    (∫f,Real.exp (jointSourceScale*β*(∑p∈S,plaquetteAction p (chart n (1,f))))
      ∂conditionalLaw n β 1)≤Real.exp ((S.card:ℝ)*(32*Real.log 2097152)) := by
  have hc (p : Plaquette 4 (doubleIndex n)) :
      Continuous (fun f : Fluctuation n => plaquetteAction p (chart n (1,f))) :=
    (plaquetteAction p).continuous.comp ((PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp
      (continuous_const.prodMk continuous_id))
  have h:=Mettapedia.ProbabilityTheory.ConditionalMoments.integral_exp_sum_le_of_color
    (conditionalLaw n β 1) S (reflectionClass (n:=n))
    (fun p f => plaquetteAction p (chart n (1,f)))
    (fun p => (hc p).measurable) (thermalSourceScale*β) (32*Real.log 2097152) (by positivity)
    (fun c => IntegralKernel.integrable_continuous_fun _
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ (fun p _ => hc p))))) (fun c => by
      rcases (S.filter (fun p => reflectionClass (n:=n) p=c)).eq_empty_or_nonempty with he|he
      · simp [he]
      · obtain ⟨p,hp⟩:=he
        simpa only [mul_comm] using conditional_sameClass_source_le n hβ
          (S.filter (fun p => reflectionClass (n:=n) p=c)) p
          (fun q hq => (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hp).2.symm))
  have he : (thermalSourceScale*β)/(Fintype.card ReflectionClass)=jointSourceScale*β := by
    rw [reflectionClass_card];unfold jointSourceScale;ring
  rw [he] at h
  simpa only [mul_comm] using h

/-- Arbitrary plaquette sets inherit a joint exponential tail by selecting the
largest of 256 reflection classes. No independence is used. -/
theorem conditional_bad_plaquettes_le_exp {s β : ℝ} (hs : 0<s)
    (hβ : plaquetteLargeFieldThreshold s≤β) (n : ℕ)
    (S : Finset (Plaquette 4 (doubleIndex n))) :
    (conditionalLaw n β 1).real {f | ∀p∈S,s≤plaquetteAction p (chart n (1,f))}≤
      Real.exp (-β*s*(S.card : ℝ)/16384) := by
  rcases S.eq_empty_or_nonempty with rfl|hS
  · simp
  have hc : (Finset.univ : Finset ReflectionClass).card=256 := by
    simp
  obtain ⟨c,_,hcard⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := S) (t := Finset.univ) (f := reflectionClass) (b := (S.card : ℝ)/256)
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by simp [hc,nsmul_eq_mul];ring_nf;exact le_rfl)
  let T := S.filter (fun p => reflectionClass p=c)
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    have hp : (0 : ℝ)<S.card/256 := div_pos (by exact_mod_cast hS.card_pos) (by norm_num)
    have ht : (0 : ℝ)<T.card := hp.trans_le hcard
    exact_mod_cast ht
  obtain ⟨p,hp⟩ := hT
  have he (q : Plaquette 4 (doubleIndex n)) (hq : q∈T) : reflectionClass q=reflectionClass p :=
    (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hp).2.symm
  have hi := injOn_fst_of_reflectionClass T p he
  let σ : Site 4 (doubleIndex n) → Bool := fun x => decide (x∈T.image Prod.fst)
  have hm : Chessboard.mass σ=(T.card : ℝ) := by
    rw [mass_selected_sites,Finset.card_image_of_injOn hi]
  have hsub : {f : Fluctuation n | ∀q∈S,s≤plaquetteAction q (chart n (1,f))} ⊆
      {f | ∀x,σ x=true→s≤plaquetteAction (Lattice.Dissemination.mark (d:=3) (n:=n+1) p x) (chart n (1,f))} := by
    intro f hf x hx
    have hx' : x∈T.image Prod.fst := of_decide_eq_true hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx'
    rw [mark_eq_of_reflectionClass p q (he q hq)]
    exact hf q (Finset.mem_filter.mp hq).1
  apply (measureReal_mono (μ := conditionalLaw n β 1) hsub).trans
  apply (conditional_bad_pattern_le_exp hs hβ n p σ).trans
  rw [hm]
  apply Real.exp_le_exp.mpr
  have hb : 0<β := (plaquetteLargeFieldThreshold_pos s).trans_le hβ
  calc
    -β*s*(T.card : ℝ)/64=(-(β*s/64))*(T.card : ℝ) := by ring
    _ ≤ (-(β*s/64))*((S.card : ℝ)/256) :=
      mul_le_mul_of_nonpos_left hcard (neg_nonpos.mpr (by positivity))
    _ = _ := by ring

/-- A local tail estimate, with no whole-volume small-field restriction. -/
theorem conditional_gaugeFix_tail_le (n : ℕ) {β r s : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hs : 0 < s) (l : Link 4 (doubleIndex n)) :
    (conditionalLaw n β 1).real {f | s ≤ ‖(gaugeFix (chart n (1,f)) l).val-1‖} ≤
      2048 * entropyBudget β r / s^2 := by
  have hc : Continuous (fun f : Fluctuation n => chart n (1,f)) :=
    (PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp
      (continuous_const.prodMk continuous_id)
  have hf : Continuous (fun f : Fluctuation n => ‖(gaugeFix (chart n (1,f)) l).val-1‖^2) := by
    have hg : Continuous (fun f : Fluctuation n => gaugeFix (chart n (1,f)) l) :=
      (continuous_apply l).comp (continuous_gaugeFix.comp hc)
    exact (continuous_length.comp hg).pow 2
  have h := mul_meas_ge_le_integral_of_nonneg
    (μ := conditionalLaw n β 1) (f := fun f => ‖(gaugeFix (chart n (1,f)) l).val-1‖^2)
    (Filter.Eventually.of_forall fun f => sq_nonneg _)
    (IntegralKernel.integrable_continuous_fun _ hf) (s^2)
  have he : {f : Fluctuation n | s^2 ≤ ‖(gaugeFix (chart n (1,f)) l).val-1‖^2} =
      {f : Fluctuation n | s ≤ ‖(gaugeFix (chart n (1,f)) l).val-1‖} := by
    ext f
    exact sq_le_sq₀ hs.le (norm_nonneg _)
  rw [he] at h
  apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
  simpa only [mul_comm] using h.trans (conditional_gaugeFix_mean_square_le n hβ hr l)

/-- Quantifier order: a positive threshold is fixed from the requested local
radius and tail probability, before the torus or the link is chosen. -/
def localFluctuationThreshold (δ s : ℝ) : ℝ := localEnergyThreshold (δ*s^2/2048)

theorem localFluctuationThreshold_pos (δ s : ℝ) : 0 < localFluctuationThreshold δ s :=
  localEnergyThreshold_pos _

theorem conditional_gaugeFix_tail_le_epsilon {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    {β : ℝ} (hβ : localFluctuationThreshold δ s ≤ β) (n : ℕ)
    (l : Link 4 (doubleIndex n)) :
    (conditionalLaw n β 1).real {f | s ≤ ‖(gaugeFix (chart n (1,f)) l).val-1‖} ≤ δ := by
  let ε := δ*s^2/2048
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hβpos : 0 < β := (localFluctuationThreshold_pos δ s).trans_le hβ
  have hr : 0 < Real.sqrt (ε/768) := Real.sqrt_pos.mpr (by positivity)
  apply (conditional_gaugeFix_tail_le n hβpos hr hs l).trans
  calc
    _ ≤ 2048*ε/s^2 := by
      gcongr
      exact entropyBudget_le_epsilon hε hβ
    _ = δ := by dsimp [ε]; field_simp

/-- The original conditional partition function is bounded below by an exact
Haar-ball mass and action cost, including its extensive dependence. -/
theorem identity_partition_lower (n : ℕ) {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) :
    (smallBallMass r)^Fintype.card (CoTreeLink n) *
      Real.exp (-β*((Fintype.card (Site 4 n) : ℝ)*(384*r^2))) ≤ coarseDensity n β 1 := by
  have h := boltzmann_partition_lower volume (reducedWeight n β 1)
    (restrictMark n 1 (totalAction (doubleIndex n))) (reducedWeight_pos n β 1)
    hβ (fun v => log_fineDensity_totalAction n β (sectionField n 1 v))
    (smallFields n r) (measurableSet_smallFields n r)
    (fun v hv => totalAction_section_le n v hr.le
      (fun l => ((mem_smallFields n r v).mp hv l).le))
  simpa only [measure_smallFields, integral_reducedWeight] using h

end TreeGauge

theorem wilsonPartition_scaleTwo_comparison (n : ℕ) {β : ℝ} (hβ : 0≤β) :
    (Thermal.laplace (512*β))^Fintype.card (TreeGauge.CoTreeLink n)*wilsonPartition n (8*β)≤
      wilsonPartition (doubleIndex n) β ∧
    wilsonPartition (doubleIndex n) β≤
      (Thermal.laplace (β/8192))^Fintype.card (TreeGauge.CoTreeLink n)*wilsonPartition n (β/8) := by
  rw [wilsonPartition_doubleIndex]
  have int {f : CoarseConfig n → ℝ} (hf : Continuous f) : Integrable f volume :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf
  constructor
  · have hc := (((totalAction n).continuous.const_mul (-8*β)).rexp).mul
      (continuous_const (y := (Thermal.laplace (512*β))^Fintype.card (TreeGauge.CoTreeLink n)))
    have h := integral_mono (int hc)
      (int (coarseDensity n β).continuous) (fun c => (TreeGauge.retained_partition_comparison n hβ c).1)
    simp only [Pi.mul_apply] at h
    rw [integral_mul_const] at h
    have he : (-8)*β=-(8*β) := by ring
    rw [he] at h
    simpa only [mul_comm,wilsonPartition] using h
  · have hc := (((totalAction n).continuous.const_mul (-(β/8))).rexp).mul
      (continuous_const (y := (Thermal.laplace (β/8192))^Fintype.card (TreeGauge.CoTreeLink n)))
    have h := integral_mono (int (coarseDensity n β).continuous) (int hc)
      (fun c => (TreeGauge.retained_partition_comparison n hβ c).2)
    simp only [Pi.mul_apply] at h
    rw [integral_mul_const] at h
    simpa only [mul_comm,wilsonPartition] using h

theorem log_wilsonPartition_scaleTwo_ratio_le (n : ℕ) {β : ℝ} (hβ : 0<β) :
    Real.log (wilsonPartition (doubleIndex n) (β/2))-Real.log (wilsonPartition (doubleIndex n) β)≤
      (Fintype.card (TreeGauge.CoTreeLink n):ℝ)*(8*Real.log 8388608)+
      (Real.log (wilsonPartition n (β/16))-Real.log (wilsonPartition n (8*β))) := by
  have h1 := (wilsonPartition_scaleTwo_comparison n (show 0≤β/2 by positivity)).2
  have h2 := (wilsonPartition_scaleTwo_comparison n hβ.le).1
  have h3 := Thermal.laplace_le_ratio_pow_mul (a := (β/2)/8192) (b := 512*β)
    (by positivity) (by linarith)
  have he : (512*β)/((β/2)/8192)=8388608 := by field_simp;ring
  rw [he] at h3
  have hp := pow_le_pow_left₀ (Thermal.laplace_pos _).le h3 (Fintype.card (TreeGauge.CoTreeLink n))
  rw [mul_pow] at hp
  have h4 := mul_le_mul_of_nonneg_right hp (wilsonPartition_pos n ((β/2)/8)).le
  have hupper := Real.log_le_log (wilsonPartition_pos (doubleIndex n) (β/2)) (h1.trans h4)
  have hlower := Real.log_le_log (mul_pos (pow_pos (Thermal.laplace_pos _) _) (wilsonPartition_pos n (8*β))) h2
  have hp0 : 0<(8388608^8:ℝ)^Fintype.card (TreeGauge.CoTreeLink n) := by positivity
  have hlap : 0<(Thermal.laplace (512*β))^Fintype.card (TreeGauge.CoTreeLink n) :=
    pow_pos (Thermal.laplace_pos _) _
  rw [Real.log_mul (mul_pos hp0 hlap).ne' (wilsonPartition_pos _ _).ne',
    Real.log_mul hp0.ne' hlap.ne',
    Real.log_pow,Real.log_pow] at hupper
  rw [Real.log_mul (pow_pos (Thermal.laplace_pos _) _).ne' (wilsonPartition_pos _ _).ne'] at hlower
  have hdiv : (β/2)/8=β/16 := by ring
  rw [hdiv] at hupper
  norm_num only [Nat.cast_ofNat] at hupper
  linarith

/-- Seven coarse coupling doublings cost only seven sixteenths per fine site.
The coarse partition bounds remain explicit hypotheses. -/
theorem log_wilsonPartition_ratio_per_site_le_of_coarse (n : ℕ) {β B : ℝ} (hβ : 0<β)
    (hcoarse : ∀i : ℕ,i<7 →
      Real.log (wilsonPartition n ((2:ℝ)^i*(β/16)))-
        Real.log (wilsonPartition n ((2:ℝ)^(i+1)*(β/16)))≤
          B*Fintype.card (Site 4 n)) :
    (Real.log (wilsonPartition (doubleIndex n) (β/2))-
      Real.log (wilsonPartition (doubleIndex n) β))/Fintype.card (Site 4 (doubleIndex n))≤
        32*Real.log 8388608+(7/16:ℝ)*B := by
  have hs := Finset.sum_le_sum (s := Finset.range 7)
    (fun i hi => hcoarse i (Finset.mem_range.mp hi))
  have ht := Finset.sum_range_sub' (fun i : ℕ => Real.log (wilsonPartition n ((2:ℝ)^i*(β/16)))) 7
  have he : (2:ℝ)^7*(β/16)=8*β := by ring
  rw [ht] at hs
  simp only [pow_zero,one_mul,he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat] at hs
  have h := log_wilsonPartition_scaleTwo_ratio_le n hβ
  have hN : (0:ℝ)<Fintype.card (Site 4 n) := by exact_mod_cast Fintype.card_pos
  have hcnt : (Fintype.card (TreeGauge.CoTreeLink n):ℝ)≤64*Fintype.card (Site 4 n) := by
    exact_mod_cast TreeGauge.card_coTree_le n
  have hlog : 0≤Real.log (8388608:ℝ) := Real.log_nonneg (by norm_num)
  rw [TreeGauge.card_fineSite,Nat.cast_mul,Nat.cast_ofNat]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hcnt hlog]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.ScaleTwo

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.ScaleTwo.TreeGauge
section CoordinateLocality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonBlockPilot
lemma sectionField_congr_at (n : ℕ) (c : CoarseConfig n) (v w : Field n)
    (l : Link 4 (doubleIndex n)) (h : ∀j : CoTreeLink n,j.val.val=l → v j=w j) :
    sectionField n c v l=sectionField n c w l := by
  obtain ⟨x,rfl⟩ := (blockIndexEquiv 4 n).surjective l
  rcases x with (i|i)|j
  · simp only [blockIndexEquiv_first,sectionField,chart_first,rawJoin_first,Pi.one_apply]
  · simp only [blockIndexEquiv_second,sectionField,chart_second,rawJoin_first,Pi.one_apply]
  · simp only [blockIndexEquiv_unused,sectionField,chart_unused]
    by_cases hj : IsTree j.val
    · rw [rawJoin_tree n (1,1) v j hj,rawJoin_tree n (1,1) w j hj]
    · rw [rawJoin_cotree n (1,1) v j hj,rawJoin_cotree n (1,1) w j hj]
      exact h ⟨j,hj⟩ rfl

end CoordinateLocality

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.ScaleTwo.TreeGauge


/-! ## Compact four-holonomy endpoint

The one-site commutator action retains the four global holonomies. Central
folding and exact angular contraction bound its partition ratios and scaled
moments at every nonnegative coupling. These are endpoint estimates; a
finite-volume recursion is needed to obtain bounds on larger periodic lattices.
-/
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.Toron
open SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonCoordinates
open scoped Quaternion BigOperators ENNReal
open MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

abbrev Field := Fin 4 → SU2

def action (U : Field) : ℝ :=
  ∑i : Fin 4,∑j : Fin 4,if i<j then potential (U i*U j*(U i)⁻¹*(U j)⁻¹) else 0

lemma action_nonneg (U : Field) : 0≤action U := by
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  split_ifs
  · exact (potential_bounds _).1
  · exact le_rfl

@[fun_prop] lemma continuous_action : Continuous action := by
  unfold action
  apply continuous_finsetSum
  intro i hi
  apply continuous_finsetSum
  intro j hj
  split_ifs <;> fun_prop

def signMask (σ : Fin 4 → Bool) : Field :=
  fun i => if σ i then su2CartanElement Real.pi else 1

def hemisphere : Set Field := {U | ∀i,0≤Thermal.scalar (U i)}

lemma measurableSet_hemisphere : MeasurableSet hemisphere := by
  have h (i : Fin 4) : MeasurableSet {U : Field | 0≤Thermal.scalar (U i)} :=
    measurableSet_le measurable_const (Thermal.continuous_scalar.comp (continuous_apply i)).measurable
  simpa only [hemisphere,Set.ofPred_forall] using MeasurableSet.iInter h

lemma scalar_sign_flip (U : SU2) : Thermal.scalar (su2CartanElement Real.pi*U) = -Thermal.scalar U := by
  simp only [Thermal.scalar,traceScore_flip,neg_neg]

lemma hemisphere_cover (U : Field) : ∃σ : Fin 4 → Bool,signMask σ*U∈hemisphere := by
  refine ⟨fun i => decide (Thermal.scalar (U i)<0),?_⟩
  intro i
  by_cases hi : Thermal.scalar (U i)<0
  · simpa [signMask,hi,scalar_sign_flip] using hi.le
  · simpa [signMask,hi] using le_of_not_gt hi

lemma integral_le_hemisphere (F : C(Field,ℝ)) (hF : ∀U,0≤F U)
    (hflip : ∀σ U,F (signMask σ*U)=F U) :
    (∫U,F U)≤16*(∫U in hemisphere,F U) := by
  have hi : Integrable (hemisphere.indicator F) (volume : Measure Field) :=
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume F.continuous).indicator measurableSet_hemisphere
  have hc (σ : Fin 4 → Bool) : Integrable (fun U => hemisphere.indicator F (signMask σ*U))
      (volume : Measure Field) :=
    (measurePreserving_mul_left volume (signMask σ)).integrable_comp_of_integrable hi
  have hp (U : Field) : F U≤∑σ : Fin 4 → Bool,hemisphere.indicator F (signMask σ*U) := by
    obtain ⟨σ,hσ⟩ := hemisphere_cover U
    calc
      F U = hemisphere.indicator F (signMask σ*U) := by rw [Set.indicator_of_mem hσ,hflip]
      _ ≤ _ := Finset.single_le_sum (f := fun τ : Fin 4 → Bool => hemisphere.indicator F (signMask τ*U)) (fun τ _ => by
        by_cases ht : signMask τ*U∈hemisphere
        · simpa only [Set.indicator_of_mem ht] using hF (signMask τ*U)
        · simp only [Set.indicator_of_notMem ht,le_refl]) (Finset.mem_univ σ)
  have h := integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume F.continuous)
    (integrable_finsetSum Finset.univ (fun σ _ => hc σ)) hp
  rw [integral_finsetSum _ (fun σ _ => hc σ)] at h
  simp_rw [integral_mul_left_eq_self] at h
  norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,nsmul_eq_mul,integral_indicator measurableSet_hemisphere] at h
  exact h

lemma quaternion_central : quaternion (su2CartanElement Real.pi)=(-1 : ℍ) := by
  apply Quaternion.ext <;> simp [quaternion,su2CartanElement_pi_val]

lemma action_signMask (σ : Fin 4 → Bool) (U : Field) : action (signMask σ*U)=action U := by
  have hneg (a b : ℍ) : ‖-a+b‖=‖a-b‖ := by
    calc
      _ = ‖-(a-b)‖ := congrArg norm (by abel)
      _ = _ := norm_neg _
  unfold action
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs
  · apply (mul_left_cancel₀ (by norm_num : (2:ℝ)≠0))
    rw [commutator_potential_norm,commutator_potential_norm]
    cases hi : σ i <;> cases hj : σ j <;>
      simp [signMask,hi,hj,quaternion_mul,quaternion_central,hneg]
  · rfl

lemma action_half_le (A : Fin 4 → Vector) (hA : ∀i,‖A i‖≤Real.pi/2) :
    action (fun i => expChart ((1/2:ℝ) • A i))≤action (fun i => expChart (A i))/4 := by
  unfold action
  simp_rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  split_ifs
  · exact commutator_potential_half_le (hA i) (hA j)
  · norm_num

lemma hemisphere_exp_iff {A : Fin 4 → Vector} (hA : A∈logDomain (Fin 4)) :
    (fun i => expChart (A i))∈hemisphere ↔ A∈Metric.closedBall (0 : Fin 4 → Vector) (Real.pi/2) := by
  simp only [hemisphere,Set.mem_ofPred_eq,scalar_expChart,Metric.mem_closedBall,dist_zero_right,
    pi_norm_le_iff_of_nonneg (show 0≤Real.pi/2 by positivity)]
  apply forall_congr'
  intro i
  have hi : ‖A i‖<Real.pi := by simpa only [Metric.mem_ball,dist_zero_right] using hA i (Set.mem_univ i)
  constructor
  · intro hc
    by_contra hn
    have hx := Real.cos_neg_of_pi_div_two_lt_of_lt (lt_of_not_ge hn)
      (hi.trans (by linarith [Real.pi_pos] : Real.pi<Real.pi+Real.pi/2))
    linarith
  · intro hn
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [norm_nonneg (A i),Real.pi_pos],hn⟩

lemma halfBall_subset_logDomain :
    Metric.closedBall (0 : Fin 4 → Vector) (Real.pi/2)⊆logDomain (Fin 4) := by
  intro A hA i hi
  have hn : ‖A‖≤Real.pi/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hA
  simpa only [Metric.mem_ball,dist_zero_right] using
    ((norm_le_pi_norm A i).trans hn).trans_lt (by linarith [Real.pi_pos] : Real.pi/2<Real.pi)

lemma integral_chart (F : Field → ℝ) (hF : AEStronglyMeasurable F (volume : Measure Field)) :
    (∫U,F U)=∫A in logDomain (Fin 4),productJacobian A*F (fun i => expChart (A i)) := by
  have hm := measurePreserving_pi_expChart (Fin 4)
  have he : (∫U,F U)=(∫A,F (fun i => expChart (A i)) ∂Measure.pi (fun _ : Fin 4 => logHaar)) := by
    rw [←hm.map_eq]
    exact integral_map hm.measurable.aemeasurable (by simpa only [hm.map_eq] using hF)
  rw [he,pi_logHaar_eq]
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold productJacobian;fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ (fun A => by
    change (ENNReal.ofReal (productJacobian A)).toReal • F (fun i => expChart (A i))=_
    rw [ENNReal.toReal_ofReal (show 0≤productJacobian A from Finset.prod_nonneg (fun _ _ => haarJacobian_nonneg _)),smul_eq_mul])

lemma integral_hemisphere_chart (F : C(Field,ℝ)) :
    (∫U in hemisphere,F U)=
      ∫A in Metric.closedBall (0 : Fin 4 → Vector) (Real.pi/2),productJacobian A*F (fun i => expChart (A i)) := by
  rw [←integral_indicator measurableSet_hemisphere]
  rw [integral_chart _ (F.continuous.measurable.indicator measurableSet_hemisphere).aestronglyMeasurable]
  let B := Metric.closedBall (0 : Fin 4 → Vector) (Real.pi/2)
  calc
    _ = ∫A in logDomain (Fin 4),B.indicator
        (fun A => productJacobian A*F (fun i => expChart (A i))) A := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_ball))] with A hA
      by_cases hb : A∈B
      · rw [Set.indicator_of_mem hb,Set.indicator_of_mem ((hemisphere_exp_iff hA).mpr hb)]
      · rw [Set.indicator_of_notMem hb,Set.indicator_of_notMem (fun h => hb ((hemisphere_exp_iff hA).mp h)),mul_zero]
    _ = _ := by
      rw [integral_indicator measurableSet_closedBall,Measure.restrict_restrict measurableSet_closedBall,
        Set.inter_eq_left.mpr halfBall_subset_logDomain]


def weight (β : ℝ) : C(Field,ℝ) :=
  ⟨fun U => Real.exp (-β*action U),Real.continuous_exp.comp (continuous_const.mul continuous_action)⟩
def partition (β : ℝ) : ℝ := ∫U,weight β U

def chartWeight (β : ℝ) (A : Fin 4 → Vector) : ℝ :=
  productJacobian A*weight β (fun i => expChart (A i))

@[fun_prop] lemma continuous_chartWeight (β : ℝ) : Continuous (chartWeight β) := by
  unfold chartWeight
  have hj : Continuous (productJacobian (ι := Fin 4)) := by unfold productJacobian;fun_prop
  have he : Continuous (fun A : Fin 4 → Vector => fun i : Fin 4 => expChart (A i)) := by fun_prop
  exact hj.mul ((weight β).continuous.comp he)

lemma chartWeight_nonneg (β : ℝ) (A : Fin 4 → Vector) : 0≤chartWeight β A :=
  mul_nonneg (Finset.prod_nonneg (fun _ _ => haarJacobian_nonneg _)) (Real.exp_nonneg _)

lemma partition_eq_chart (β : ℝ) :
    partition β=∫A in logDomain (Fin 4),chartWeight β A :=
  integral_chart (weight β) (weight β).continuous.aestronglyMeasurable

lemma partition_le_hemisphere (β : ℝ) :
    partition β≤16*(∫A in Metric.closedBall (0 : Fin 4 → Vector) (Real.pi/2),chartWeight β A) := by
  have h := integral_le_hemisphere (weight β) (fun _ => Real.exp_nonneg _)
    (fun σ U => by change Real.exp (-β*action (signMask σ*U))=Real.exp (-β*action U);rw [action_signMask])
  rw [integral_hemisphere_chart] at h
  exact h

lemma chartWeight_half_ge {β : ℝ} (hβ : 0≤β) (A : Fin 4 → Vector)
    (hA : A∈Metric.closedBall (0 : Fin 4 → Vector) (Real.pi/2)) :
    chartWeight (β/4) A≤chartWeight β ((1/2:ℝ) • A) := by
  have hn : ∀i,‖A i‖≤Real.pi/2 := by
    have hnorm : ‖A‖≤Real.pi/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hA
    exact fun i => (norm_le_pi_norm A i).trans hnorm
  have hJ : productJacobian A≤productJacobian ((1/2:ℝ) • A) :=
    Finset.prod_le_prod₀ (fun _ _ => haarJacobian_nonneg _) (fun i _ => haarJacobian_half_ge (A i))
  have hS := mul_le_mul_of_nonneg_left (action_half_le A hn) hβ
  have hE : weight (β/4) (fun i => expChart (A i))≤weight β (fun i => expChart (((1/2:ℝ) • A) i)) := by
    change Real.exp (-(β/4)*action (fun i => expChart (A i)))≤Real.exp (-β*action (fun i => expChart ((1/2:ℝ) • A i)))
    apply Real.exp_le_exp.mpr
    nlinarith
  exact mul_le_mul hJ hE (Real.exp_nonneg _) (Finset.prod_nonneg (fun _ _ => haarJacobian_nonneg _))

lemma half_scale_integral (f : (Fin 4 → Vector) → ℝ) :
    (∫A in Metric.closedBall (0 : Fin 4 → Vector) (Real.pi/2),f ((1/2:ℝ) • A))=
      4096*(∫A in Metric.closedBall (0 : Fin 4 → Vector) (Real.pi/4),f A) := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Fin 4 → Vector)) f
    (Metric.closedBall 0 (Real.pi/2)) (show (0:ℝ)<1/2 by norm_num)
  have hd : Module.finrank ℝ (Fin 4 → Vector)=12 := by
    simp [Module.finrank_pi_fintype,SU2WilsonCoordinates.Vector]
  rw [hd,smul_closedBall' (by norm_num : (1/2:ℝ)≠0),smul_zero] at h
  norm_num [Real.norm_eq_abs,smul_eq_mul] at h
  have hr : (1/2:ℝ)*(Real.pi/2)=Real.pi/4 := by ring
  simpa only [hr] using h

lemma chartWeight_integrable (β : ℝ) : IntegrableOn (chartWeight β) (logDomain (Fin 4)) volume := by
  apply ((continuous_chartWeight β).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Fin 4 → Vector) Real.pi)).mono_set
  intro A hA
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg Real.pi_pos.le]
  intro i
  exact (show ‖A i‖<Real.pi by simpa only [Metric.mem_ball,dist_zero_right] using hA i (Set.mem_univ i)).le

/-- A finite Haar comparison retaining all four periodic holonomies. -/
theorem partition_quarter_compare {β : ℝ} (hβ : 0≤β) : partition (β/4)≤65536*partition β := by
  have hfold := partition_le_hemisphere (β/4)
  have hlocal : (∫A in Metric.closedBall (0 : Fin 4 → Vector) (Real.pi/2),chartWeight (β/4) A)≤
      ∫A in Metric.closedBall (0 : Fin 4 → Vector) (Real.pi/2),chartWeight β ((1/2:ℝ) • A) := by
    have hf : IntegrableOn (chartWeight (β/4))
        (Metric.closedBall (0 : Fin 4 → Vector) (Real.pi/2)) volume :=
      (continuous_chartWeight (β/4)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hgcont : Continuous (fun A : Fin 4 → Vector => chartWeight β ((1/2:ℝ) • A)) :=
      (continuous_chartWeight β).comp (continuous_id.const_smul (1/2:ℝ))
    have hg : IntegrableOn (fun A : Fin 4 → Vector => chartWeight β ((1/2:ℝ) • A))
        (Metric.closedBall (0 : Fin 4 → Vector) (Real.pi/2)) volume :=
      hgcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    exact integral_mono_ae hf hg
      ((ae_restrict_mem measurableSet_closedBall).mono (fun A hA => chartWeight_half_ge hβ A hA))
  rw [half_scale_integral] at hlocal
  have hsmall : (∫A in Metric.closedBall (0 : Fin 4 → Vector) (Real.pi/4),chartWeight β A)≤partition β := by
    rw [partition_eq_chart]
    apply setIntegral_mono_set (chartWeight_integrable β) (ae_of_all _ (chartWeight_nonneg β))
    exact ae_of_all _ (fun A hA => halfBall_subset_logDomain
      (Metric.closedBall_subset_closedBall (by linarith [Real.pi_pos]) hA))
  nlinarith


lemma weight_pos (β : ℝ) (U : Field) : 0<weight β U := Real.exp_pos _
lemma partition_pos (β : ℝ) : 0<partition β :=
  WilsonBlockElimination.partition_pos volume (weight β) (weight_pos β)

/-- The normalized compact four-holonomy Wilson endpoint law. -/
def law (β : ℝ) : Measure Field := WilsonBlockElimination.normalizedLaw volume (weight β)
lemma law_probability (β : ℝ) : IsProbabilityMeasure (law β) :=
  WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume (weight β) (weight_pos β)

lemma exponential_action_integral (β t : ℝ) :
    (∫U,Real.exp (t*β*action U) ∂law β)=partition ((1-t)*β)/partition β := by
  let F : C(Field,ℝ) := ⟨fun U => Real.exp (t*β*action U),by fun_prop⟩
  change (∫U,F U ∂WilsonBlockElimination.normalizedLaw volume (weight β))=_
  rw [WilsonBlockElimination.integral_normalizedLaw volume (weight β) (weight_pos β) F]
  have he (U : Field) : weight β U*F U=weight ((1-t)*β) U := by
    change Real.exp (-β*action U)*Real.exp (t*β*action U)=Real.exp (-((1-t)*β)*action U)
    rw [←Real.exp_add]
    congr 1
    ring
  change ((∫U,weight β U*F U)/(∫U,weight β U))=_
  simp_rw [he]
  rfl

/-- Uniform exponential control of the endpoint action, at every nonnegative coupling. -/
theorem exponential_action_moment_le {β : ℝ} (hβ : 0≤β) :
    (∫U,Real.exp ((3/4:ℝ)*β*action U) ∂law β)≤65536 := by
  rw [exponential_action_integral]
  have he : (1-(3/4:ℝ))*β=β/4 := by ring
  rw [he]
  exact (div_le_iff₀ (partition_pos β)).mpr (partition_quarter_compare hβ)

/-- Every moment of the thermally normalized compact endpoint action is controlled. -/
theorem scaled_action_moment_le {β : ℝ} (hβ : 0≤β) (k : ℕ) :
    (∫U,(β*action U)^k ∂law β)≤(k.factorial:ℝ)*65536/(3/4:ℝ)^k := by
  have := law_probability β
  let H : C(Field,ℝ) := ⟨fun U => β*action U,by fun_prop⟩
  have h:=WilsonBlockElimination.expectation_pow_le_of_exp volume (weight β) H (weight_pos β)
    (fun U => mul_nonneg hβ (action_nonneg U)) (by norm_num : (0:ℝ)<3/4)
    (M:=65536) (by
      rw [←WilsonBlockElimination.integral_normalizedLaw volume (weight β) (weight_pos β)]
      simpa only [H,law,ContinuousMap.coe_mk,mul_assoc] using exponential_action_moment_le hβ) k
  rw [←WilsonBlockElimination.integral_normalizedLaw volume (weight β) (weight_pos β) (H^k)] at h
  exact h

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.Toron

section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Finset MeasureTheory
open scoped Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.ScaleTwo
open Mettapedia.ProbabilityTheory.ConditionalMoments

/-- The actual shared-background replica source is paid by the original fine
Wilson source with doubled charge. Its inverse fiber normalizer is retained. -/
theorem integral_replica_exp_pair_le (n : ℕ) (β : ℝ) (F : C(FineConfig n,ℝ)) :
    (∫p,Real.exp (F (chart n (p.1,p.2.1))+F (chart n (p.1,p.2.2))) ∂replicaLaw n β) ≤
      ∫U,Real.exp (2*F U) ∂fineLaw n β := by
  have hi : Integrable (fun U => Real.exp (2*F U)) (fineLaw n β) :=
    (Real.continuous_exp.comp (continuous_const.mul F.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h:=integral_exp_pair_le_of_marginals (replicaLaw n β) (fineLaw n β) (fineLaw n β)
    _ _ (measurePreserving_replica_left n β) (measurePreserving_replica_right n β)
    F F F.continuous.measurable F.continuous.measurable hi hi
  linarith
end Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.ScaleTwo


namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.Periodic
open WilsonBlockGauge WilsonBlockGauge.Periodic WilsonDyadicGeometry
open SU2WilsonBlockPilot SU2WilsonBlockIntegration StrongCouplingTwist MeasureTheory


def action (L : ℕ) (U : Link L → SU2) : ℝ :=
  ∑p : Plaquette L,potential (face U p.1 p.2.val.1 p.2.val.2)

lemma action_nonneg (L : ℕ) (U : Link L → SU2) : 0≤action L U :=
  Finset.sum_nonneg (fun _ _ => (potential_bounds _).1)

@[fun_prop] lemma continuous_action (L : ℕ) : Continuous (action L) := by
  unfold action
  apply continuous_finsetSum
  intro p hp
  unfold face
  fun_prop

lemma action_gaugeAct (L : ℕ) (g : Site L → SU2) (U : Link L → SU2) :
    action L (gaugeAct g U)=action L U := by
  unfold action
  apply Finset.sum_congr rfl
  intro p hp
  rw [face_gaugeAct]
  exact (specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant _ _

def density (L : ℕ) (β : ℝ) : C(Link L → SU2,ℝ) :=
  ⟨fun U => Real.exp (-β*action L U),by fun_prop⟩

def partition (L : ℕ) (β : ℝ) : ℝ := ∫U,density L β U

lemma density_pos (L : ℕ) (β : ℝ) (U : Link L → SU2) : 0<density L β U := Real.exp_pos _
lemma partition_pos (L : ℕ) (β : ℝ) : 0<partition L β :=
  WilsonBlockElimination.partition_pos volume (density L β) (density_pos L β)

/-- The full periodic Wilson partition has an exact rooted Haar representation,
for every even or odd side at least two and every real coupling. -/
theorem partition_rooted {L : ℕ} (hL : 2≤L) (β : ℝ) :
    partition L β=∫v : (forest hL).Complement → SU2,density L β ((forest hL).sectionField v) := by
  exact (forest hL).integral_invariant (volume : Measure SU2) (density L β) (fun U => by
    change Real.exp (-β*action L ((forest hL).gaugeFix U))=Real.exp (-β*action L U)
    rw [gaugeFix_eq_gaugeAct,action_gaugeAct])



/-- The same conservative factor applies to the usual six-orientation Wilson
action, including all periodic seams and arbitrary coarse holonomies. -/
theorem action_referenceLift_le {L : ℕ} (hL : 2≤L) (C : Link (L/2) → SU2) :
    action L (referenceLift hL C)≤81*action (L/2) C := by
  have hterm (c : Cell L) (b : Corner c) (p : Orientation) :
      potential (face (referenceLift hL C) (embed hL c b) p.val.1 p.val.2)≤
        potential (face C c p.val.1 p.val.2) := by
    have h:=face_referenceLift_sq_le hL length C c b p.val.1 p.val.2
    simp only [length_sq_potential] at h
    linarith
  unfold action
  simp only [Fintype.sum_prod_type]
  rw [←sum_cell_corners hL (fun x => ∑p : Orientation,potential (face (referenceLift hL C) x p.val.1 p.val.2))]
  calc
    _ ≤ ∑c : Cell L,(Fintype.card (Corner c):ℝ)*(∑p : Orientation,potential (face C c p.val.1 p.val.2)) := by
      apply sum_le_sum
      intro c hc
      calc
        _ ≤ ∑_b : Corner c,∑p : Orientation,potential (face C c p.val.1 p.val.2) := by
          gcongr with b hb p hp
          exact hterm c b p
        _ = _ := by simp
    _ ≤ ∑c : Cell L,81*(∑p : Orientation,potential (face C c p.val.1 p.val.2)) := by
      apply sum_le_sum
      intro c hc
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast CyclicCells.local_cell_card_le L c
      · exact sum_nonneg (fun p _ => (potential_bounds _).1)
    _ = _ := by rw [mul_sum]


/-- The auxiliary finite-coordinate model is exactly the original Wilson
model, with the same plaquette normalization. -/
theorem action_eq_totalAction (n : ℕ) (U : Link (n+3) → SU2) :
    action (n+3) U=SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  exact Finset.sum_congr rfl (fun p _ => congrArg potential (face_eq_holonomy n U p))

lemma partition_eq_wilsonPartition (n : ℕ) (β : ℝ) :
    partition (n+3) β=SU2WilsonAssembly.ScaleTwo.wilsonPartition n β := by
  unfold partition SU2WilsonAssembly.ScaleTwo.wilsonPartition
  congr 1
  funext U
  exact congrArg (fun t : ℝ => Real.exp (-β*t)) (action_eq_totalAction n U)



open WilsonBlockGauge SU2WilsonBlockPilot SU2WilsonBlockIntegration Finset

/-- The usual Wilson action obeys the same factor-nine coarse comparison. -/
theorem action_coarse_le {L : ℕ} (hL : 2≤L) (U : Link L → SU2)
    (hU : ∀l,(forest hL).IsTree l → U l=1) :
    action (L/2) (fun l => U (coarseLink hL l))≤9*action L U := by
  have horient (p : Orientation) :
      (∑c : Cell L,potential (face (fun l => U (coarseLink hL l)) c p.val.1 p.val.2))≤
        9*∑x : Site L,potential (face U x p.val.1 p.val.2) := by
    have hlocal (c : Cell L) :
        potential (face (fun l => U (coarseLink hL l)) c p.val.1 p.val.2)≤
          9*∑i ∈ range (CyclicCells.width L (c p.val.1)),∑j ∈ range (CyclicCells.width L (c p.val.2)),
            potential (face U (point hL c (plane p.val.1 p.val.2 i j)) p.val.1 p.val.2) := by
      have h:=rooted_coarse_face_sq_le hL length length_conjugate U hU c _ _ (ne_of_lt p.property)
      simp only [length_sq_potential,←mul_sum] at h
      linarith
    calc
      _ ≤ ∑c : Cell L,9*∑i ∈ range (CyclicCells.width L (c p.val.1)),∑j ∈ range (CyclicCells.width L (c p.val.2)),
          potential (face U (point hL c (plane p.val.1 p.val.2 i j)) p.val.1 p.val.2) := sum_le_sum (fun c _ => hlocal c)
      _ = 9*∑c : Cell L,∑i ∈ range (CyclicCells.width L (c p.val.1)),∑j ∈ range (CyclicCells.width L (c p.val.2)),
          potential (face U (point hL c (plane p.val.1 p.val.2 i j)) p.val.1 p.val.2) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_tiles_le hL _ _ (ne_of_lt p.property) (fun x => potential (face U x p.val.1 p.val.2))
          (fun x => (potential_bounds _).1)) (by norm_num)
  unfold action
  simp only [Fintype.sum_prod_type]
  calc
    _ = ∑p : Orientation,∑c : Cell L,potential (face (fun l => U (coarseLink hL l)) c p.val.1 p.val.2) := sum_comm
    _ ≤ ∑p : Orientation,9*∑x : Site L,potential (face U x p.val.1 p.val.2) := sum_le_sum (fun p _ => horient p)
    _ = _ := by rw [←mul_sum];congr 1;exact sum_comm



end Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.Periodic

end


noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open MeasureTheory Finset
open scoped Classical BigOperators

/-! Exact periodic partition comparison and original-measure source costs. -/
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.Periodic

open WilsonBlockGauge WilsonBlockGauge.Periodic WilsonDyadicGeometry
open SU2WilsonBlockPilot SU2WilsonBlockIntegration

/-- The retained axis links are genuine independent complement coordinates. -/
def coarseInclusion {L : ℕ} (hL : 2≤L) : Link (L/2) → (forest hL).Complement :=
  fun l => ⟨coarseLink hL l,not_isTree_coarseLink hL l⟩

lemma coarseInclusion_injective {L : ℕ} (hL : 2≤L) : Function.Injective (coarseInclusion hL) :=
  fun _ _ h => coarseLink_injective hL (congrArg Subtype.val h)

abbrev Free {L : ℕ} (hL : 2≤L) := {i : (forest hL).Complement // i∉Set.range (coarseInclusion hL)}

def complementEquiv {L : ℕ} (hL : 2≤L) : Link (L/2) ⊕ Free hL ≃ (forest hL).Complement :=
  (Equiv.sumCongr (Equiv.ofInjective (coarseInclusion hL) (coarseInclusion_injective hL))
    (Equiv.refl (Free hL))).trans (Equiv.sumCompl (fun i => i∈Set.range (coarseInclusion hL)))

@[simp] lemma complementEquiv_coarse {L : ℕ} (hL : 2≤L) (l : Link (L/2)) :
    complementEquiv hL (Sum.inl l)=coarseInclusion hL l := rfl

@[simp] lemma complementEquiv_free {L : ℕ} (hL : 2≤L) (l : Free hL) :
    complementEquiv hL (Sum.inr l)=l.val := rfl

def coordinates {L : ℕ} (hL : 2≤L) :
    ((Link (L/2) → SU2) × (Free hL → SU2)) ≃ᵐ ((forest hL).Complement → SU2) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Link (L/2) ⊕ Free hL => SU2)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : (forest hL).Complement => SU2) (complementEquiv hL))

@[simp] lemma coordinates_coarse {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) (v : Free hL → SU2)
    (l : Link (L/2)) : coordinates hL (c,v) (coarseInclusion hL l)=c l := by
  rw [←complementEquiv_coarse]
  simp only [coordinates,MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

@[simp] lemma coordinates_free {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) (v : Free hL → SU2)
    (l : Free hL) : coordinates hL (c,v) l.val=v l := by
  rw [←complementEquiv_free]
  simp only [coordinates,MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

@[fun_prop] lemma continuous_coordinates {L : ℕ} (hL : 2≤L) :
    Continuous (coordinates hL : ((Link (L/2) → SU2) × (Free hL → SU2)) → (forest hL).Complement → SU2) := by
  apply continuous_pi
  intro i
  obtain ⟨i,rfl⟩ := (complementEquiv hL).surjective i
  cases i with
  | inl l =>
    have he : (fun p : (Link (L/2) → SU2) × (Free hL → SU2) =>
        coordinates hL p (complementEquiv hL (Sum.inl l)))=(fun p => p.1 l) := by
      funext ⟨c,v⟩
      exact coordinates_coarse hL c v l
    rw [he]
    fun_prop
  | inr l =>
    have he : (fun p : (Link (L/2) → SU2) × (Free hL → SU2) =>
        coordinates hL p (complementEquiv hL (Sum.inr l)))=(fun p => p.2 l) := by
      funext ⟨c,v⟩
      exact coordinates_free hL c v l
    rw [he]
    fun_prop

lemma measurePreserving_coordinates {L : ℕ} (hL : 2≤L) :
    MeasurePreserving (coordinates hL : ((Link (L/2) → SU2) × (Free hL → SU2)) → (forest hL).Complement → SU2) :=
  (volume_measurePreserving_piCongrLeft (fun _ : (forest hL).Complement => SU2) (complementEquiv hL)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Link (L/2) ⊕ Free hL => (volume : Measure SU2)))

def rootedField {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) (v : Free hL → SU2) : Link L → SU2 :=
  (forest hL).sectionField (coordinates hL (c,v))

@[fun_prop] lemma continuous_rootedField {L : ℕ} (hL : 2≤L) :
    Continuous (Function.uncurry (rootedField hL)) :=
  (forest hL).continuous_sectionField.comp (continuous_coordinates hL)

lemma rootedField_tree {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) (v : Free hL → SU2)
    (l : Link L) (hl : (forest hL).IsTree l) : rootedField hL c v l=1 := by
  exact (forest hL).join_tree 1 _ l hl

lemma rootedField_coarse {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) (v : Free hL → SU2)
    (l : Link (L/2)) : rootedField hL c v (coarseLink hL l)=c l := by
  unfold rootedField Forest.sectionField
  rw [(forest hL).join_complement 1 _ _ (not_isTree_coarseLink hL l)]
  exact coordinates_coarse hL c v l

lemma rootedField_free {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) (v : Free hL → SU2)
    (l : Free hL) : rootedField hL c v l.val.val=v l := by
  unfold rootedField Forest.sectionField
  rw [(forest hL).join_complement 1 _ _ l.val.property]
  exact coordinates_free hL c v l

/-- Exact coarse/free Haar splitting of the original periodic partition. -/
theorem partition_coarse_free {L : ℕ} (hL : 2≤L) (β : ℝ) :
    partition L β=∫c : Link (L/2) → SU2,∫v : Free hL → SU2,
      Real.exp (-β*action L (rootedField hL c v)) := by
  rw [partition_rooted hL]
  rw [←(measurePreserving_coordinates hL).integral_comp' (fun w => density L β ((forest hL).sectionField w))]
  change (∫p : (Link (L/2) → SU2) × (Free hL → SU2),Real.exp (-β*action L (rootedField hL p.1 p.2)))=_
  exact integral_prod _ (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))

open WilsonBlockGauge WilsonBlockGauge.Periodic WilsonDyadicGeometry
open SU2WilsonBlockPilot SU2WilsonBlockIntegration

lemma sum_orientations (f : Fin 4 → Fin 4 → ℝ) :
    (∑p : Orientation,f p.val.1 p.val.2)=f 0 1+f 0 2+f 0 3+f 1 2+f 1 3+f 2 3 := by
  rw [←sum_subtype (univ.filter (fun p : Fin 4×Fin 4 => p.1<p.2))
    (fun p => by simp) (fun p => f p.1 p.2)]
  have ho : (univ.filter (fun p : Fin 4×Fin 4 => p.1<p.2))=
      {(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)} := by decide
  rw [ho]
  simp
  ring

lemma curvatureEnergy_length (L : ℕ) (U : Link L → SU2) :
    WilsonBlockGauge.Periodic.curvatureEnergy length U=8*action L U := by
  have hx (x : Site L) :
      (∑μ : Fin 4,∑ν : Fin 4,length (face U x μ ν)^2)=
        8*∑p : Orientation,potential (face U x p.val.1 p.val.2) := by
    rw [sum_orientations (fun μ ν => potential (face U x μ ν))]
    simp only [Fin.sum_univ_four,face_self,map_one_eq_zero,zero_pow (by decide : 2≠0)]
    rw [face_swap U x 0 1,face_swap U x 0 2,face_swap U x 0 3,
      face_swap U x 1 2,face_swap U x 1 3,face_swap U x 2 3]
    simp only [map_inv_eq_map,length_sq_potential]
    ring
  unfold WilsonBlockGauge.Periodic.curvatureEnergy action
  simp only [hx,Fintype.sum_prod_type,←mul_sum]

open WilsonBlockGauge WilsonBlockGauge.Periodic WilsonDyadicGeometry
open SU2WilsonBlockPilot SU2WilsonBlockIntegration

lemma potential_one : potential (1 : SU2)=0 := by
  have h:=length_sq_potential (1 : SU2)
  simp only [map_one_eq_zero,zero_pow (by decide : 2≠0)] at h
  linarith

def referenceFree {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) : Free hL → SU2 :=
  fun l => referenceLift hL c l.val.val

def relativeAction {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) (v : Free hL → SU2) : ℝ :=
  ∑l,potential (v l*(referenceFree hL c l)⁻¹)

@[fun_prop] lemma continuous_relativeAction {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) :
    Continuous (relativeAction hL c) := by
  unfold relativeAction
  apply continuous_finsetSum
  intro l _
  exact potential.continuous.comp ((continuous_apply l).mul continuous_const)

lemma relativeAction_eq_sum {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) (v : Free hL → SU2) :
    relativeAction hL c v=∑l : Link L,potential (rootedField hL c v l*(referenceLift hL c l)⁻¹) := by
  rw [←Fintype.sum_subtype_add_sum_subtype (fun l : Link L => (forest hL).IsTree l)]
  have ht (l : (forest hL).Tree) : potential (rootedField hL c v l.val*(referenceLift hL c l.val)⁻¹)=0 := by
    rw [rootedField_tree hL c v l.val l.property,referenceLift_rooted hL c l.val l.property]
    simpa only [inv_one,mul_one] using potential_one
  simp only [ht,sum_const_zero,zero_add]
  rw [←(complementEquiv hL).sum_comp]
  simp only [Fintype.sum_sum_type,complementEquiv_coarse,complementEquiv_free]
  have hc (l : Link (L/2)) : potential (rootedField hL c v (coarseInclusion hL l).val*
      (referenceLift hL c (coarseInclusion hL l).val)⁻¹)=0 := by
    change potential (rootedField hL c v (coarseLink hL l)*(referenceLift hL c (coarseLink hL l))⁻¹)=0
    rw [rootedField_coarse,referenceLift_coarseLink,mul_inv_cancel,potential_one]
  simp only [hc,sum_const_zero,zero_add,rootedField_free]
  rfl

lemma relativeAction_le_action {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) (v : Free hL → SU2) :
    relativeAction hL c v≤4904478720*action L (rootedField hL c v) := by
  have h:=rooted_relative_energy_le hL length length_conjugate (rootedField hL c v) (rootedField_tree hL c v)
  have hc : (fun l => rootedField hL c v (coarseLink hL l))=c := by funext l;exact rootedField_coarse hL c v l
  rw [hc,curvatureEnergy_length] at h
  simp only [length_sq_potential,←mul_sum,←relativeAction_eq_sum] at h
  linarith

lemma action_ge_coarse_relative {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) (v : Free hL → SU2) :
    action (L/2) c/18+relativeAction hL c v/9808957440≤action L (rootedField hL c v) := by
  have h1:=relativeAction_le_action hL c v
  have h2:=action_coarse_le hL (rootedField hL c v) (rootedField_tree hL c v)
  have hc : (fun l => rootedField hL c v (coarseLink hL l))=c := by funext l;exact rootedField_coarse hL c v l
  rw [hc] at h2
  linarith

lemma action_le_coarse_relative {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) (v : Free hL → SU2) :
    action L (rootedField hL c v)≤512*relativeAction hL c v+162*action (L/2) c := by
  let U:=rootedField hL c v
  let R:=referenceLift hL c
  have hp:=WilsonBlockGauge.Periodic.pair_curvatureEnergy_le_linkEnergy length length_conjugate U R
  have hu : WilsonBlockGauge.Periodic.curvatureEnergy length U≤
      2*(∑x : Site L,∑μ : Fin 4,∑ν : Fin 4,length (face U x μ ν*(face R x μ ν)⁻¹)^2)+
        2*WilsonBlockGauge.Periodic.curvatureEnergy length R := by
    unfold WilsonBlockGauge.Periodic.curvatureEnergy
    simp only [mul_sum,←sum_add_distrib]
    gcongr with x _ μ _ ν _
    have h:=seminorm_triangle length (face U x μ ν) (face R x μ ν) 1
    simp only [inv_one,mul_one] at h
    have hsq:=(sq_le_sq₀ (apply_nonneg length _) (add_nonneg (apply_nonneg length _) (apply_nonneg length _))).mpr h
    nlinarith [sq_nonneg (length (face U x μ ν*(face R x μ ν)⁻¹)-length (face R x μ ν))]
  rw [curvatureEnergy_length,curvatureEnergy_length] at hu
  simp only [length_sq_potential,←mul_sum] at hp hu
  have he : (∑l : Link L,potential (U l*(R l)⁻¹))=relativeAction hL c v := (relativeAction_eq_sum hL c v).symm
  rw [he] at hp
  have href:=action_referenceLift_le hL c
  have hr : 0≤relativeAction hL c v := sum_nonneg (fun l _ => (potential_bounds _).1)
  change action L U≤_
  change action L R≤_ at href
  linarith

open WilsonBlockGauge WilsonBlockGauge.Periodic WilsonDyadicGeometry
open SU2WilsonBlockPilot SU2WilsonBlockIntegration
open CompactTransferGap.IntegralKernel

lemma integral_exp_relativeAction {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) (t : ℝ) :
    (∫v : Free hL → SU2,Real.exp (-t*relativeAction hL c v))=(Thermal.laplace t)^Fintype.card (Free hL) := by
  let F := fun v : Free hL → SU2 => Real.exp (-t*∑l,potential (v l))
  change (∫v : Free hL → SU2,F (v*(referenceFree hL c)⁻¹))=_
  rw [integral_mul_right_eq_self F ((referenceFree hL c)⁻¹)]
  dsimp only [F]
  simp_rw [mul_sum,Real.exp_sum]
  change (∫v : Free hL → SU2,∏l,Real.exp (-t*potential (v l))
    ∂Measure.pi (fun _ : Free hL => (volume : Measure SU2)))=_
  simpa only [Thermal.laplace,prod_const,card_univ] using
    integral_fintype_prod_eq_prod (μ:=fun _ : Free hL => (volume : Measure SU2))
      (fun _ : Free hL => fun U : SU2 => Real.exp (-t*potential U))

lemma integral_exp_affine_relativeAction {L : ℕ} (hL : 2≤L) (c : Link (L/2) → SU2) (t b : ℝ) :
    (∫v : Free hL → SU2,Real.exp (-t*relativeAction hL c v-b))=
      Real.exp (-b)*(Thermal.laplace t)^Fintype.card (Free hL) := by
  have he (v : Free hL → SU2) : Real.exp (-t*relativeAction hL c v-b)=
      Real.exp (-b)*Real.exp (-t*relativeAction hL c v) := by
    rw [←Real.exp_add];congr 1;ring
  simp_rw [he]
  rw [integral_const_mul,integral_exp_relativeAction]

lemma retained_partition_comparison {L : ℕ} (hL : 2≤L) {β : ℝ} (hβ : 0≤β) (c : Link (L/2) → SU2) :
    Real.exp (-162*β*action (L/2) c)*(Thermal.laplace (512*β))^Fintype.card (Free hL)≤
      (∫v : Free hL → SU2,Real.exp (-β*action L (rootedField hL c v))) ∧
    (∫v : Free hL → SU2,Real.exp (-β*action L (rootedField hL c v)))≤
      Real.exp (-(β/18)*action (L/2) c)*(Thermal.laplace (β/9808957440))^Fintype.card (Free hL) := by
  have hc : Continuous (rootedField hL c) :=
    (continuous_rootedField hL).comp (continuous_const.prodMk continuous_id)
  have int {f : (Free hL → SU2) → ℝ} (hf : Continuous f) : Integrable f volume :=
    integrable_continuous_fun _ hf
  constructor
  · calc
      _ = ∫v : Free hL → SU2,Real.exp (-(512*β)*relativeAction hL c v-162*β*action (L/2) c) := by
        rw [integral_exp_affine_relativeAction];congr 2;ring
      _ ≤ _ := by
        apply integral_mono (int (by fun_prop)) (int (by fun_prop))
        intro v
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left (action_le_coarse_relative hL c v) hβ]
  · calc
      _ ≤ ∫v : Free hL → SU2,Real.exp (-(β/9808957440)*relativeAction hL c v-(β/18)*action (L/2) c) := by
        apply integral_mono (int (by fun_prop)) (int (by fun_prop))
        intro v
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left (action_ge_coarse_relative hL c v) hβ]
      _ = _ := by simpa only [neg_mul] using
        integral_exp_affine_relativeAction hL c (β/9808957440) ((β/18)*action (L/2) c)

lemma partition_comparison {L : ℕ} (hL : 2≤L) {β : ℝ} (hβ : 0≤β) :
    (Thermal.laplace (512*β))^Fintype.card (Free hL)*partition (L/2) (162*β)≤partition L β ∧
    partition L β≤(Thermal.laplace (β/9808957440))^Fintype.card (Free hL)*partition (L/2) (β/18) := by
  have hi : Integrable (fun p : (Link (L/2) → SU2) × (Free hL → SU2) =>
      Real.exp (-β*action L (rootedField hL p.1 p.2))) volume := integrable_continuous_fun _ (by fun_prop)
  have hi' := hi.integral_prod_left
  rw [partition_coarse_free hL]
  have int {f : (Link (L/2) → SU2) → ℝ} (hf : Continuous f) : Integrable f volume := integrable_continuous_fun _ hf
  constructor
  · have h := integral_mono (int (by fun_prop : Continuous (fun c : Link (L/2) → SU2 =>
        Real.exp (-162*β*action (L/2) c)*(Thermal.laplace (512*β))^Fintype.card (Free hL)))) hi'
      (fun c => (retained_partition_comparison hL hβ c).1)
    rw [integral_mul_const] at h
    have he : (-162)*β=-(162*β) := by ring
    rw [he] at h
    simpa only [mul_comm,partition,density,ContinuousMap.coe_mk] using h
  · have h := integral_mono hi' (int (by fun_prop : Continuous (fun c : Link (L/2) → SU2 =>
        Real.exp (-(β/18)*action (L/2) c)*(Thermal.laplace (β/9808957440))^Fintype.card (Free hL))))
      (fun c => (retained_partition_comparison hL hβ c).2)
    rw [integral_mul_const] at h
    simpa only [mul_comm,partition,density,ContinuousMap.coe_mk] using h

open WilsonBlockGauge WilsonBlockGauge.Periodic WilsonDyadicGeometry
open SU2WilsonBlockPilot SU2WilsonBlockIntegration
open CompactTransferGap.IntegralKernel

def oneLinkEquiv : Fin 4 ≃ Link 1 := (Equiv.uniqueProd (Fin 4) (Site 1)).symm

def oneCoordinates : Toron.Field ≃ᵐ (Link 1 → SU2) :=
  MeasurableEquiv.piCongrLeft (fun _ : Link 1 => SU2) oneLinkEquiv

lemma oneCoordinates_apply (U : Toron.Field) (l : Link 1) : oneCoordinates U l=U l.2 := by
  rw [←oneLinkEquiv.apply_symm_apply l]
  simp only [oneCoordinates,MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

lemma action_oneCoordinates (U : Toron.Field) : action 1 (oneCoordinates U)=Toron.action U := by
  unfold action
  simp only [Fintype.sum_prod_type]
  have he (x : Site 1) (p : Orientation) :
      potential (face (oneCoordinates U) x p.val.1 p.val.2)=
        potential (U p.val.1*U p.val.2*(U p.val.1)⁻¹*(U p.val.2)⁻¹) := by
    simp only [face,oneCoordinates_apply]
  simp only [he,Fintype.sum_unique]
  rw [←sum_subtype (univ.filter (fun p : Fin 4×Fin 4 => p.1<p.2))
    (fun p => by simp) (fun p => potential (U p.1*U p.2*(U p.1)⁻¹*(U p.2)⁻¹))]
  simp only [sum_filter,Fintype.sum_prod_type,Toron.action]

lemma partition_one (β : ℝ) : partition 1 β=Toron.partition β := by
  have h:=volume_measurePreserving_piCongrLeft (fun _ : Link 1 => SU2) oneLinkEquiv
  unfold partition
  rw [←h.integral_comp' (density 1 β)]
  change (∫U : Toron.Field,Real.exp (-β*action 1 (oneCoordinates U)))=_
  simp only [action_oneCoordinates]
  rfl

lemma partition_antitone (L : ℕ) : Antitone (partition L) := by
  intro a b hab
  unfold partition
  apply integral_mono (integrable_continuous_fun _ (density L b).continuous)
    (integrable_continuous_fun _ (density L a).continuous)
  intro U
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg hab) (action_nonneg L U)

lemma partition_zero (L : ℕ) : partition L 0=1 := by
  simp [partition,density]

lemma partition_one_half {β : ℝ} (hβ : 0≤β) : partition 1 (β/2)≤65536*partition 1 β := by
  rw [partition_one,partition_one]
  have h : partition 1 (β/2)≤partition 1 (β/4) := partition_antitone 1 (by linarith)
  rw [partition_one,partition_one] at h
  exact h.trans (Toron.partition_quarter_compare hβ)

lemma card_free_le {L : ℕ} (hL : 2≤L) : Fintype.card (Free hL)≤4*L^4 := by
  have h:=Fintype.card_le_of_injective (fun l : Free hL => l.val.val)
    (Subtype.val_injective.comp Subtype.val_injective)
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.mul_comm] using h

open WilsonBlockGauge WilsonBlockGauge.Periodic WilsonDyadicGeometry
open SU2WilsonBlockPilot SU2WilsonBlockIntegration

lemma log_partition_ratio_le_coarse {L : ℕ} (hL : 2≤L) {β : ℝ} (hβ : 0<β) :
    Real.log (partition L (β/2))-Real.log (partition L β)≤
      (Fintype.card (Free hL):ℝ)*(8*Real.log 10044372418560)+
      (Real.log (partition (L/2) (β/36))-Real.log (partition (L/2) (162*β))) := by
  have h1:=(partition_comparison hL (show 0≤β/2 by positivity)).2
  have h2:=(partition_comparison hL hβ.le).1
  have h3:=Thermal.laplace_le_ratio_pow_mul (a:=(β/2)/9808957440) (b:=512*β)
    (by positivity) (by linarith)
  have he : (512*β)/((β/2)/9808957440)=10044372418560 := by field_simp;ring
  rw [he] at h3
  have hp:=pow_le_pow_left₀ (Thermal.laplace_pos _).le h3 (Fintype.card (Free hL))
  rw [mul_pow] at hp
  have h4:=mul_le_mul_of_nonneg_right hp (partition_pos (L/2) ((β/2)/18)).le
  have hupper:=Real.log_le_log (partition_pos L (β/2)) (h1.trans h4)
  have hlower:=Real.log_le_log (mul_pos (pow_pos (Thermal.laplace_pos _) _) (partition_pos (L/2) (162*β))) h2
  have hp0 : 0<(10044372418560^8:ℝ)^Fintype.card (Free hL) := by positivity
  have hlap : 0<(Thermal.laplace (512*β))^Fintype.card (Free hL) := pow_pos (Thermal.laplace_pos _) _
  rw [Real.log_mul (mul_pos hp0 hlap).ne' (partition_pos _ _).ne',Real.log_mul hp0.ne' hlap.ne',
    Real.log_pow,Real.log_pow] at hupper
  rw [Real.log_mul (pow_pos (Thermal.laplace_pos _) _).ne' (partition_pos _ _).ne'] at hlower
  have hd : (β/2)/18=β/36 := by ring
  rw [hd] at hupper
  norm_num only [Nat.cast_ofNat] at hupper
  linarith

/-- A uniform finite-volume partition cost; no coarse partition bound is assumed. -/
def partitionCost : ℝ := (512/3)*Real.log 10044372418560

lemma partitionCost_pos : 0<partitionCost := by
  unfold partitionCost
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

lemma log_endpoint_le_partitionCost : Real.log (65536:ℝ)≤partitionCost := by
  have hl : Real.log (65536:ℝ)≤Real.log 10044372418560 := Real.log_le_log (by norm_num) (by norm_num)
  have hp : 0≤Real.log (10044372418560:ℝ) := Real.log_nonneg (by norm_num)
  unfold partitionCost
  linarith

lemma coarse_log_cost {L : ℕ} {β B : ℝ} (hβ : 0<β)
    (hcoarse : ∀t : ℝ,0<t → Real.log (partition L (t/2))-Real.log (partition L t)≤B) :
    Real.log (partition L (β/36))-Real.log (partition L (162*β))≤13*B := by
  have hs:=sum_le_sum (s:=range 13) (fun i hi =>
    hcoarse ((2:ℝ)^(i+1)*(β/36)) (by positivity))
  have he (i : ℕ) : ((2:ℝ)^(i+1)*(β/36))/2=(2:ℝ)^i*(β/36) := by rw [pow_succ];ring
  simp_rw [he] at hs
  rw [sum_range_sub' (fun i : ℕ => Real.log (partition L ((2:ℝ)^i*(β/36)))) 13] at hs
  simp only [pow_zero,one_mul,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at hs
  have hb : 162*β≤(2:ℝ)^13*(β/36) := by norm_num;linarith
  have hm:=Real.log_le_log (partition_pos L ((2:ℝ)^13*(β/36))) (partition_antitone L hb)
  linarith

/-- Constants precede every positive finite side and every positive coupling. -/
theorem log_partition_half_le (L : ℕ) (hL : 1≤L) {β : ℝ} (hβ : 0<β) :
    Real.log (partition L (β/2))-Real.log (partition L β)≤partitionCost*(L:ℝ)^4 := by
  induction L using Nat.strongRecOn generalizing β with
  | ind L ih =>
    by_cases h1 : L=1
    · subst L
      have h:=Real.log_le_log (partition_pos 1 (β/2)) (partition_one_half hβ.le)
      rw [Real.log_mul (by norm_num : (65536:ℝ)≠0) (partition_pos 1 β).ne'] at h
      norm_num only [Nat.cast_one,one_pow,mul_one]
      linarith [log_endpoint_le_partitionCost]
    · have hL2 : 2≤L := by omega
      have hsmall : L/2<L := Nat.div_lt_self (by omega) (by omega)
      have hhalf : 1≤L/2 := by omega
      have hc:=coarse_log_cost (L:=L/2) (B:=partitionCost*((L/2:ℕ):ℝ)^4) hβ
        (fun t ht => ih (L/2) hsmall hhalf ht)
      have h:=log_partition_ratio_le_coarse hL2 hβ
      have hcnt : (Fintype.card (Free hL2):ℝ)≤4*(L:ℝ)^4 := by exact_mod_cast card_free_le hL2
      have hgeom : 16*((L/2:ℕ):ℝ)^4≤(L:ℝ)^4 := by exact_mod_cast CyclicCells.four_dimensional_ratio hL2
      have hl : 0≤Real.log (10044372418560:ℝ) := Real.log_nonneg (by norm_num)
      have hc1:=mul_le_mul_of_nonneg_right hcnt (show 0≤8*Real.log (10044372418560:ℝ) by positivity)
      have hc2:=mul_le_mul_of_nonneg_left hgeom partitionCost_pos.le
      unfold partitionCost at *
      nlinarith

theorem partition_half_compare (L : ℕ) (hL : 1≤L) {β : ℝ} (hβ : 0≤β) :
    partition L (β/2)≤Real.exp (partitionCost*(L:ℝ)^4)*partition L β := by
  rcases hβ.eq_or_lt with rfl|hβ
  · simp only [zero_div,partition_zero,mul_one]
    exact Real.one_le_exp (mul_nonneg partitionCost_pos.le (by positivity))
  · have h:=log_partition_half_le L hL hβ
    have he:=Real.exp_le_exp.mpr (show Real.log (partition L (β/2))≤
        partitionCost*(L:ℝ)^4+Real.log (partition L β) by linarith)
    simpa only [Real.exp_add,Real.exp_log (partition_pos _ _)] using he

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.Periodic

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.ScaleTwo
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonBlockIntegration
open WilsonBlockElimination CompactTransferGap
open Mettapedia.ProbabilityTheory.ConditionalMoments
open TreeGauge WilsonReflectionPositivity
namespace FullSource

lemma source_false (n : ℕ) (β t : ℝ) (p : Plaquette 4 (doubleIndex n)) :
    Lattice.Dissemination.Full.sourcePartition (d:=3) (n:=n+1) volume potential β t p (fun _ => false)=
      wilsonPartition (doubleIndex n) β := by
  rw [Lattice.Dissemination.Full.sourcePartition_false]
  simp only [←ReflectionSource.density_eq]
  change (∫U : FineConfig n,fineDensity n β U)=wilsonPartition (doubleIndex n) β
  unfold wilsonPartition
  apply integral_congr_ae
  filter_upwards [] with U
  rw [←Real.exp_log (fineDensity_pos n β U),log_fineDensity_totalAction]

lemma pattern_source_eq (n : ℕ) (β t : ℝ) (p : Plaquette 4 (doubleIndex n))
    (σ : Site 4 (doubleIndex n) → Bool) :
    (∫U,Real.exp (t*β*disseminatedAction p σ U) ∂fineLaw n β)=
      Lattice.Dissemination.Full.sourcePartition (d:=3) (n:=n+1) volume potential β t p σ /
      Lattice.Dissemination.Full.sourcePartition (d:=3) (n:=n+1) volume potential β t p (fun _ => false) := by
  let F : C(FineConfig n,ℝ):=⟨fun U => Real.exp (t*β*disseminatedAction p σ U),by fun_prop⟩
  have h:=integral_normalizedLaw volume (fineDensity n β) (fineDensity_pos n β) F
  change (∫U,F U ∂fineLaw n β)=_ at h
  change (∫U,F U ∂fineLaw n β)=_
  rw [h]
  unfold Lattice.Dissemination.Full.sourcePartition expectation
  apply congrArg₂ (· / ·)
  · apply integral_congr_ae
    filter_upwards with U
    rw [ReflectionSource.density_eq, mul_comm]
    exact congrArg (fun z : ℝ => Real.exp (t*β*z) *
      Lattice.density (d:=3) (n:=n+1) potential β U) (disseminatedAction_source p σ U)
  · apply integral_congr_ae
    filter_upwards with U
    rw [ReflectionSource.density_eq, Chessboard.weighted_false, mul_zero,
      Real.exp_zero, one_mul]

lemma log_partition_per_site_le (n : ℕ) {β : ℝ} (hβ : 0<β) :
    (Real.log (wilsonPartition (doubleIndex n) (β/2))-Real.log (wilsonPartition (doubleIndex n) β))/
      Fintype.card (Site 4 (doubleIndex n))≤Periodic.partitionCost := by
  have h:=Periodic.log_partition_half_le (doubleIndex n+3) (by omega) hβ
  rw [Periodic.partition_eq_wilsonPartition,Periodic.partition_eq_wilsonPartition] at h
  have he : (Fintype.card (Site 4 (doubleIndex n)):ℝ)=((doubleIndex n+3:ℕ):ℝ)^4 := by
    simp [StrongCouplingCrossing.Site,Fintype.card_fun]
  rw [he]
  apply (div_le_iff₀ (by positivity)).mpr
  exact h

theorem pattern_source_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (p : Plaquette 4 (doubleIndex n)) (σ : Site 4 (doubleIndex n) → Bool) :
    (∫U,Real.exp (thermalSourceScale*β*disseminatedAction p σ U) ∂fineLaw n β)≤
      Real.exp (Chessboard.mass σ*Periodic.partitionCost) := by
  rw [pattern_source_eq]
  let Z:=Lattice.Dissemination.Full.sourcePartition (d:=3) (n:=n+1)
    volume potential β thermalSourceScale p
  have hZ : ∀τ,0<Z τ := Lattice.Dissemination.Full.sourcePartition_pos
    (d:=3) (n:=n+1) volume potential.continuous β thermalSourceScale p
  apply (Real.log_le_iff_le_exp (div_pos (hZ σ) (hZ (fun _ => false)))).mp
  rw [Real.log_div (hZ σ).ne' (hZ (fun _ => false)).ne']
  have h:=Lattice.Dissemination.Full.log_pattern_source_le_half
    (d:=3) (n:=n+1) (volume : Measure SU2) ReflectionSource.haar_map_inv potential.continuous
    (specialUnitaryWilsonPotential (Fin 2)).conjugation_invariant ReflectionSource.potential_inv
    (fun U => (potential_bounds U).1) hβ.le thermalSourceScale_pos.le (by norm_num [thermalSourceScale]) p σ
  apply h.trans
  rw [source_false,source_false]
  have hb:=log_partition_per_site_le n hβ
  have hh:=mul_le_mul_of_nonneg_left hb (show 0≤Chessboard.mass σ by unfold Chessboard.mass;positivity)
  change Chessboard.mass σ/(Fintype.card (Site 4 (doubleIndex n)):ℝ)*
    (Real.log (wilsonPartition (doubleIndex n) (β/2))-Real.log (wilsonPartition (doubleIndex n) β))≤_
  simpa only [div_mul_eq_mul_div,mul_div_assoc] using hh

lemma sameClass_source_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (Plaquette 4 (doubleIndex n))) (p : Plaquette 4 (doubleIndex n))
    (he : ∀q∈S,reflectionClass q=reflectionClass p) :
    (∫U,Real.exp (thermalSourceScale*β*(∑q∈S,plaquetteAction q U)) ∂fineLaw n β)≤
      Real.exp ((S.card:ℝ)*Periodic.partitionCost) := by
  have hi:=injOn_fst_of_reflectionClass S p he
  have h:=pattern_source_le n hβ p (fun x => decide (x∈S.image Prod.fst))
  simp_rw [disseminatedAction_eq_sum_sameClass n S p he] at h
  rw [mass_selected_sites,Finset.card_image_of_injOn hi] at h
  exact h

/-- Original full-Wilson joint sources, with constants before volume, coupling
and the selected physical plaquette set. -/
theorem plaquette_set_source_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp (jointSourceScale*β*(∑p∈S,plaquetteAction p U)) ∂fineLaw n β)≤
      Real.exp ((S.card:ℝ)*Periodic.partitionCost) := by
  have h:=integral_exp_sum_le_of_color (fineLaw n β) S (reflectionClass (n:=n))
    (fun p U => plaquetteAction p U) (fun p => (plaquetteAction p).continuous.measurable)
    (thermalSourceScale*β) Periodic.partitionCost Periodic.partitionCost_pos.le
    (fun c => IntegralKernel.integrable_continuous_fun _ (by fun_prop)) (fun c => by
      rcases (S.filter (fun p => (reflectionClass (n:=n)) p=c)).eq_empty_or_nonempty with he|he
      · simp [he]
      · obtain ⟨p,hp⟩:=he
        simpa only [mul_comm] using sameClass_source_le n hβ (S.filter (fun p => (reflectionClass (n:=n)) p=c)) p
          (fun q hq => (mem_filter.mp hq).2.trans (mem_filter.mp hp).2.symm))
  have he : (thermalSourceScale*β)/(Fintype.card ReflectionClass)=jointSourceScale*β := by
    rw [reflectionClass_card];unfold jointSourceScale;ring
  rw [he] at h
  simpa only [mul_comm] using h

end FullSource
end Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.ScaleTwo

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.ScaleTwo.FullSource
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonBlockIntegration WilsonBlockGauge
open WilsonBlockElimination CompactTransferGap TreeGauge

def coarseSourceScale : ℝ:=jointSourceScale/4
lemma coarseSourceScale_pos : 0<coarseSourceScale := div_pos jointSourceScale_pos (by norm_num)

/-- The ordered four-tile comparison transports the physical source bound to
the actual generated coarse law. -/
theorem coarse_plaquette_set_source_le (n : ℕ) {β : ℝ} (hβ : 0<β) (S : Finset (Plaquette 4 n)) :
    (∫c,Real.exp (coarseSourceScale*β*(∑p∈S,plaquetteAction p c)) ∂coarseLaw n β)≤
      Real.exp ((S.card:ℝ)*(4*Periodic.partitionCost)) := by
  let T:= (S×ˢ(univ : Finset (Fin 2×Fin 2))).image (fun pi => blockPlaquetteTile pi.1 pi.2)
  have hcard : T.card=4*S.card := by
    rw [card_image_of_injective _ blockPlaquetteTile_injective,card_product]
    norm_num [mul_comm]
  have hsum (U : FineConfig n) : (∑p∈S,∑i : Fin 2×Fin 2,plaquetteAction (blockPlaquetteTile p i) U)=
      ∑q∈T,plaquetteAction q U := by
    rw [sum_image (fun a _ b _ h => blockPlaquetteTile_injective h)]
    rw [sum_product]
  have hp (U : FineConfig n) : (∑p∈S,plaquetteAction p (blockField U))≤4*∑q∈T,plaquetteAction q U := by
    have h:=sum_le_sum (s:=S) (fun p _ => plaquetteAction_blockField_le n U p)
    simpa only [←mul_sum,hsum] using h
  have hm:=measurePreserving_blockField_coarseLaw n β
  have hf : StronglyMeasurable (fun c : CoarseConfig n =>
      Real.exp (coarseSourceScale*β*(∑p∈S,plaquetteAction p c))) :=
    (show Continuous _ by fun_prop).stronglyMeasurable
  have hm':=integral_map_of_stronglyMeasurable (μ:=fineLaw n β) hm.measurable hf
  rw [hm.map_eq] at hm'
  rw [hm']
  have hpoint (U : FineConfig n) : Real.exp (coarseSourceScale*β*(∑p∈S,plaquetteAction p (blockField U)))≤
      Real.exp (jointSourceScale*β*(∑q∈T,plaquetteAction q U)) := by
    apply Real.exp_le_exp.mpr
    have h:=mul_le_mul_of_nonneg_left (hp U) (show 0≤coarseSourceScale*β from mul_nonneg coarseSourceScale_pos.le hβ.le)
    dsimp [coarseSourceScale] at h ⊢
    nlinarith
  have hc : Continuous (blockField (d:=4) (n:=n) (E:=SU2)) :=
    (PairedLinks.blockMap (blockIndexEquiv 4 n)).continuous
  have h:=integral_mono (IntegralKernel.integrable_continuous_fun (fineLaw n β) (by fun_prop))
    (IntegralKernel.integrable_continuous_fun (fineLaw n β) (by fun_prop)) hpoint
  apply h.trans
  have hs:=plaquette_set_source_le n hβ T
  rw [hcard,Nat.cast_mul,Nat.cast_ofNat] at hs
  convert hs using 1 <;> congr 1 <;> ring

/-- The two replicas share the actual coarse background and pay doubled source
strength through their exact marginals. -/
theorem replica_plaquette_set_source_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (Plaquette 4 (doubleIndex n))) :
    (∫p,Real.exp ((jointSourceScale/2)*β*((∑q∈S,plaquetteAction q (chart n (p.1,p.2.1)))+
      (∑q∈S,plaquetteAction q (chart n (p.1,p.2.2))))) ∂replicaLaw n β)≤
      Real.exp ((S.card:ℝ)*Periodic.partitionCost) := by
  let F : C(FineConfig n,ℝ):=⟨fun U => (jointSourceScale/2)*β*(∑q∈S,plaquetteAction q U),by fun_prop⟩
  have h:=integral_replica_exp_pair_le n β F
  have hl (p : CoarseConfig n × (Fluctuation n × Fluctuation n)) :
      F (chart n (p.1,p.2.1))+F (chart n (p.1,p.2.2))=
        (jointSourceScale/2)*β*((∑q∈S,plaquetteAction q (chart n (p.1,p.2.1)))+
          (∑q∈S,plaquetteAction q (chart n (p.1,p.2.2)))) := by dsimp [F];ring
  have hr (U : FineConfig n) : 2*F U=jointSourceScale*β*(∑q∈S,plaquetteAction q U) := by dsimp [F];ring
  simp_rw [hl,hr] at h
  exact h.trans (plaquette_set_source_le n hβ S)

/-- Joint thermal-scale curvature tails under the generated coarse measure. -/
theorem coarse_bad_plaquettes_le (n : ℕ) {β : ℝ} (hβ : 0<β) (A : ℝ) (S : Finset (Plaquette 4 n)) :
    (coarseLaw n β).real {c | ∀p∈S,A≤β*plaquetteAction p c}≤
      Real.exp ((S.card:ℝ)*(4*Periodic.partitionCost-coarseSourceScale*A)) := by
  have hi : Integrable (fun c => Real.exp (coarseSourceScale*(β*∑p∈S,plaquetteAction p c))) (coarseLaw n β) :=
    IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have h:=_root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf ((S.card:ℝ)*A) coarseSourceScale_pos.le hi
  have hsub : {c : CoarseConfig n | ∀p∈S,A≤β*plaquetteAction p c}⊆
      {c | (S.card:ℝ)*A≤β*∑p∈S,plaquetteAction p c} := by
    intro c hc
    have hh:=sum_le_sum (s:=S) (fun p hp => hc p hp)
    simpa only [sum_const,nsmul_eq_mul,←mul_sum,Set.mem_ofPred_eq] using hh
  apply (measureReal_mono (μ:=coarseLaw n β) hsub).trans
  apply h.trans
  unfold _root_.ProbabilityTheory.mgf
  have hs:=coarse_plaquette_set_source_le n hβ S
  simp_rw [mul_assoc coarseSourceScale β] at hs
  calc
    _ ≤ Real.exp (-coarseSourceScale*((S.card:ℝ)*A))*Real.exp ((S.card:ℝ)*(4*Periodic.partitionCost)) :=
      mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add];congr 1;ring

def backgroundThreshold (ρ : ℝ) : ℝ:=(4*Periodic.partitionCost+ρ)/coarseSourceScale

lemma backgroundThreshold_pos {ρ : ℝ} (hρ : 0<ρ) : 0<backgroundThreshold ρ := by
  unfold backgroundThreshold
  exact div_pos (add_pos (mul_pos (by norm_num) Periodic.partitionCost_pos) hρ) coarseSourceScale_pos

/-- Any desired per-witness decay is paid by an explicit thermal threshold,
chosen before the volume and coupling. -/
theorem coarse_bad_plaquettes_le_exp (ρ : ℝ) (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (Plaquette 4 n)) :
    (coarseLaw n β).real {c | ∀p∈S,backgroundThreshold ρ≤β*plaquetteAction p c}≤
      Real.exp (-ρ*(S.card:ℝ)) := by
  have h:=coarse_bad_plaquettes_le n hβ (backgroundThreshold ρ) S
  have he : 4*Periodic.partitionCost-coarseSourceScale*backgroundThreshold ρ= -ρ := by
    unfold backgroundThreshold
    field_simp [coarseSourceScale_pos.ne']
    ring
  rw [he] at h
  simpa only [mul_comm,mul_neg,neg_mul] using h

/-- Full-Wilson moments of the physical normalized plaquette, at every order. -/
theorem fine_plaquette_moment_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (p : Plaquette 4 (doubleIndex n)) (k : ℕ) :
    (∫U,(β*plaquetteAction p U)^k ∂fineLaw n β)≤
      (k.factorial:ℝ)*Real.exp Periodic.partitionCost/jointSourceScale^k := by
  let H : C(FineConfig n,ℝ) := ⟨fun U => β*plaquetteAction p U,by fun_prop⟩
  have hH (U : FineConfig n) : 0≤H U := by
    change 0≤β*plaquetteAction p U
    rw [plaquetteAction_apply]
    exact mul_nonneg hβ.le (potential_bounds _).1
  have hs : expectation volume (fineDensity n β) ⟨fun U => Real.exp (jointSourceScale*H U),by fun_prop⟩≤
      Real.exp Periodic.partitionCost := by
    rw [←integral_normalizedLaw volume _ (fineDensity_pos n β)]
    change (∫U,Real.exp (jointSourceScale*(β*plaquetteAction p U)) ∂fineLaw n β)≤_
    have h:=plaquette_set_source_le n hβ ({p} : Finset _)
    simpa only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,one_mul,mul_assoc] using h
  have h:=expectation_pow_le_of_exp volume (fineDensity n β) H (fineDensity_pos n β) hH jointSourceScale_pos hs k
  rw [←integral_normalizedLaw volume _ (fineDensity_pos n β)] at h
  exact h

/-- The four ordered physical tiles for each selected coarse plaquette. -/
def plaquetteTileSet {n : ℕ} (S : Finset (Plaquette 4 n)) : Finset (Plaquette 4 (doubleIndex n)) :=
  (S×ˢ(univ : Finset (Fin 2×Fin 2))).image (fun pi => blockPlaquetteTile pi.1 pi.2)

lemma card_plaquetteTileSet {n : ℕ} (S : Finset (Plaquette 4 n)) :
    (plaquetteTileSet S).card=4*S.card :=by
  rw [plaquetteTileSet,card_image_of_injective _ blockPlaquetteTile_injective,card_product]
  norm_num [mul_comm]

lemma sum_plaquetteTileSet {n : ℕ} (S : Finset (Plaquette 4 n)) (U : FineConfig n) :
    (∑p∈S,∑i : Fin 2×Fin 2,plaquetteAction (blockPlaquetteTile p i) U)=
      ∑q∈plaquetteTileSet S,plaquetteAction q U :=by
  rw [plaquetteTileSet,sum_image (fun a _ b _ h=>blockPlaquetteTile_injective h),sum_product]

lemma sum_plaquetteAction_blockField_le (n : ℕ) (S : Finset (Plaquette 4 n)) (U : FineConfig n) :
    (∑p∈S,plaquetteAction p (blockField U))≤4*∑q∈plaquetteTileSet S,plaquetteAction q U :=by
  have h:=sum_le_sum (s:=S) (fun p _=>plaquetteAction_blockField_le n U p)
  simpa only [←mul_sum,sum_plaquetteTileSet] using h

/-- Exact finite support and ordered action comparison across two real blocks. -/
lemma sum_plaquetteAction_twoBlocks_le (n : ℕ) (S : Finset (Plaquette 4 n))
    (U : FineConfig (doubleIndex n)) :
    (∑p∈S,plaquetteAction p (blockField (blockField U)))≤
      16*∑q∈plaquetteTileSet (plaquetteTileSet S),plaquetteAction q U :=by
  have h1:=sum_plaquetteAction_blockField_le n S (blockField U)
  have h0:=sum_plaquetteAction_blockField_le (doubleIndex n) (plaquetteTileSet S) U
  linarith

/-- A bounded physical plaquette source after two blocks, on the original law. -/
theorem twoBlocks_plaquette_source_le (n : ℕ) {β : ℝ} (hβ : 0<β)
    (S : Finset (Plaquette 4 n)) :
    (∫U,Real.exp ((jointSourceScale/16)*β*(∑p∈S,plaquetteAction p (blockField (blockField U))))
      ∂fineLaw (doubleIndex n) β)≤Real.exp ((S.card:ℝ)*(16*Periodic.partitionCost)) :=by
  let T:=plaquetteTileSet (plaquetteTileSet S)
  have hcard : (T.card:ℝ)=16*S.card :=by
    dsimp only [T]
    rw [card_plaquetteTileSet,card_plaquetteTileSet]
    norm_num
    ring
  have hc1 : Continuous (blockField (d:=4) (n:=n) (E:=SU2)) :=
    (PairedLinks.blockMap (blockIndexEquiv 4 n)).continuous
  have hc0 : Continuous (blockField (d:=4) (n:=doubleIndex n) (E:=SU2)) :=
    (PairedLinks.blockMap (blockIndexEquiv 4 (doubleIndex n))).continuous
  have hl : Integrable (fun U : FineConfig (doubleIndex n)=>
      Real.exp ((jointSourceScale/16)*β*(∑p∈S,plaquetteAction p (blockField (blockField U)))))
      (fineLaw (doubleIndex n) β) :=IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hr : Integrable (fun U : FineConfig (doubleIndex n)=>
      Real.exp (jointSourceScale*β*(∑p∈T,plaquetteAction p U))) (fineLaw (doubleIndex n) β) :=
    IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have hm:=integral_mono hl hr (fun U=>Real.exp_le_exp.mpr (by
    have hh:=mul_le_mul_of_nonneg_left (sum_plaquetteAction_twoBlocks_le n S U)
      (show 0≤(jointSourceScale/16)*β by positivity [jointSourceScale_pos])
    dsimp only [T]
    nlinarith only [hh]))
  apply hm.trans ((plaquette_set_source_le (doubleIndex n) hβ T).trans_eq _)
  rw [hcard]
  congr 1
  ring


end Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.ScaleTwo.FullSource

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.ScaleTwo.TreeGauge
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge WilsonMaxwellBlock SU2WilsonBlockPilot SU2WilsonBlockIntegration

lemma plaquetteAction_referenceLift_le (n : ℕ) (c : CoarseConfig n)
    (p : Plaquette 4 (doubleIndex n)) :
    plaquetteAction p (referenceLift c)≤plaquetteAction (lowerSite p.1,p.2) c :=by
  rw [plaquetteAction_apply,holonomy_referenceLift]
  split_ifs
  · rw [plaquetteAction_apply]
  · rw [Periodic.potential_one,plaquetteAction_apply]
    exact (potential_bounds _).1

lemma plaquetteAction_twoReferenceLift_le (n : ℕ) (c : CoarseConfig n)
    (p : Plaquette 4 (doubleIndex (doubleIndex n))) :
    plaquetteAction p (referenceLift (referenceLift c))≤plaquetteAction (lowerSite (lowerSite p.1),p.2) c:=
  (plaquetteAction_referenceLift_le (doubleIndex n) (referenceLift c) p).trans
    (plaquetteAction_referenceLift_le n c (lowerSite p.1,p.2))
end Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly.ScaleTwo.TreeGauge

end
