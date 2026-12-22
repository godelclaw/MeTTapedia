import Mettapedia.QuantumTheory.YangMills.SU2CenteredEvolution
import Mettapedia.QuantumTheory.YangMills.WilsonPlaquetteEnvelope

/-!
# Optimized curvature tests under generated Wilson measures

Both sides use the incoming law with its actual normalization. The
optimization at each input is over unit quaternions on the retained
links. Only the links traversed by the tested collection need to enter
the comparison price.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical (kernelCorrection)
open SU2WilsonSourceEnvelope
open WilsonBlockElimination
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

namespace Block

variable {X Y J : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
  (B : Block X Y) {s : ℝ}

def forward (s : ℝ) (F : C(Field X SU2,ℝ)) : C(Field Y SU2,ℝ) :=
  marginal volume ((B.density s * lift F).comp ⟨Prod.swap, continuous_swap⟩)

theorem expected_output (s : ℝ) (W : C(Field Y SU2,ℝ)) (F : C(Field X SU2,ℝ)) :
    expectation volume (B.output s W) F = expectation volume W (B.forward s F) := by
  let D := WilsonKernelTransport.joint volume (B.kernel s) W
  let A := D * lift (I := Field Y SU2) F
  unfold expectation
  rw [B.partition]
  congr 1
  change (∫ V, (marginal volume D * F) V) = _
  rw [← marginal_mul_lift,integral_marginal,integral_prod_symm _
    (integrable_continuous_fun _ A.continuous)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change (∫ V, W U * B.density s (V,U) * F V) = W U * ∫ V, B.density s (V,U) * F V
  simp_rw [mul_assoc,integral_const_mul]

def payoff (s α γ : ℝ) (S : Finset (X × Axis)) (F : C(Field X SU2,ℝ)) :
    C(Field Y SU2 × Field X SU2,ℝ) :=
  ⟨fun p => Real.exp (s * (α * F p.2 - γ * price (B.center p.1) S p.2)), by
    unfold price pairing center
    fun_prop⟩

def envelope (s α γ : ℝ) (S : Finset (X × Axis)) (F : C(Field X SU2,ℝ)) :
    C(Field Y SU2,ℝ) :=
  ⟨fun U => ‖(B.payoff s α γ S F).curry U‖, (B.payoff s α γ S F).curry.continuous.norm⟩

def exponential (s : ℝ) (F : C(Field X SU2,ℝ)) : C(Field X SU2,ℝ) :=
  ⟨fun V => Real.exp (s * F V),by fun_prop⟩

theorem upper_envelope (hs : 0 ≤ s) (S : Finset (X × Axis)) (F : C(Field X SU2,ℝ))
    {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) (U : Field Y SU2) :
    B.forward s (exponential s F) U ≤
      Real.exp (-(#S * (3/2 * Real.log a))) * B.envelope s 1 (1-a) S F U := by
  let f (V : Field X SU2) := F V - (1-a)*price (B.center U) S V
  have hc : Continuous f := by unfold f price pairing; fun_prop
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have h := upper hs (B.center U) S ha hu F.continuous (A := f w) (fun V => hw (Set.mem_univ V))
  refine h.trans ?_
  have hq := ((B.payoff s 1 (1-a) S F).curry U).norm_coe_le_norm w
  change ‖Real.exp (s * (1 * F w - (1-a) * price (B.center U) S w))‖ ≤
    B.envelope s 1 (1-a) S F U at hq
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul] at hq
  rw [sub_eq_neg_add,Real.exp_add]
  exact mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le

def probe (P : Finset J) (e : J → Fin 4 → X × Axis) (c : J → ℝ) : C(Field X SU2,ℝ) :=
  ⟨tested P e c,continuous_tested ..⟩

theorem lower_envelope (hs : 0 ≤ s) (P : Finset J) (e : J → Fin 4 → X × Axis) (c : J → ℝ)
    (he : ∀ p ∈ P, Function.Injective (e p)) (hc : ∀ p ∈ P, 0 ≤ c p)
    (S : Finset (X × Axis)) (hS : ∀ p ∈ P, ∀ i, e p i ∈ S)
    {a : ℝ} (ha : 0 < a) (U : Field Y SU2) :
    B.envelope s (1-a) 1 S (probe P e c) U ≤
      Real.exp (#S * kernelCorrection (6/a)) * B.forward s (exponential s (probe P e c)) U := by
  have hn : 0 ≤ B.forward s (exponential s (probe P e c)) U := by
    change 0 ≤ ∫ V, B.density s (V,U) * (exponential s (probe P e c) V)
    exact integral_nonneg fun V => mul_nonneg (B.density_pos ..).le (Real.exp_pos _).le
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos _).le hn)).mpr
  intro w
  change ‖Real.exp (s * ((1-a)*tested P e c w - 1 * price (B.center U) S w))‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul,
    mul_comm (Real.exp _),← div_le_iff₀ (Real.exp_pos _),
    ← Real.exp_sub]
  exact active_lower hs (B.center U) P e c he hc S hS ha w

theorem compare_moments (hs : 0 ≤ s) (P : Finset J) (e : J → Fin 4 → X × Axis) (c : J → ℝ)
    (he : ∀ p ∈ P, Function.Injective (e p)) (hc : ∀ p ∈ P, 0 ≤ c p)
    (S : Finset (X × Axis)) (hS : ∀ p ∈ P, ∀ i, e p i ∈ S)
    {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) (W : C(Field Y SU2,ℝ)) (hw : ∀ U, 0 < W U) :
    let F := probe P e c
    let I := expectation volume (B.output s W) (exponential s F)
    expectation volume W (B.envelope s (1-a) 1 S F) ≤
      Real.exp (#S * kernelCorrection (6/a)) * I ∧
    I ≤ Real.exp (-(#S * (3/2 * Real.log a))) *
      expectation volume W (B.envelope s 1 (1-a) S F) := by
  dsimp only
  rw [expected_output]
  constructor
  · rw [← expectation_const_mul]
    exact expectation_mono _ _ _ _ hw (B.lower_envelope hs P e c he hc S hS ha)
  · rw [← expectation_const_mul]
    exact expectation_mono _ _ _ _ hw (B.upper_envelope hs S _ ha hu)

end Block

open Block

/-- The preceding schedule and the incoming coupling are arbitrary.
The law on each side has its full Wilson partition function. -/
theorem generated_envelopes {n : Axis → ℕ} [∀ i, NeZero (n i)]
    (β : ℝ) (r : Schedule) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) {J : Type} (P : Finset J)
    (e : J → Fin 4 → Box n × Axis) (c : J → ℝ)
    (he : ∀ p ∈ P, Function.Injective (e p)) (hc : ∀ p ∈ P, 0 ≤ c p)
    (S : Finset (Box n × Axis)) (hS : ∀ p ∈ P, ∀ i, e p i ∈ S)
    {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    let B := rectangle k n
    let F := probe P e c
    let W := evolve β (dilate k n) r
    let I := expectation volume (evolve β n ((k,s)::r)) (exponential s F)
    expectation volume W (B.envelope s (1-a) 1 S F) ≤
      Real.exp (#S * kernelCorrection (6/a)) * I ∧
    I ≤ Real.exp (-(#S * (3/2 * Real.log a))) *
      expectation volume W (B.envelope s 1 (1-a) S F) :=
  (rectangle k n).compare_moments hs P e c he hc S hS ha hu _ (evolve_pos β (dilate k n) r)

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock
