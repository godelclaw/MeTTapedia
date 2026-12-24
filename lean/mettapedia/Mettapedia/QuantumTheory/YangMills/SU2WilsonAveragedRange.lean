import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedOddRows

/-!
# Image of the sixteen-path mean

Every assignment of quaternions in the closed unit ball to the coarse
links is realized simultaneously by a fine field. All within-cell
links can be kept at identity. In particular every output link can
have Haar law simultaneously, at every kernel precision.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRange

open SU2WilsonBlockPilot (SU2)
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge MaxwellAveragedBlock
open SU2WilsonAveragedPaths SU2WilsonCoordinates SU2WilsonAveragedOddRows
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel

private theorem realize {x : ℍ} (hx : ‖x‖ = 1) : ∃ a : SU2, quaternion a = x :=
  ⟨sphereHomeomorph.symm ⟨x, by simp [hx]⟩,
    congrArg Subtype.val (sphereHomeomorph.apply_symm_apply _)⟩

/-- Two unit quaternions suffice, including at the origin. -/
theorem midpoint (q : ℍ) (hq : ‖q‖ ≤ 1) :
    ∃ a b : SU2, quaternion a + quaternion b = q + q := by
  obtain ⟨d,hd,he⟩ : ∃ d : ℍ, ‖d‖ = 1 ∧ ‖q‖ • d = q := by
    by_cases hz : q = 0
    · exact ⟨1, norm_one, by simp [hz]⟩
    have hu := norm_ne_zero_iff.mpr hz
    refine ⟨‖q‖⁻¹ • q, ?_, smul_inv_smul₀ hu _⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg q), inv_mul_cancel₀ hu]
  let r := Real.sqrt (1 - ‖q‖^2)
  have hr : r ^ 2 = 1 - ‖q‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg q])
  let z (x : ℝ) : ℍ := ⟨‖q‖,x,0,0⟩
  have hn (x : ℝ) (hx : x^2 = r^2) : ‖d * z x‖ = 1 := by
    rw [norm_mul, hd, one_mul]
    have hs : Quaternion.normSq (z x) = 1 := by
      rw [Quaternion.normSq_def']
      simp only [z]
      linarith
    rw [Quaternion.normSq_eq_norm_mul_self] at hs
    nlinarith [norm_nonneg (z x)]
  obtain ⟨a,ha⟩ := realize (hn r rfl)
  obtain ⟨b,hb⟩ := realize (hn (-r) (by ring))
  have hz : z r + z (-r) = ‖q‖ • (1 : ℍ) + ‖q‖ • (1 : ℍ) := by
    ext <;> simp [z]
  exact ⟨a,b,by rw [ha,hb,← mul_add,hz,mul_add,mul_smul_comm,mul_one,he]⟩

variable {n : ℕ}

private def pairs (μ : Fin 4) : CrossingOffset μ ≃ Fin 4 × Bool :=
  Fintype.equivOfCardEq (by rw [card_crossingOffset]; simp)

private def install (a b : Link 4 n → SU2) : Field (doubleIndex n) :=
  Function.extend (fun z : (l : Link 4 n) × CrossingOffset l.2 ↦ crossingLink z.1 z.2)
    (fun z ↦ if (pairs z.1.2 z.2).2 then a z.1 else b z.1) (fun _ ↦ 1)

private theorem installed (a b : Link 4 n → SU2) (l : Link 4 n) (ε : CrossingOffset l.2) :
    install a b (crossingLink l ε) = if (pairs l.2 ε).2 then a l else b l :=
  (crossingLink_injective n).extend_apply
    (fun z ↦ if (pairs z.1.2 z.2).2 then a z.1 else b z.1) (fun _ ↦ 1) ⟨l, ε⟩

private theorem internal (a b : Link 4 n → SU2) (e : Link 4 (doubleIndex n))
    (h : WilsonMaxwellBlock.parity e.1 e.2 = 0) : install a b e = 1 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨⟨l,ε⟩, rfl⟩
  have he := congrArg Fin.val h
  simp only [crossingLink, WilsonMaxwellBlock.parity, val_cellPoint, ε.property,
    Fin.val_mk, Fin.val_zero, Fin.val_one] at he
  omega

private theorem within (a b : Link 4 n → SU2) (l : Link 4 n) (ε : CrossingOffset l.2) :
    install a b (withinLink l ε) = 1 := by
  apply internal
  apply Fin.ext
  simp only [withinLink, withinOffset, WilsonMaxwellBlock.parity, val_cellPoint,
    Function.update_self, Fin.val_mk, Fin.val_zero]
  omega

private theorem rooted (a b : Link 4 n → SU2) : gaugeFix (install a b) = install a b := by
  have hg := coordinateGauge_eq_one (install a b) (fun e he ↦ internal _ _ _ he.1)
  rw [gaugeFix, hg]
  funext l
  simp [WilsonDyadicGeometry.gaugeAct]


private theorem mean_install (a b : Link 4 n → SU2) (l : Link 4 n) :
    mean (install a b) l = (1/2 : ℝ) • (quaternion (a l) + quaternion (b l)) := by
  rw [rooted_mean_eq_crossing_sum _ (rooted a b)]
  simp only [within, installed, quaternion_one, one_mul, mul_one]
  rw [← (pairs l.2).symm.sum_comp (fun ε : CrossingOffset l.2 ↦
    quaternion (if (pairs l.2 ε).2 then a l else b l) +
    quaternion (if (pairs l.2 ε).2 then a l else b l))]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Equiv.apply_symm_apply,
    Bool.false_eq_true, ite_false, ite_true, sum_const, card_univ, Fintype.card_fin]
  module

/-- All link means are attainable in a single rooted configuration. -/
theorem realize_means (q : Link 4 n → ℍ) (h : ∀ l, ‖q l‖ ≤ 1) :
    ∃ U : Field (doubleIndex n), gaugeFix U = U ∧ mean U = q := by
  choose a b hab using fun l ↦ midpoint (q l) (h l)
  refine ⟨install a b, rooted _ _, ?_⟩
  funext l
  rw [mean_install, hab]
  module

theorem range_mean (n : ℕ) :
    Set.range (fun U : Field (doubleIndex n) ↦ mean U) =
      {q : Link 4 n → ℍ | ∀ l, ‖q l‖ ≤ 1} := by
  ext q
  constructor
  · rintro ⟨U, rfl⟩
    exact norm_mean_le U
  · intro h
    obtain ⟨U, _, hu⟩ := realize_means q h
    exact ⟨U,hu⟩

/-- At these fine fields the full conditional output is product Haar,
even when the precision is arbitrarily large. -/
theorem haar_output (n : ℕ) :
    ∃ U : Field (doubleIndex n), ∀ s : ℝ, ∀ V, density n s (V,U) = 1 := by
  obtain ⟨U, _, hu⟩ := realize_means (n := n) (fun _ ↦ 0) (by simp)
  exact ⟨U, fun s V ↦ by simp [density, hu]⟩

open MeasureTheory

/-- Uniform conditional bounds, even almost everywhere under a full-support
incoming law, must hold on the entire product family of link tilts. -/
theorem conditional_bound_iff (μ : Measure (Field (doubleIndex n))) [μ.IsOpenPosMeasure]
    (s : ℝ) (H : C(Field n, ℝ)) (c : ℝ) :
    (∀ᵐ U ∂μ, (∫ V, density n s (V,U) * H V) ≤ c) ↔
      ∀ q : Link 4 n → ℍ, (∀ l, ‖q l‖ ≤ 1) →
        (∫ V : Field n, (∏ l, rho s (q l) (V l)) * H V) ≤ c := by
  constructor
  · intro h q hq
    let W : C(Field (doubleIndex n) × Field n, ℝ) :=
      ⟨fun p ↦ density n s (p.2,p.1) * H p.2, by fun_prop⟩
    let g := WilsonBlockElimination.marginal volume W
    have hc : IsClosed {U | g U ≤ c} := isClosed_le g.continuous continuous_const
    have hd : Dense {U | g U ≤ c} := Measure.dense_of_ae h
    obtain ⟨U, _, hu⟩ := realize_means q hq
    have hU : g U ≤ c := hc.closure_subset (hd U)
    change (∫ V : Field n, (∏ l, rho s (mean U l) (V l)) * H V) ≤ c at hU
    rwa [hu] at hU
  · intro h
    exact ae_of_all μ fun U ↦ h (mean U) (norm_mean_le U)

theorem haar_bound (μ : Measure (Field (doubleIndex n))) [μ.IsOpenPosMeasure]
    (s : ℝ) (H : C(Field n, ℝ)) (c : ℝ)
    (h : ∀ᵐ U ∂μ, (∫ V, density n s (V,U) * H V) ≤ c) :
    (∫ V, H V) ≤ c := by
  simpa using (conditional_bound_iff μ s H c).mp h (fun _ ↦ 0) (by simp)

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRange
