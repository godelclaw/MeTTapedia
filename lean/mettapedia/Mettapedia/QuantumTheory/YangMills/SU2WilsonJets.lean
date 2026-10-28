import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates

/-!
# Quaternion jet envelopes for ordered Wilson products

Multiplication adds the polynomial jet rates. Inversion is represented by
quaternion conjugation, which preserves the rate. The base point is
explicit, so the same calculus applies to left rotations and to rooted
conditional coordinates.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonJets
open SU2WilsonCoordinates SU2WilsonBlockPilot
local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

def JetBoundAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℍ) (x : E) (L : ℝ) : Prop :=
  ContDiff ℝ ω f ∧ ∀ k : ℕ, ‖iteratedFDeriv ℝ k f x‖ ≤ L^k

lemma jet_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℍ} {x : E} {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf : JetBoundAt f x L) (hg : JetBoundAt g x M) :
    JetBoundAt (fun A => f A*g A) x (L+M) := by
  refine ⟨hf.1.mul hg.1,fun k => ?_⟩
  simpa only [mul_one,one_mul] using norm_iteratedFDeriv_mul_envelope hf.1 hg.1 hL hM
    zero_le_one zero_le_one x (by simpa only [mul_one] using hf.2)
      (by simpa only [mul_one] using hg.2) k

lemma jet_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (U : SU2) : JetBoundAt (fun _ : E => quaternion U) x 0 := by
  refine ⟨contDiff_const,fun k => ?_⟩
  cases k with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

lemma jet_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℍ} {x : E} {L : ℝ} (hf : JetBoundAt f x L) :
    JetBoundAt (fun A => star (f A)) x L := by
  refine ⟨(starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp hf.1,fun k => ?_⟩
  let T : ℍ →L[ℝ] ℍ := (starL' ℝ).toContinuousLinearMap
  have hT : ‖T‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    simp [T]
  have hh := T.norm_iteratedFDeriv_comp_left (x := x) hf.1.contDiffAt (by simp : (k:ℕ∞ω) ≤ ω)
  exact hh.trans ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans ((one_mul _).le.trans (hf.2 k)))

lemma jet_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} :
    JetBoundAt (fun _ : E => (1:ℍ)) x 0 := by
  refine ⟨contDiff_const,fun k => ?_⟩
  cases k with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

lemma norm_star_response {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℍ} {x : E} (hf : ContDiff ℝ ω f) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A => star (f A)) x‖ ≤ ‖iteratedFDeriv ℝ k f x‖ := by
  let T : ℍ →L[ℝ] ℍ := (starL' ℝ).toContinuousLinearMap
  have hT : ‖T‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    simp [T]
  have hh := T.norm_iteratedFDeriv_comp_left (x := x) hf.contDiffAt (by simp : (k:ℕ∞ω) ≤ ω)
  exact hh.trans ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans_eq (one_mul _))

/-- The real quaternion pairing retains the same polynomial jet rates. -/
lemma norm_inner_jet_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℍ} (hf : ContDiff ℝ ω f) (hg : ContDiff ℝ ω g)
    {a b C D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (x : E) (hfb : ∀ i,‖iteratedFDeriv ℝ i f x‖ ≤ a^i*C)
    (hgb : ∀ i,‖iteratedFDeriv ℝ i g x‖ ≤ b^i*D) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun A => ⟪f A,g A⟫_ℝ) x‖ ≤ (a+b)^k*(C*D) := by
  have hgs : ContDiff ℝ ω (fun A => star (g A)) := (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp hg
  have hm := norm_iteratedFDeriv_mul_envelope hf hgs ha hb hC hD x hfb
    (fun i => (norm_star_response hg i).trans (hgb i)) k
  have hre := realCLM.norm_iteratedFDeriv_comp_left (x := x) (hf.mul hgs).contDiffAt (by simp : (k:ℕ∞ω) ≤ ω)
  change ‖iteratedFDeriv ℝ k (realCLM ∘ (fun A => f A*star (g A))) x‖ ≤ _
  exact hre.trans ((mul_le_mul_of_nonneg_right norm_realCLM_le (norm_nonneg _)).trans
    (by simpa only [one_mul] using hm))

end Mettapedia.QuantumTheory.YangMills.SU2WilsonJets
