import Mettapedia.QuantumTheory.YangMills.WilsonEliminationRoutes

/-!
# Local prediction under a change of scale

All errors are normalized by the partition function of the actual
state. Uniform contraction and preservation of expectation already
force contraction in weighted mean absolute value. This applies to
whole routes, even without pointwise assumptions on null sets.

For spatial localization use local approximations, for example by
resampling the exterior. The hypothesis only tests incoming local marks. The output
estimate includes the incoming approximation error and the loss in
passing to the next geometry.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.QuantumTheory.YangMills.WilsonEliminationRoutes
open WilsonBlockElimination
open Mettapedia.GSLT.Ultrainfinite

variable {a b c : State}

def meanAbs (a : State) (F : C(a.X, ℝ)) : ℝ := expectation a.μ a.W |F|

theorem expectation_constant (a : State) (t : ℝ) :
    expectation a.μ a.W (ContinuousMap.const a.X t) = t := by
  simpa only [mul_one, expectation_one _ _ a.positive] using
    expectation_const_mul a.μ a.W 1 t

/-- Apply the uniform contraction to the two signs after filling
the unused part of the pointwise bound. -/
theorem meanAbs_action_le (r : Route Step a b) (F : C(a.X, ℝ)) :
    meanAbs b (action r F) ≤ meanAbs a F := by
  let G := ContinuousMap.const a.X ‖F‖ - |F|
  have hg (x : a.X) : 0 ≤ G x := by
    exact sub_nonneg.mpr (by simpa only [Real.norm_eq_abs, ContinuousMap.abs_apply, ContinuousMap.const_apply] using F.norm_coe_le_norm x)
  have he (x : a.X) : G x + |F x| = ‖F‖ := sub_add_cancel _ _
  have aux (y : b.X) : |action r F y| ≤ ‖F‖ - action r G y := by
    have hu := action_contract r (G + F) ‖F‖ (fun x => by
      rw [ContinuousMap.add_apply]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (hg x), he])) y
    have hl := action_contract r (G - F) ‖F‖ (fun x => by
      rw [ContinuousMap.sub_apply]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hg x), he])) y
    rw [map_add, ContinuousMap.add_apply] at hu
    rw [map_sub, ContinuousMap.sub_apply] at hl
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hl).2], by linarith [(abs_le.mp hu).2]⟩
  apply (expectation_mono b.μ b.W |action r F|
      (ContinuousMap.const b.X ‖F‖ - action r G) b.positive aux).trans
  rw [expectation_sub, expectation_constant, expectation_action]
  unfold G meanAbs
  rw [expectation_sub, expectation_constant, sub_sub_cancel]

theorem meanAbs_sub_le (F G : C(a.X, ℝ)) :
    meanAbs a (F - G) ≤ meanAbs a F + meanAbs a G := by
  unfold meanAbs
  rw [← expectation_add]
  exact expectation_mono _ _ _ _ a.positive (fun x => abs_sub (F x) (G x))

/-- Two prefix covariances bound what can be lost
on an intervening segment. The first prefix uses its own true marginal. -/
theorem meanAbs_remainder_segment (r : Route Step a b) (s : Route Step b c)
    (F G : C(a.X, ℝ)) :
    meanAbs c (remainder s (action r F) (action r G)) ≤
      meanAbs c (remainder (r.append s) F G) + meanAbs b (remainder r F G) := by
  rw [remainder_append]
  simpa only [add_sub_cancel_left] using
    (meanAbs_sub_le (a := c)
      (action s (remainder r F G) + remainder s (action r F) (action r G))
      (action s (remainder r F G))).trans (add_le_add le_rfl (meanAbs_action_le s _))

/-- Locality refers to agreement of the configurations on the
chosen neighborhood. -/
def Reads (E : a.X → a.X → Prop) (F : C(a.X, ℝ)) : Prop :=
  ∀ x x', E x x' → F x = F x'

abbrev Windows (a : State) := ℕ → a.X → a.X → Prop

def UnitMark {a : State} (F : C(a.X, ℝ)) : Prop := ∀ x, |F x| ≤ 1

/-- A witness at every radius suffices. No minimizer of a best
approximation problem is required. -/
def Predictable (E : Windows a) (ξ : ℝ) (r : ℕ) (D : ℝ) (F : C(a.X, ℝ)) : Prop :=
  UnitMark F ∧ ∀ R : ℕ, r ≤ R → ∃ H : C(a.X, ℝ), UnitMark H ∧ Reads (E R) H ∧
    meanAbs a (F-H) ≤ D * Real.exp (-ξ * (R-r:ℝ))

variable {E E' E'' : Windows a} {ξ D D' : ℝ} {r : ℕ} {F G : C(a.X, ℝ)}

theorem exact_local (hF : UnitMark F) (h : ∀ R, r ≤ R → Reads (E R) F) :
    Predictable E ξ r 0 F := by
  refine ⟨hF, fun R hR => ⟨F, hF, h R hR, ?_⟩⟩
  simp [meanAbs]

theorem UnitMark.mul (hF : UnitMark F) (hG : UnitMark G) : UnitMark (F * G) := by
  intro x
  rw [ContinuousMap.mul_apply, abs_mul]
  exact mul_le_one₀ (hF x) (abs_nonneg _) (hG x)

theorem meanAbs_mul_sub {U V : C(a.X, ℝ)} (hF : UnitMark F) (hV : UnitMark V) :
    meanAbs a (F*G-U*V) ≤ meanAbs a (F-U) + meanAbs a (G-V) := by
  unfold meanAbs
  rw [← expectation_add]
  apply expectation_mono _ _ _ _ a.positive
  intro x
  simp only [ContinuousMap.abs_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
    ContinuousMap.add_apply]
  rw [show F x * G x - U x * V x = (F x - U x) * V x + F x * (G x - V x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hV x))
    (mul_le_of_le_one_left (abs_nonneg _) (hF x))

theorem Predictable.mul (hF : Predictable E ξ r D F) (hG : Predictable E' ξ r D' G)
    (hu : ∀ R x y, E'' R x y → E R x y ∧ E' R x y) :
    Predictable E'' ξ r (D+D') (F*G) := by
  refine ⟨hF.1.mul hG.1, fun R hR => ?_⟩
  obtain ⟨U,hu₁,hu₂,hu₃⟩ := hF.2 R hR
  obtain ⟨V,hv₁,hv₂,hv₃⟩ := hG.2 R hR
  refine ⟨U*V,hu₁.mul hv₁,?_,?_⟩
  · intro x y he
    rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, hu₂ x y (hu R x y he).1,
      hv₂ x y (hu R x y he).2]
  · rw [add_mul]
    exact (meanAbs_mul_sub hF.1 hv₁).trans (add_le_add hu₃ hv₃)

theorem prediction_decay {K P s : ℝ} (hK : 0 ≤ K) (hξ : 0 < ξ) (hs : 16*ξ ≤ s)
    (hr : K * (1+2/ξ)^4 * Real.exp (s*P) ≤ Real.exp (ξ*r)) (R : ℕ) (hR : r ≤ R) :
    K * (1+R:ℝ)^4 * Real.exp (-s*(R/4-P)) ≤ Real.exp (-ξ*R) := by
  have hp : (1+R:ℝ) ≤ (1+2/ξ) * Real.exp (ξ*R/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    have hh : (2/ξ) * (ξ*R/2) = R := by field_simp
    rw [add_mul, one_mul, mul_add, hh]
    linarith [show (0:ℝ) ≤ ξ*R/2 by positivity, show 0 ≤ 2/ξ by positivity]
  calc
    _ ≤ K * ((1+2/ξ) * Real.exp (ξ*R/2))^4 * Real.exp (-s*(R/4-P)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 4) hK)
        (Real.exp_pos _).le
    _ = K * (1+2/ξ)^4 * Real.exp (s*P) * Real.exp (2*ξ*R - s*R/4) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc K, mul_assoc (K * (1+2/ξ)^4), ← Real.exp_add,
        mul_assoc (K * (1+2/ξ)^4), ← Real.exp_add]
      congr 2
      push_cast
      ring
    _ ≤ Real.exp (ξ*r) * Real.exp (2*ξ*R - s*R/4) :=
      mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) R),
        mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ R by exact_mod_cast hR) hξ.le]

variable {L : Windows b}

/-- Only local input tests enter this comparison. The witness may be a
conditional expectation on the smaller output window. -/
def ExteriorBound (u : Route Step a b) (E : Windows a) (L : Windows b)
    (r : ℕ) (loss : ℕ → ℝ) : Prop :=
  ∀ R, r ≤ R → ∀ H, UnitMark H → Reads (E (2*R)) H →
    ∃ G : C(b.X,ℝ), UnitMark G ∧ Reads (L R) G ∧ meanAbs b (action u H - G) ≤ loss R

theorem Predictable.transport (u : Route Step a b) (hF : Predictable E ξ r D F)
    (hξ : 0 ≤ ξ) (hD : 0 ≤ D) {N : ℝ} {loss : ℕ → ℝ}
    (hu : ExteriorBound u E L r loss)
    (h : ∀ R, r ≤ R → loss R ≤ N * Real.exp (-ξ*R)) :
    Predictable L ξ r (Real.exp (-ξ*r) * (D+N)) (action u F) := by
  refine ⟨action_contract u F 1 hF.1, fun R hR => ?_⟩
  obtain ⟨H,hH,hE,hD'⟩ := hF.2 (2*R) (by omega)
  obtain ⟨G,hG,hl,hcost⟩ := hu R hR H hH hE
  refine ⟨G,hG,hl,?_⟩
  have h₁ := (meanAbs_action_le u _).trans hD'
  rw [map_sub] at h₁
  have h₂ : meanAbs b (G - action u H) ≤ N * Real.exp (-ξ*R) := by
    unfold meanAbs
    rw [abs_sub_comm]
    exact hcost.trans (h R hR)
  have he := (meanAbs_sub_le (a := b) (action u F - action u H) (G - action u H)).trans
    (add_le_add h₁ h₂)
  rw [sub_sub_sub_cancel_right] at he
  apply he.trans
  rw [mul_right_comm, ← Real.exp_add, mul_comm _ (D+N),
    show -ξ*r + -ξ*(R-r:ℝ) = -ξ*R by ring, add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD) le_rfl
  push_cast
  linarith [mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ R by exact_mod_cast hR) hξ]

theorem Predictable.increase (hF : Predictable E ξ r D F) (h : D ≤ D') :
    Predictable E ξ r D' F := by
  refine ⟨hF.1,fun R hR => ?_⟩
  obtain ⟨H,h₁,h₂,h₃⟩ := hF.2 R hR
  exact ⟨H,h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)⟩

/-- Sufficient radius for the invariant prediction bound. The factor
of fourth degree allows for all input sites in a four-dimensional box. -/
theorem Predictable.invariant (u : Route Step a b)
    {K P s N : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N) (hξ : 0 < ξ) (hs : 16*ξ ≤ s)
    (hr : K * (1+2/ξ)^4 * Real.exp (s*P) ≤ Real.exp (ξ*r))
    (hq : Real.exp (-ξ*r) ≤ 1/2)
    (hF : Predictable E ξ r (2*N*Real.exp (-ξ*r)) F)
    (hu : ExteriorBound u E L r
      (fun R => N * (K * (1+R:ℝ)^4 * Real.exp (-s*(R/4-P))))) :
    Predictable L ξ r (2*N*Real.exp (-ξ*r)) (action u F) := by
  apply (hF.transport u hξ.le (by positivity) hu
    (N := N) (fun R hR => mul_le_mul_of_nonneg_left
      (prediction_decay hK hξ hs hr R hR) hN)).increase
  rw [mul_comm (2 * N) (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le

theorem meanAbs_remainder_replace (u : Route Step a b)
    {H J : C(a.X, ℝ)} (hF : UnitMark F) (hJ : UnitMark J) :
    meanAbs b (remainder u F G) ≤ meanAbs b (remainder u H J) +
        2 * (meanAbs a (F-H) + meanAbs a (G-J)) := by
  have ht := (meanAbs_action_le u _).trans
    (meanAbs_mul_sub (G := G) (U := H) hF hJ)
  rw [map_sub] at ht
  have h₁ := meanAbs_action_le u (F-H)
  have h₂ := meanAbs_action_le u (G-J)
  rw [map_sub] at h₁ h₂
  have hp := (meanAbs_mul_sub (a := b) (G := action u G) (U := action u H)
    (action_contract u F 1 hF) (action_contract u J 1 hJ)).trans
    (add_le_add h₁ h₂)
  let d := action u F * action u G - action u H * action u J
  have he : remainder u F G =
      remainder u H J - (d - (action u (F*G) - action u (H*J))) := by
    unfold remainder d
    abel
  rw [he, two_mul]
  exact (meanAbs_sub_le _ _).trans (add_le_add le_rfl
    ((meanAbs_sub_le _ _).trans (add_le_add hp ht)))

end Mettapedia.QuantumTheory.YangMills.WilsonEliminationRoutes
