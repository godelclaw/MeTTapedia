import MettapediaNS.CIVLocalMeanSwirlEquation

/-!
# Local finite-prefix swirl comparison on the physical half-disk

The axis and outer sphere are separate boundary pieces. Spatial
regularity is local at interior points. An exponential factor removes
a known lower bound for the reaction coefficient; it leaves no factor
in the resulting comparison with the supplied time barrier.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMeanSwirlComparison

open Set Filter Function
open CIVCirculation CIVCirculationComparison CIVMeanSwirlEquation
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open scoped Topology ContDiff

def halfDisk (R : ℝ) : Set Plane := {x | 0 ≤ x.1 ∧ x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2}

def innerHalfDisk (R : ℝ) : Set Plane := {x | 0 < x.1 ∧ x.1 ^ 2 + x.2 ^ 2 < R ^ 2}

theorem halfDisk_isCompact {R : ℝ} (hR : 0 ≤ R) : IsCompact (halfDisk R) := by
  have hc : IsClosed (halfDisk R) :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc
  intro x hx
  change x ∈ Icc (-R) R ×ˢ Icc (-R) R
  change 0 ≤ x.1 ∧ x.1 ^ 2 + x.2 ^ 2 ≤ R ^ 2 at hx
  constructor <;> constructor <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

theorem innerHalfDisk_isOpen (R : ℝ) : IsOpen (innerHalfDisk R) := by
  have ha : IsOpen {x : Plane | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have hb : IsOpen {x : Plane | x.1 ^ 2 + x.2 ^ 2 < R ^ 2} :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  exact ha.inter hb

theorem innerHalfDisk_subset (R : ℝ) : innerHalfDisk R ⊆ halfDisk R :=
  fun _ hx => ⟨hx.1.le, hx.2.le⟩

/-- The entire parabolic side boundary is the physical axis or the
outer circle, without enlarging it to rectangular faces. -/
theorem halfDisk_boundary {R : ℝ} {x : Plane} (hx : x ∈ halfDisk R)
    (hn : x ∉ innerHalfDisk R) : x.1 = 0 ∨ x.1 ^ 2 + x.2 ^ 2 = R ^ 2 := by
  by_cases h0 : x.1 = 0
  · exact Or.inl h0
  · right
    have hp : 0 < x.1 := lt_of_le_of_ne hx.1 (Ne.symm h0)
    have he : ¬x.1 ^ 2 + x.2 ^ 2 < R ^ 2 := fun h => hn ⟨hp, h⟩
    exact le_antisymm hx.2 (le_of_not_gt he)

private theorem operator_time_mul_at {J : Profile} {A : ℝ → ℝ}
    (δ : ℝ) (V W : Profile) (t : ℝ) (x : Plane)
    (hJ : ContDiffAt ℝ 2 (fun y => J (t, y)) x)
    (hJt : DifferentiableAt ℝ (fun s => J (s, x)) t) (hA : DifferentiableAt ℝ A t) :
    operator δ V W (fun q => A q.1 * J q) t x =
      A t * operator δ V W J t x + deriv A t * J (t, x) := by
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z => J (t, z)) y :=
    (hJ.eventually (by simp)).mono (fun y hy => hy.differentiableAt (by norm_num))
  have he (v : Plane) : (fun y => fderiv ℝ (fun z => A t * J (t, z)) y v)
      =ᶠ[𝓝 x] (fun y => A t * fderiv ℝ (fun z => J (t, z)) y v) := by
    filter_upwards [hd] with y hy
    rw [(hy.hasFDerivAt.const_mul (A t)).fderiv]
    simp
  have hD (v : Plane) : DifferentiableAt ℝ (fun y => fderiv ℝ (fun z => J (t, z)) y v) x :=
    ((hJ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  unfold operator
  dsimp only
  rw [deriv_fun_mul hA hJt,
    ((hJ.differentiableAt (by norm_num)).hasFDerivAt.const_mul (A t)).fderiv,
    (he (1, 0)).fderiv_eq, (he (0, 1)).fderiv_eq,
    ((hD (1, 0)).hasFDerivAt.const_mul (A t)).fderiv,
    ((hD (0, 1)).hasFDerivAt.const_mul (A t)).fderiv]
  simp
  ring

/-- Comparison of one signed swirl with a time-only supersolution.
The exponential weight depends on the finite prefix, not on any future
solution norm, and cancels from the conclusion. -/
theorem le_time_barrier {S V W : Profile} {y : ℝ → ℝ} (δ κ a b R : ℝ)
    (hR : 0 ≤ R) (hc : ContinuousOn S (Icc a b ×ˢ halfDisk R))
    (hyc : ContinuousOn y (Icc a b))
    (hi : ∀ x ∈ halfDisk R, S (a, x) ≤ y a)
    (hb : ∀ t ∈ Icc a b, ∀ x ∈ halfDisk R, x ∉ innerHalfDisk R → S (t, x) ≤ y t)
    (hr : ∀ t ∈ Ioc a b, ∀ x ∈ innerHalfDisk R,
      ContDiffAt ℝ 2 (fun z => S (t, z)) x ∧ DifferentiableAt ℝ (fun s => S (s, x)) t)
    (hyt : ∀ t ∈ Ioc a b, DifferentiableAt ℝ y t)
    (hcoef : ∀ t ∈ Ioc a b, ∀ x ∈ innerHalfDisk R,
      0 ≤ V (t, x) / x.1 + 1 / x.1 ^ 2 + κ)
    (hop : ∀ t ∈ Ioc a b, ∀ x ∈ innerHalfDisk R,
      swirlOperator δ V W S t x ≤ deriv y t + (V (t, x) / x.1 + 1 / x.1 ^ 2) * y t) :
    ∀ t ∈ Icc a b, ∀ x ∈ halfDisk R, S (t, x) ≤ y t := by
  let A : ℝ → ℝ := fun t => Real.exp (-κ * (t - a))
  let J : Profile := fun q => S q - y q.1
  let w : Profile := fun q => A q.1 * J q
  have hAc : Continuous A := by dsimp [A]; fun_prop
  have hAp (t : ℝ) : 0 < A t := Real.exp_pos _
  have hAd (t : ℝ) : HasDerivAt A (-κ * A t) t := by
    simpa [A, mul_comm] using ((((hasDerivAt_id t).sub_const a).const_mul (-κ)).exp)
  have hyct : ContinuousOn (fun q : ProfilePoint => y q.1) (Icc a b ×ˢ halfDisk R) :=
    hyc.comp continuous_fst.continuousOn (fun q hq => hq.1)
  have hwc : ContinuousOn w (Icc a b ×ˢ halfDisk R) :=
    (hAc.comp continuous_fst).continuousOn.mul (hc.sub hyct)
  have hcmp := nonpos_of_operator_nonpos_on_positive (w := w)
    (V := fun q => V q - 2 / q.2.1) (W := W) δ a b
    (halfDisk_isCompact hR) (innerHalfDisk_isOpen R) (innerHalfDisk_subset R) hwc
    (fun x hx => mul_nonpos_of_nonneg_of_nonpos (hAp a).le (sub_nonpos.mpr (hi x hx)))
    (fun t ht x hx hn => mul_nonpos_of_nonneg_of_nonpos (hAp t).le
      (sub_nonpos.mpr (hb t ht x hx hn)))
    (fun t ht x hx => by
      constructor
      · change ContDiffAt ℝ 2 (fun z : Plane => A t * (S (t, z) - y t)) x
        exact contDiffAt_const.mul ((hr t ht x hx).1.sub contDiffAt_const)
      · change DifferentiableAt ℝ (fun s => A s * (S (s, x) - y s)) t
        exact (hAd t).differentiableAt.mul ((hr t ht x hx).2.sub (hyt t ht))) ?_
  · intro t ht x hx
    have hh := hcmp t ht x hx
    change A t * (S (t, x) - y t) ≤ 0 at hh
    have hle : S (t, x) - y t ≤ 0 := by nlinarith [hAp t]
    exact sub_nonpos.mp hle
  · intro t ht x hx hpos
    have hJ : 0 < S (t, x) - y t := by
      change 0 < A t * (S (t, x) - y t) at hpos
      exact (mul_pos_iff_of_pos_left (hAp t)).mp hpos
    have hs := hr t ht x hx
    have hy := hyt t ht
    have hsub := operator_sub_at (J := S) (K := fun q => y q.1)
      δ (fun q => V q - 2 / q.2.1) W t x
      hs.1 (by change ContDiffAt ℝ 2 (fun _ : Plane => y t) x; exact contDiffAt_const)
      hs.2 (by simpa using hy)
    have hconst : operator δ (fun q => V q - 2 / q.2.1) W (fun q => y q.1) t x = deriv y t := by
      simp [operator]
    have hneg := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hcoef t ht x hx)) hJ.le
    have hh := hop t ht x hx
    unfold swirlOperator at hh
    have hpaid : operator δ (fun q => V q - 2 / q.2.1) W S t x - deriv y t -
        κ * (S (t, x) - y t) ≤ 0 := by nlinarith
    have hJx : ContDiffAt ℝ 2 (fun z => J (t, z)) x := by
      change ContDiffAt ℝ 2 (fun z : Plane => S (t, z) - y t) x
      exact hs.1.sub contDiffAt_const
    have hJt : DifferentiableAt ℝ (fun s => J (s, x)) t := by
      change DifferentiableAt ℝ (fun s => S (s, x) - y s) t
      exact hs.2.sub hy
    change operator δ (fun q => V q - 2 / q.2.1) W (fun q => A q.1 * J q) t x ≤ 0
    rw [operator_time_mul_at δ _ _ t x hJx hJt
      (hAd t).differentiableAt, (hAd t).deriv, hsub, hconst]
    change A t * (operator δ (fun q => V q - 2 / q.2.1) W S t x - deriv y t) +
      (-κ * A t) * (S (t, x) - y t) ≤ 0
    nlinarith [mul_le_mul_of_nonneg_left hpaid (hAp t).le]

private theorem swirlOperator_neg_at {S V W : Profile} (δ : ℝ) (t : ℝ) (x : Plane)
    (hs : ContDiffAt ℝ 2 (fun z => S (t, z)) x)
    (ht : DifferentiableAt ℝ (fun s => S (s, x)) t) :
    swirlOperator δ V W (fun q => -S q) t x = -swirlOperator δ V W S t x := by
  have hh := operator_sub_at (J := fun _ => 0) (K := S)
    δ (fun q => V q - 2 / q.2.1) W t x contDiffAt_const hs (differentiableAt_const _) ht
  simp only [zero_sub, operator_zero] at hh
  unfold swirlOperator
  rw [hh]
  ring

/-- Both signs share the same barrier and every actual initial, axis
and outer-sphere bound. Only the stated reaction lower bound is needed;
no force derivatives or bounds on the transport drift enter. -/
theorem abs_le_time_barrier {S V W : Profile} {y : ℝ → ℝ} (δ κ a b R : ℝ)
    (hR : 0 ≤ R) (hc : ContinuousOn S (Icc a b ×ˢ halfDisk R))
    (hyc : ContinuousOn y (Icc a b))
    (hi : ∀ x ∈ halfDisk R, |S (a, x)| ≤ y a)
    (hb : ∀ t ∈ Icc a b, ∀ x ∈ halfDisk R, x ∉ innerHalfDisk R → |S (t, x)| ≤ y t)
    (hr : ∀ t ∈ Ioc a b, ∀ x ∈ innerHalfDisk R,
      ContDiffAt ℝ 2 (fun z => S (t, z)) x ∧ DifferentiableAt ℝ (fun s => S (s, x)) t)
    (hyt : ∀ t ∈ Ioc a b, DifferentiableAt ℝ y t)
    (hcoef : ∀ t ∈ Ioc a b, ∀ x ∈ innerHalfDisk R,
      0 ≤ V (t, x) / x.1 + 1 / x.1 ^ 2 + κ)
    (hop : ∀ t ∈ Ioc a b, ∀ x ∈ innerHalfDisk R,
      |swirlOperator δ V W S t x| ≤ deriv y t + (V (t, x) / x.1 + 1 / x.1 ^ 2) * y t) :
    ∀ t ∈ Icc a b, ∀ x ∈ halfDisk R, |S (t, x)| ≤ y t := by
  have hplus := le_time_barrier δ κ a b R hR hc hyc
    (fun x hx => (le_abs_self _).trans (hi x hx))
    (fun t ht x hx hn => (le_abs_self _).trans (hb t ht x hx hn)) hr hyt hcoef
    (fun t ht x hx => (le_abs_self _).trans (hop t ht x hx))
  have hminus := le_time_barrier (S := fun q => -S q) δ κ a b R hR hc.neg hyc
    (fun x hx => (neg_le_abs _).trans (hi x hx))
    (fun t ht x hx hn => (neg_le_abs _).trans (hb t ht x hx hn))
    (fun t ht x hx => ⟨(hr t ht x hx).1.neg, (hr t ht x hx).2.neg⟩) hyt hcoef
    (fun t ht x hx => by
      rw [swirlOperator_neg_at δ t x (hr t ht x hx).1 (hr t ht x hx).2]
      exact (neg_le_abs _).trans (hop t ht x hx))
  intro t ht x hx
  exact abs_le.mpr ⟨by linarith [hminus t ht x hx], hplus t ht x hx⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVMeanSwirlComparison
