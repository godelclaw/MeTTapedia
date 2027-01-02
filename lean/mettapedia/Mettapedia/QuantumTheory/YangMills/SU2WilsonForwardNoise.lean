import Mettapedia.ProbabilityTheory.BoundaryPropagation
import Mettapedia.QuantumTheory.YangMills.SU2WilsonCouplingOrder
import Mettapedia.QuantumTheory.YangMills.WilsonPinnedIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Discrepancy estimates for forward Wilson histories

A precision change in a normalized SU(2) kernel costs at most three
halves times the logarithmic change. This gives tail bounds with no
power of the initial inverse coupling. The estimate allows adaptive
means and precisions at every step, a vanishing mean, simultaneous
updates at each rank and fixed exterior data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Classical Quaternion RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonForwardNoise

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical SU2WilsonAveragedHessian SU2WilsonAveragedNormalizer
open SU2WilsonAveragedNormalizerHessian (radialZ_scale)
open SU2WilsonCouplingOrder (coefficient_le_three_halves)
open WilsonPinnedIntegral (pin average integral_average)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

/-- Squared chord discrepancy with the length of the unnormalized mean
included. No choice of polar direction at zero is required. -/
def square (q : ℍ) (v : SU2) := 2 * (‖q‖ - pairing v q)

lemma square_nonneg (q : ℍ) (v : SU2) : 0 ≤ square q v :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (abs_le.mp (abs_pairing_le v q)).2)

theorem chord (q : ℍ) (v : SU2) :
    ‖‖q‖ • quaternion v - q‖^2 = ‖q‖ * square q v := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    norm_quaternion, real_inner_smul_left, square, pairing]
  ring

theorem error {q : ℍ} (hq : ‖q‖ ≤ 1) {v : SU2} {t : ℝ} (ht : 0 ≤ t)
    (he : square q v ≤ t^2) : ‖‖q‖ • quaternion v - q‖ ≤ t := by
  apply (sq_le_sq₀ (norm_nonneg _) ht).mp
  rw [chord]
  exact (mul_le_of_le_one_left (square_nonneg _ _) hq).trans he

private lemma radial_ratio {a s : ℝ} (ha : 0 < a) (hu : a ≤ 1) (hs : 0 ≤ s) :
    Real.log (radialZ s a) - s*a + 3/2 * Real.log a ≤ Real.log (radialZ s 1) - s := by
  let f (z : ℝ) := Real.log (radialZ s z) - s*z + 3/2 * Real.log z
  have hd (z : ℝ) (hz : 0 < z) :
      HasDerivAt f (s * radialMean s z - s + 3/2 * z⁻¹) z := by
    simpa only [one_mul, mul_one] using!
      ((hasDerivAt_log_radialZ s z).sub ((hasDerivAt_id' z).const_mul s)).add
        ((Real.hasDerivAt_log hz.ne').const_mul (3/2))
  have hm : MonotoneOn f (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hz' : 0 < z := interior_subset hz
    rw [(hd z hz').deriv]
    have hc := coefficient_le_three_halves (mul_nonneg hs hz'.le)
    change s*z * (1-radialMean (s*z) 1) ≤ _ at hc
    rw [← radialMean_scale] at hc
    apply nonneg_of_mul_nonneg_right _ hz'
    linarith [inv_mul_cancel₀ hz'.ne']
  simpa [f] using hm (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr zero_lt_one) hu

/-- Comparison with a lower precision, valid pointwise for any quaternion center. -/
theorem one_link {a s : ℝ} (ha : 0 < a) (hu : a ≤ 1) (hs : 0 ≤ s)
    (q : ℍ) (v : SU2) :
    Real.log (rho s q v) + (1-a) * s/2 * square q v + 3/2 * Real.log a ≤
      Real.log (rho (a*s) q v) := by
  have h := radial_ratio ha hu (mul_nonneg hs (norm_nonneg q))
  have he (u : ℝ) : Z u q = radialZ (u * ‖q‖) 1 :=
    (Z_eq_radial u q).trans (radialZ_scale u ‖q‖)
  rw [radialZ_scale, show s*‖q‖*a = a*s*‖q‖ by ring] at h
  unfold rho square
  rw [Real.log_div (weight_pos _ _ _).ne' (Z_pos _ _).ne',
    Real.log_div (weight_pos _ _ _).ne' (Z_pos _ _).ne', he, he]
  simp only [weight, ContinuousMap.coe_mk, Real.log_exp]
  linarith

variable {ι : Type*} [Fintype ι]

/-- Variables of equal rank are drawn simultaneously. The means and
precisions at each rank are fixed by the strictly earlier ranks. -/
structure History (ι : Type*) where
  rank : ι → ℕ
  mean : ι → C(ι → SU2, ℍ)
  precision : ι → C(ι → SU2, ℝ)
  nonneg : ∀ i x, 0 ≤ precision i x
  past : ∀ i x y, (∀ j, rank j < rank i → x j = y j) →
    mean i x = mean i y ∧ precision i x = precision i y

namespace History

variable (H : History ι)

def factor (i : ι) (x : ι → SU2) := rho (H.precision i x) (H.mean i x) (x i)

omit [Fintype ι] in
@[fun_prop] theorem continuous_factor (i : ι) : Continuous (H.factor i) := by
  have h := continuous_rho.comp (((H.precision i).continuous.prodMk (H.mean i).continuous).prodMk
    (continuous_apply i))
  exact h

def density : C(ι → SU2, ℝ) :=
  ⟨fun x => ∏ i, H.factor i x, by fun_prop⟩

theorem density_pos (x : ι → SU2) : 0 < H.density x :=
  prod_pos fun _ _ => rho_pos _ _ _

def haar (ι : Type*) [Fintype ι] := Measure.pi fun _ : ι => (volume : Measure SU2)

instance : IsProbabilityMeasure (haar ι) := by unfold haar; infer_instance

private lemma last (i : ι) (S : Finset ι) (hS : ∀ j ∈ S, H.rank j ≤ H.rank i)
    (hi : i ∉ S) :
    (∫ x, ∏ j ∈ insert i S, H.factor j x ∂haar ι) =
      ∫ x, ∏ j ∈ S, H.factor j x ∂haar ι := by
  let F : C(ι → SU2, ℝ) := ⟨fun x => ∏ j ∈ insert i S, H.factor j x, by fun_prop⟩
  let R := univ.erase i
  have he (x : ι → SU2) : average volume R F x = ∏ j ∈ S, H.factor j x := by
    have hu (w : ι → SU2) (j : ι) (hj : H.rank j ≤ H.rank i) :
        H.mean j (pin R x w) = H.mean j x ∧ H.precision j (pin R x w) = H.precision j x := by
      apply H.past
      intro l hl
      have hn : l ≠ i := fun h => (hl.trans_le hj).ne (congrArg H.rank h)
      simp [pin, R, hn]
    have hf (w : ι → SU2) :
        F (pin R x w) = rho (H.precision i x) (H.mean i x) (w i) * ∏ j ∈ S, H.factor j x := by
      change ∏ j ∈ insert i S, H.factor j (pin R x w) = _
      rw [prod_insert hi]
      refine congrArg₂ (fun u v : ℝ => u * v) ?_ ?_
      · rw [factor, (hu w i le_rfl).1, (hu w i le_rfl).2]
        simp [pin, R]
      · apply prod_congr rfl
        intro j hj
        have hn : j ≠ i := by rintro rfl; contradiction
        rw [factor, (hu w j (hS j hj)).1, (hu w j (hS j hj)).2]
        simp [pin, R, hn, factor]
    rw [WilsonPinnedIntegral.average_apply]
    simp_rw [hf]
    rw [integral_mul_const]
    have hc : Continuous (rho (H.precision i x) (H.mean i x)) := by
      have hp : Continuous (fun v : SU2 => ((H.precision i x, H.mean i x), v)) :=
        (continuous_const.prodMk continuous_const).prodMk continuous_id
      have h := continuous_rho.comp hp
      exact h
    rw [integral_comp_eval (μ := fun _ : ι => (volume : Measure SU2)) (i := i)
      hc.aestronglyMeasurable, integral_rho, one_mul]
  change (∫ x, F x ∂Measure.pi (fun _ : ι => (volume : Measure SU2))) = _
  rw [← integral_average volume R F]
  simp_rw [he]
  rfl

theorem normalized : (∫ x, H.density x ∂haar ι) = 1 := by
  suffices hh : ∀ S : Finset ι, (∫ x, ∏ i ∈ S, H.factor i x ∂haar ι) = 1 from hh univ
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,hi,hu⟩ := exists_max_image S H.rank h
    have he := H.last i (S.erase i) (fun j hj => hu j (mem_erase.mp hj).2)
      (notMem_erase _ _)
    rw [insert_erase hi] at he
    exact he.trans (ih _ (erase_ssubset hi))

/-- Predictable relative precision. A value of one leaves the link untested. -/
structure Scale (H : History ι) where
  a : ι → C(ι → SU2, ℝ)
  pos : ∀ i x, 0 < a i x
  le : ∀ i x, a i x ≤ 1
  past : ∀ i x y, (∀ j, H.rank j < H.rank i → x j = y j) → a i x = a i y

variable {H} (b : Scale H)

def Scale.reduced : History ι where
  rank := H.rank
  mean := H.mean
  precision i := b.a i * H.precision i
  nonneg i x := mul_nonneg (b.pos i x).le (H.nonneg i x)
  past i x y he := ⟨(H.past i x y he).1, congrArg₂ (· * ·) (b.past i x y he)
    (H.past i x y he).2⟩

def Scale.score (x : ι → SU2) : ℝ :=
  ∑ i, ((1 - b.a i x) * H.precision i x / 2 * square (H.mean i x) (x i) +
    3/2 * Real.log (b.a i x))

private lemma log_density (H : History ι) (x : ι → SU2) :
    Real.log (H.density x) = ∑ i, Real.log (H.factor i x) := by
  exact Real.log_prod (fun i _ => (rho_pos _ _ _).ne')

theorem Scale.domination (x : ι → SU2) :
    Real.exp (b.score x) * H.density x ≤ b.reduced.density x := by
  apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) (H.density_pos _))
    (b.reduced.density_pos _)).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (H.density_pos _).ne', Real.log_exp,
    log_density, log_density, score, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := one_link (b.pos i x) (b.le i x) (H.nonneg i x) (H.mean i x) (x i)
  rw [add_comm, ← add_assoc]
  exact h

theorem Scale.exponential_moment :
    (∫ x, Real.exp (b.score x) * H.density x ∂haar ι) ≤ 1 := by
  have hc : Continuous b.score := by
    unfold score
    apply continuous_finsetSum
    intro i _
    have hp := continuous_pairing.comp ((continuous_apply i).prodMk (H.mean i).continuous)
    have h₁ : Continuous (fun _ : ι → SU2 => (1 : ℝ)) := continuous_const
    have h₂ : Continuous (fun _ : ι → SU2 => (2 : ℝ)) := continuous_const
    have h₃ : Continuous (fun _ : ι → SU2 => (3/2 : ℝ)) := continuous_const
    have hs := h₂.mul ((H.mean i).continuous.norm.sub hp)
    have ha := ((h₁.sub (b.a i).continuous).mul (H.precision i).continuous).div_const 2
    exact (ha.mul hs).add (h₃.mul ((b.a i).continuous.log (fun x => (b.pos i x).ne')))
  refine le_trans ?_ b.reduced.normalized.le
  exact integral_mono (integrable_continuous_fun _ (hc.rexp.mul H.density.continuous))
    (integrable_continuous_fun _ b.reduced.density.continuous) b.domination

theorem Scale.pointwise {x : ι → SU2} {t : ℝ} (ht : t ≤ b.score x) :
    H.density x ≤ Real.exp (-t) * b.reduced.density x := by
  rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht)
    (H.density_pos _).le).trans (b.domination x)

/-- A fixed set of indices tests the joint cost at half precision. -/
def half (H : History ι) (S : Finset ι) : Scale H where
  a i := ContinuousMap.const _ (if i ∈ S then 1/2 else 1)
  pos i x := by simp; split <;> norm_num
  le i x := by simp; split <;> norm_num
  past _ _ _ _ := rfl

def cost (H : History ι) (S : Finset ι) (x : ι → SU2) :=
  ∑ i ∈ S, H.precision i x / 4 * square (H.mean i x) (x i)

theorem half_score (H : History ι) (S : Finset ι) (x : ι → SU2) :
    (H.half S).score x = H.cost S x - #S * (3/2 * Real.log 2) := by
  rw [cost, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine sum_subset (subset_univ S) ?_ |>.symm.trans ?_
  · intro j _ hj
    simp [half, hj]
  · apply sum_congr rfl
    intro i hi
    simp [half, hi]
    ring

theorem cost_tail (H : History ι) (S : Finset ι) {U : Set (ι → SU2)}
    (hU : MeasurableSet U) {t : ℝ} (ht : ∀ x ∈ U, t ≤ H.cost S x) :
    (∫ x in U, H.density x ∂haar ι) ≤ Real.exp (#S * (3/2 * Real.log 2) - t) := by
  let G := (H.half S).reduced
  let a := Real.exp (#S * (3/2 * Real.log 2) - t)
  have he (x : ι → SU2) (hx : x ∈ U) : H.density x ≤ a * G.density x := by
    have hh := (H.half S).pointwise (x := x)
      (t := t - #S * (3/2 * Real.log 2)) (by rw [half_score]; exact sub_le_sub (ht x hx) le_rfl)
    rwa [neg_sub] at hh
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hi := (integrable_continuous_fun (haar ι) G.density.continuous).const_mul a
  refine (setIntegral_mono_on (integrable_continuous_fun _ H.density.continuous).integrableOn
    hi.integrableOn hU he).trans ?_
  refine (setIntegral_le_integral hi (ae_of_all _ fun x =>
    mul_nonneg ha (G.density_pos x).le)).trans ?_
  rw [integral_const_mul, G.normalized, mul_one]

/-- If any single link in S has cost at least t, only the number of tested
links multiplies the one-link tail. Later updates are integrated in full. -/
theorem any_tail (H : History ι) (S : Finset ι) {U : Set (ι → SU2)}
    (hU : MeasurableSet U) {t : ℝ}
    (ht : ∀ x ∈ U, ∃ i ∈ S, t ≤ H.precision i x / 4 * square (H.mean i x) (x i)) :
    (∫ x in U, H.density x ∂haar ι) ≤ #S * Real.exp (3/2 * Real.log 2 - t) := by
  let g (i : ι) := (H.half {i}).reduced
  let f (x : ι → SU2) := ∑ i ∈ S, (g i).density x
  let a := Real.exp (3/2 * Real.log 2 - t)
  have hg (i : ι) (x : ι → SU2) : 0 ≤ (g i).density x := ((g i).density_pos x).le
  have hf (x : ι → SU2) : 0 ≤ f x := sum_nonneg fun i _ => hg i _
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have he (x : ι → SU2) (hx : x ∈ U) : H.density x ≤ a * f x := by
    obtain ⟨i,hi,hu⟩ := ht x hx
    have hh := (H.half {i}).pointwise (x := x)
      (t := t - 3/2 * Real.log 2) (by rw [half_score]; simpa [cost])
    rw [neg_sub] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => (g j).density x)
      (fun j _ => hg j _) hi) ha)
  have hg' (i : ι) (_ : i ∈ S) := integrable_continuous_fun (haar ι) (g i).density.continuous
  have hi : Integrable f (haar ι) := integrable_finsetSum _ hg'
  refine (setIntegral_mono_on (integrable_continuous_fun _ H.density.continuous).integrableOn
    (hi.const_mul a).integrableOn hU he).trans ?_
  refine (setIntegral_le_integral (hi.const_mul a) (ae_of_all _ fun x =>
    mul_nonneg ha (hf x))).trans ?_
  rw [integral_const_mul]
  unfold f
  rw [integral_finsetSum _ hg']
  simp [normalized, a, mul_comm]

theorem discrepancy_tail (H : History ι) (D : Finset ι) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ)
    (hp : ∀ i ∈ D, ∀ u, 2*β ≤ H.precision i u) {U : Set (ι → SU2)} (hU : MeasurableSet U)
    (hs : ∀ u ∈ U, ¬∀ i ∈ D, square (H.mean i u) (u i) ≤ t^2) :
    (∫ u in U, H.density u ∂haar ι) ≤ #D * Real.exp (3/2 * Real.log 2 - β*t^2/2) := by
  apply H.any_tail D hU
  intro u hu
  have hh := hs u hu
  push Not at hh
  obtain ⟨i,hi,he⟩ := hh
  refine ⟨i,hi,?_⟩
  linarith [mul_le_mul (hp i hi u) he.le (sq_nonneg t)
    ((show 0 ≤ 2*β by positivity).trans (hp i hi u))]

section

open Mettapedia.ProbabilityTheory.BoundaryPropagation

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (G : X → History ι) (out : X × (ι → SU2) → Y)
    (hq : ∀ i, Measurable (fun p : X × (ι → SU2) => (G p.1).mean i p.2))
    (hs : ∀ i, Measurable (fun p : X × (ι → SU2) => (G p.1).precision i p.2))
    (ho : Measurable out)

/-- A full group of steps, retaining the actual predicted means and
precisions at every draw. -/
def draw : Draw X Y (haar ι) where
  weight p := (G p.1).density p.2
  out := out
  density := by
    change Measurable (fun p : X × (ι → SU2) => ∏ i, (G p.1).factor i p.2)
    apply Finset.measurable_prod
    intro i _
    have h := continuous_rho.measurable.comp
      (((hs i).prodMk (hq i)).prodMk ((measurable_pi_apply i).comp measurable_snd))
    exact h
  endpoint := ho
  nonneg p := ((G p.1).density_pos p.2).le
  one x := (G x).normalized

def rotate (a b u : ι → SU2) : ι → SU2 := fun i => a i * u i * (b i)⁻¹

/-- Two-sided changes of frame at every link carry invariant terminal
tests to invariant initial tests. -/
theorem draw_respects (R : X → X → Prop) (S : Y → Y → Prop)
    (h : ∀ x y, R x y → ∃ a b : ι → SU2, ∀ u,
      S (out (x,u)) (out (y,rotate a b u)) ∧ ∀ i,
        (G y).mean i (rotate a b u) = frame (a i) (b i) ((G x).mean i u) ∧
        (G y).precision i (rotate a b u) = (G x).precision i u) :
    (draw G out hq hs ho).Respects R S := by
  apply Draw.respects_of_map
  intro x y he
  obtain ⟨a,b,hu⟩ := h x y he
  refine ⟨rotate a b, ?_, fun u => ⟨?_,(hu u).1⟩⟩
  · exact measurePreserving_pi (fun _ : ι => (volume : Measure SU2))
      (fun _ : ι => volume)
      (fun i => (measurePreserving_mul_right volume (b i)⁻¹).comp
        (measurePreserving_mul_left volume (a i)))
  · change (∏ i, (G y).factor i (rotate a b u)) = ∏ i, (G x).factor i u
    refine prod_congr rfl fun i _ => ?_
    rw [factor, (hu u).2 i |>.1, (hu u).2 i |>.2]
    exact rho_frame _ _ _ _ _

/-- Only the deterministic effect of small discrepancies is needed to
check propagation. The success fraction is uniform in the starting point. -/
theorem draw_preserves (U : Set X) (V : Set Y) (D : Finset ι) {β t : ℝ} (hβ : 0 ≤ β)
    (hp : ∀ x ∈ U, ∀ i ∈ D, ∀ u, 2*β ≤ (G x).precision i u)
    (hstep : ∀ x ∈ U, ∀ u, (∀ i ∈ D, square ((G x).mean i u) (u i) ≤ t^2) →
      out (x,u) ∈ V) :
    (draw G out hq hs ho).Preserves U V
      (1 - #D * Real.exp (3/2 * Real.log 2 - β*t^2/2)) := by
  intro x hx
  let S : Set (ι → SU2) := {u | ∀ i ∈ D, square ((G x).mean i u) (u i) ≤ t^2}
  have hm : MeasurableSet S := by
    simp only [S, Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
    exact measurableSet_le (show Continuous (fun u : ι → SU2 =>
      square ((G x).mean i u) (u i)) by unfold square pairing; fun_prop).measurable
      measurable_const
  refine ⟨S,hm,?_,hstep x hx⟩
  have hh : (∫ u in Sᶜ, (G x).density u ∂haar ι) ≤
      #D * Real.exp (3/2 * Real.log 2 - β*t^2/2) := by
    exact (G x).discrepancy_tail D hβ t (hp x hx) hm.compl (fun _ hu => hu)
  have he := integral_add_compl hm
    (integrable_continuous_fun (haar ι) (G x).density.continuous)
  rw [(G x).normalized] at he
  change _ ≤ ∫ u in S, (G x).density u ∂haar ι
  linarith

end

end History
end Mettapedia.QuantumTheory.YangMills.SU2WilsonForwardNoise
