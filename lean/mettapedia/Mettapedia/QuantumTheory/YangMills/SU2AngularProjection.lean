import Mettapedia.Analysis.HaarReproducingKernel
import Mettapedia.QuantumTheory.YangMills.WilsonThermalPolynomial
import Mathlib.Tactic

/-!
# Finite angular projection of normalized Wilson observations

The reproducing kernel may have either sign. Integrating it against the
true last-link density gives a probability density, with a uniform
relative error exponentially small in the degree once the degree is
linear in the precision. The bound includes zero means and arbitrary
orientations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset Real
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2AngularProjection
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2CenteredBlock.ThermalPolynomial

def powerTest (q : ℍ) (n : ℕ) : C(SU2, ℝ) :=
  ⟨fun v => pairing v q ^ n, by fun_prop⟩

/-- All powers of linear forms up to and including degree m. -/
def angular (m : ℕ) : Submodule ℝ C(SU2, ℝ) :=
  Submodule.span ℝ { f | ∃ (q : ℍ) (n : ℕ), n ≤ m ∧ f = powerTest q n }

lemma power_mem {n m : ℕ} (h : n ≤ m) (q : ℍ) : powerTest q n ∈ angular m :=
  Submodule.subset_span ⟨q, n, h, rfl⟩

private def coord (i : Fin 4) (q : ℍ) : ℝ :=
  ![q.re, q.imI, q.imJ, q.imK] i

private def mono {m : ℕ} (k : Fin 4 → Fin (m+1)) : C(SU2, ℝ) :=
  ⟨fun v => ∏ i, coord i (quaternion v) ^ (k i).val, by
    refine continuous_finsetProd _ fun i _ => ?_
    let L : ℍ →ₗ[ℝ] ℝ := {
      toFun := coord i
      map_add' := by intro x y; fin_cases i <;> simp [coord]
      map_smul' := by intro c x; fin_cases i <;> simp [coord] }
    exact (L.continuous_of_finiteDimensional.comp continuous_quaternion).pow _⟩

private lemma in_box (m : ℕ) :
    angular m ≤ Submodule.span ℝ (Set.range (mono (m := m))) := by
  refine Submodule.span_le.mpr ?_
  rintro f ⟨q, n, hn, rfl⟩
  let s := univ (α := Fin 4)
  let t := s.piAntidiag n
  let cap := fun k : Fin 4 → ℕ => fun i =>
    (⟨min (k i) m, by omega⟩ : Fin (m+1))
  let a := fun k : Fin 4 → ℕ => (Nat.multinomial s k : ℝ) * ∏ i, coord i q ^ k i
  have he : powerTest q n = ∑ k ∈ t, a k • mono (cap k) := by
    ext v
    have hh : pairing v q = ∑ i ∈ s, coord i (quaternion v) * coord i q := by
      simp [s, Fin.sum_univ_succ, coord, pairing_eq_re]
      ring
    change pairing v q ^ n = _
    rw [hh, sum_pow_eq_sum_piAntidiag, ContinuousMap.sum_apply]
    apply sum_congr rfl
    intro k hk
    have hsum := (mem_piAntidiag.mp hk).1
    have hcap (i : Fin 4) : (cap k i).val = k i := by
      have hh' : k i ≤ ∑ j ∈ s, k j :=
        single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)
      exact min_eq_left (hh'.trans (hsum.le.trans hn))
    simp only [ContinuousMap.smul_apply, smul_eq_mul, a, mono, ContinuousMap.coe_mk,
      hcap, mul_pow, prod_mul_distrib]
    dsimp [s]
    ring
  rw [he]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨cap k, rfl⟩)

private lemma box_finite (m : ℕ) :
    FiniteDimensional ℝ (Submodule.span ℝ (Set.range (mono (m := m)))) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range _)

instance (m : ℕ) : FiniteDimensional ℝ (angular m) := by
  let := box_finite m
  exact FiniteDimensional.of_injective (Submodule.inclusion (in_box m))
      (Submodule.inclusion_injective _)

lemma finrank_le (m : ℕ) : Module.finrank ℝ (angular m) ≤ (m+1)^4 := by
  let := box_finite m
  refine (Submodule.finrank_mono (in_box m)).trans ?_
  simpa [Fintype.card_fun, Set.finrank] using
    (finrank_range_le_card (R := ℝ) (mono (m := m)))

lemma invariant (m : ℕ) (a b : SU2) (f : C(SU2, ℝ)) (hf : f ∈ angular m) :
    ∃ g ∈ angular m, ∀ x, g x = f (a*x*b⁻¹) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨q, n, hn, rfl⟩ := h
    refine ⟨_, power_mem hn ((frame a b).symm q), fun x => ?_⟩
    have hh := pairing_frame a b x ((frame a b).symm q)
    rw [LinearIsometryEquiv.apply_symm_apply] at hh
    simp [powerTest, hh]
  | zero => exact ⟨0, (angular m).zero_mem, fun _ => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, hp, ep⟩ := hf
    obtain ⟨q, hq, eq⟩ := hg
    exact ⟨p+q, (angular m).add_mem hp hq, fun x => by simp [ep, eq]⟩
  | smul a f _ hf =>
    obtain ⟨p, hp, ep⟩ := hf
    exact ⟨a • p, (angular m).smul_mem _ hp, fun x => by simp [ep]⟩

lemma absolute_tail (x : ℝ) (m : ℕ) :
    |Real.exp x - truncation m x| ≤ Real.exp (16 * |x|) / 16 ^ m := by
  have ht (y : ℝ) :
      HasSum (fun n : ℕ => y^(n+(m+1)) / ((n+(m+1)).factorial : ℝ))
        (Real.exp y - truncation m y) := by
    rw [exp_eq_exp_ℝ]
    exact (hasSum_nat_add_iff' (m+1)).mpr (NormedSpace.expSeries_div_hasSum_exp y)
  have he := ((ht x).mul_left (16^m)).norm_le_of_bounded (ht (16 * |x|)) (by
    intro i
    rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, norm_pow, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 16), Real.norm_natCast, mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) (by omega)) (by positivity))
  rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 16),
    Real.norm_eq_abs] at he
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact he.trans (sub_le_self _ (sum_nonneg fun _ _ => by positivity))

lemma projection_price {s : ℝ} {m : ℕ} (hs : 0 ≤ s) (hm : 64 * (1+s) ≤ m) :
    (1+((m:ℝ)+1)^4) * (Real.exp (16*s) / 16 ^ m) ≤ Real.exp (-(m:ℝ)) * Real.exp (-s) := by
  have hm0 : 64 ≤ (m : ℝ) := by linarith
  have hp : (m:ℝ) + 2 ≤ Real.exp (m/5) := by
    have hh := Real.pow_div_factorial_le_exp ((m:ℝ)/5) (by positivity) 2
    norm_num at hh
    nlinarith
  have hD : 1 + ((m:ℝ)+1)^4 ≤ Real.exp (m:ℝ) := calc
    _ ≤ ((m:ℝ)+2)^4 := by nlinarith [show (0:ℝ) ≤ (m:ℝ)^3 by positivity]
    _ ≤ (Real.exp (m/5))^4 := by gcongr
    _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; norm_num; linarith
  have hlog : (5:ℝ)/2 ≤ Real.log 16 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  refine (mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ Real.exp (16*s) / 16 ^ m)).trans ?_
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 16), ← Real.exp_nat_mul, ← Real.exp_sub,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_log (by norm_num : (0:ℝ) < 16)]
  nlinarith

/-- Reproduction with respect to the actual Haar probability, simultaneously
for all inputs. -/
structure Kernel (m : ℕ) where
  row : SU2 → C(SU2, ℝ)
  mem : ∀ x, row x ∈ angular m
  symm : ∀ x y, row x y = row y x
  reproduce : ∀ f ∈ angular m, ∀ x, (∫ y : SU2, f y * row x y) = f x
  bound : ∀ x y, |row x y| ≤ ((m:ℝ)+1)^4

theorem exists_kernel (m : ℕ) : Nonempty (Kernel m) := by
  obtain ⟨K, hK, hs, hr, _, hb⟩ :=
    Mettapedia.Analysis.HaarReproducingKernel.bounded_kernel volume (angular m)
      (by intros a f hf; simpa using invariant m a 1 f hf)
  refine ⟨K, hK, hs, hr, fun x y => (hb x y).trans ?_⟩
  exact_mod_cast finrank_le m

private lemma integ {g : SU2 → ℝ} (hg : Continuous g) : Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def approx (m : ℕ) (s : ℝ) (q : ℍ) : C(SU2, ℝ) :=
  ∑ j ∈ range (m+1), (s^j/(j.factorial:ℝ)) • powerTest q j

private lemma approx_mem (m : ℕ) (s : ℝ) (q : ℍ) : approx m s q ∈ angular m :=
  Submodule.sum_mem _ fun _ hj => (angular m).smul_mem _
    (power_mem (Nat.le_of_lt_succ (mem_range.mp hj)) _)

private lemma approx_error (m : ℕ) {s : ℝ} (hs : 0 ≤ s) {q : ℍ} (hq : ‖q‖ ≤ 1) (v : SU2) :
    |weight s q v - approx m s q v| ≤ Real.exp (16*s) / 16 ^ m := by
  have he : approx m s q v = truncation m (s * pairing v q) := by
    unfold approx truncation
    rw [ContinuousMap.sum_apply]
    apply sum_congr rfl
    intro i _
    simp only [powerTest, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.coe_mk, mul_pow]
    ring
  rw [he]
  refine (absolute_tail (s * pairing v q) m).trans ?_
  have h : |s * pairing v q| ≤ s := by
    rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_of_le_one_right hs ((abs_pairing_le v _).trans hq)
  gcongr

namespace Kernel
variable {m : ℕ} (K : Kernel m)

def project (s : ℝ) (q : ℍ) (x : SU2) : ℝ :=
  ∫ y : SU2, rho s q y * K.row x y

theorem relative_error {s : ℝ} (hs : 0 ≤ s) (hm : 64 * (1+s) ≤ m)
    {q : ℍ} (hq : ‖q‖ ≤ 1) (x : SU2) :
    |K.project s q x / rho s q x - 1| ≤ Real.exp (-(m:ℝ)) := by
  let f := approx m s q
  let L := Real.exp (16*s) / 16 ^ m
  have ha (v : SU2) : |weight s q v - f v| ≤ L := approx_error m hs hq v
  have hdiff : |(∫ y : SU2, weight s q y * K.row x y) - f x| ≤ ((m:ℝ)+1)^4 * L := by
    have hh := K.reproduce f (approx_mem m s q) x
    rw [← hh, ← integral_sub (integ (by fun_prop)) (integ (by fun_prop))]
    refine abs_integral_le_integral_abs.trans ?_
    have he (y : SU2) :
        |weight s q y * K.row x y - f y * K.row x y| ≤ ((m:ℝ)+1)^4 * L := by
      rw [← sub_mul, abs_mul, mul_comm]
      exact mul_le_mul (K.bound x y) (ha y) (abs_nonneg _) (by positivity)
    simpa using integral_mono (integ (by fun_prop)) (integrable_const _) he
  have hmin : Real.exp (-s) ≤ weight s q x := by
    apply Real.exp_le_exp.mpr
    have ht := (abs_le.mp ((abs_pairing_le x _).trans hq)).1
    nlinarith
  have hZ := (Z_pos s q).ne'
  simp only [project, rho, div_mul_eq_mul_div, integral_div]
  rw [div_div_div_cancel_right₀ hZ, div_sub_one (weight_pos s q x).ne', abs_div,
    abs_of_pos (weight_pos s q x), div_le_iff₀ (weight_pos s q x)]
  calc
    _ ≤ ((m:ℝ)+1)^4 * L + L :=
      (abs_sub_le _ (f x) _).trans (add_le_add hdiff (by rw [abs_sub_comm]; exact ha x))
    _ = (1 + ((m:ℝ)+1)^4) * L := by ring
    _ ≤ _ := (projection_price hs hm).trans (mul_le_mul_of_nonneg_left hmin (by positivity))

theorem project_pos {s : ℝ} (hs : 0 ≤ s) (hm : 64 * (1+s) ≤ m)
    {q : ℍ} (hq : ‖q‖ ≤ 1) (x : SU2) : 0 < K.project s q x := by
  have he : Real.exp (-(m:ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz := (abs_lt.mp ((K.relative_error hs hm hq x).trans_lt he)).1
  have hh : 0 < K.project s q x / rho s q x := by linarith
  exact (div_pos_iff_of_pos_right (rho_pos s q x)).mp hh

/-- The signed projection represents the original observation on
every test in the angular space. -/
theorem represents (s : ℝ) (q : ℍ) :
    ∃ h ∈ angular m, (∀ x, K.project s q x = h x) ∧
      ∀ f ∈ angular m, (∫ x : SU2, f x * h x) = ∫ x : SU2, f x * rho s q x := by
  obtain ⟨n, f, _, hf, _, hrep⟩ :=
    Mettapedia.Analysis.HaarReproducingKernel.continuous_basis volume (angular m)
  let c := fun i => ∫ y : SU2, f i y * rho s q y
  let h := ∑ i, c i • f i
  have hm : h ∈ angular m :=
    Submodule.sum_mem _ (fun i _ => (angular m).smul_mem _ (hf i))
  have hr (g : C(SU2, ℝ)) (hg : g ∈ angular m) :
      (∫ x : SU2, g x * h x) = ∫ x : SU2, g x * rho s q x := by
    have hrho : Continuous (rho s q) := by
      unfold rho
      fun_prop
    have he (x : SU2) :
        g x * rho s q x = ∑ i, (f i x * rho s q x) * ∫ z : SU2, g z * f i z := by
      rw [← hrep g hg x, sum_mul]
      exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
    conv_rhs => enter [2, x]; rw [he x]
    simp only [h, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_sum,
      mul_left_comm (g _) (c _)]
    rw [integral_finsetSum _ (fun i _ => integ (by fun_prop)),
      integral_finsetSum _ (fun i _ => integ (by fun_prop))]
    simp_rw [integral_const_mul, integral_mul_const]
    rfl
  refine ⟨h, hm, fun x => ?_, hr⟩
  have he := hr (K.row x) (K.mem x)
  rw [← K.reproduce h hm x]
  simp only [project, mul_comm (rho s q _) _, mul_comm (h _) _]
  exact he.symm

theorem integral_project (s : ℝ) (q : ℍ) : (∫ x : SU2, K.project s q x) = 1 := by
  obtain ⟨h, _, he, hr⟩ := K.represents s q
  have hh := hr _ (power_mem (Nat.zero_le m) 0)
  simpa only [powerTest, ContinuousMap.coe_mk, pow_zero, one_mul, ← he, integral_rho] using hh

lemma row_frame (a b x y : SU2) :
    K.row (a*x*b⁻¹) (a*y*b⁻¹) = K.row x y := by
  let σ : SU2 ≃ SU2 := (Equiv.mulLeft a).trans (Equiv.mulRight b⁻¹)
  have he (f : SU2 → ℝ) : (∫ v : SU2, f (σ v)) = ∫ v : SU2, f v := by
    change (∫ v : SU2, f (a*v*b⁻¹)) = _
    rw [integral_mul_left_eq_self (fun v : SU2 => f (v*b⁻¹)) a, integral_mul_right_eq_self]
  apply Mettapedia.Analysis.HaarReproducingKernel.invariant volume (angular m)
    K.mem K.symm K.reproduce σ (invariant m a b) _ he x y
  intro f hf
  obtain ⟨g, hg, hg'⟩ := invariant m a⁻¹ b⁻¹ f hf
  exact ⟨g, hg, fun z => by simp [hg', σ, mul_assoc]⟩

theorem project_frame (s : ℝ) (a b v : SU2) (q : ℍ) :
    K.project s (frame a b q) (a*v*b⁻¹) = K.project s q v := by
  let f := fun y => rho s (frame a b q) y * K.row (a*v*b⁻¹) y
  calc
    _ = ∫ y : SU2, f (a*y*b⁻¹) := by
      rw [integral_mul_left_eq_self (fun u : SU2 => f (u*b⁻¹)) a, integral_mul_right_eq_self]
      rfl
    _ = _ := by simp only [f, rho_frame, row_frame, project]

theorem finite_probability {ι : Type*} [Fintype ι] (y : ι → SU2) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hex : ∀ f ∈ angular m, (∑ i, w i * f (y i)) = ∫ u, f u)
    {s : ℝ} (hs : 0 ≤ s) (hm : 64 * (1+s) ≤ m) {q : ℍ} (hq : ‖q‖ ≤ 1) :
    (∀ i, 0 < w i * K.project s q (y i)) ∧ (∑ i, w i * K.project s q (y i)) = 1 := by
  refine ⟨fun i => mul_pos (hw i) (K.project_pos hs hm hq _), ?_⟩
  obtain ⟨h, hh, he, _⟩ := K.represents s q
  simp_rw [he]
  rw [hex h hh]
  simpa only [he] using K.integral_project s q

end Kernel
end Mettapedia.QuantumTheory.YangMills.SU2AngularProjection
