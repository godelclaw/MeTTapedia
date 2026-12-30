import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mettapedia.QuantumTheory.YangMills.TransferBoost

/-!
# Changing the transfer direction at a vacuum energy cost

A rotation can leave a transverse translation on a period.
After exchanging time with that period, the translation appears
as a phase. Removing it by the triangle inequality and using
the reverse exchange compares with a rectangular spectrum.
The momentum bound uses the vacuum of this second spatial geometry.
-/

set_option autoImplicit false
noncomputable section
open Real

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Momentum

variable {ι κ J : Type*}
/-- The intermediate cut has the same weights in the two identities,
with one extra translation character on the rotated side. -/
theorem remove_translation {A B : ℝ} {w : J → ℝ} {χ : J → ℂ}
    (hw : ∀ j, 0 ≤ w j) (hχ : ∀ j, ‖χ j‖ ≤ 1)
    (hx : HasSum (fun j => χ j * (w j : ℂ)) (A : ℂ))
    (hy : HasSum w B) : A ≤ B := by
  refine le_trans (le_abs_self A) ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  refine hx.norm_le_of_bounded hy fun j => ?_
  rw [norm_mul, Complex.norm_of_nonneg (hw j)]
  exact mul_le_of_le_one_left (hw j) (hχ j)

private lemma speed_limit (p e M : ℝ)
    (h : ∀ ξ : ℝ, 0 ≤ ξ → p * sinh ξ - e * cosh ξ ≤ M) :
    p ≤ e := by
  by_contra! hpe
  obtain ⟨ξ, hξ⟩ := exists_gt (max 0 ((2*M + |p+e|)/(p-e)))
  have h₀ := (le_max_left _ _).trans hξ.le
  have h₁ := (div_lt_iff₀ (sub_pos.mpr hpe)).mp
    (lt_trans (lt_of_le_of_lt (le_max_right _ _) hξ)
      (lt_of_lt_of_le (lt_add_one ξ) (add_one_le_exp ξ)))
  have h₂ : (p+e)*exp (-ξ) ≤ |p+e| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (by linarith)))
  have hu := h ξ h₀
  rw [sinh_eq,cosh_eq] at hu
  linarith only [hu,h₁,h₂]

namespace Section

/-- It suffices to compare one sufficiently long duration at each
rapidity. A common shift of the absolute energies cancels exactly. -/
theorem rotated_bound (X : Section ι) (Y : Section κ)
    {P : ι → ℝ} {Q : κ → ℝ} (hq : ∀ j, Q j ≤ Y.energy j)
    (h : ∀ ξ : ℝ, 0 ≤ ξ → ∃ t A B : ℝ, exp ξ ≤ t ∧
      HasSum (X.boosted P t ξ) A ∧ HasSum (Y.boosted Q t ξ) B ∧ A ≤ B)
    (i : ι) : P i ≤ X.energy i + X.offset - Y.offset := by
  apply speed_limit _ _ (log (Y.total 1))
  intro ξ hξ
  obtain ⟨t,A,B,ht,hx,hy,hab⟩ := h ξ hξ
  have ht₀ := (exp_pos ξ).trans_le ht
  have ht₁ := (one_le_exp_iff.mpr hξ).trans ht
  have ht₂ : 1 ≤ t * exp (-ξ) := by
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), one_mul]
    exact ht
  have hb := (Y.boost_upper ht₀ hξ hq hy).trans
    (mul_le_mul_of_nonneg_right (Y.total_anti zero_lt_one ht₂) (exp_pos _).le)
  have he := hx.summable.le_tsum i (fun _ _ => (exp_pos _).le)
  rw [hx.tsum_eq] at he
  have hc := (he.trans hab).trans hb
  rw [boosted, ← div_le_iff₀ (exp_pos _), ← exp_sub,
    ← le_log_iff_exp_le (Y.total_pos zero_lt_one)] at hc
  apply le_of_mul_le_mul_left _ ht₀
  exact le_trans (by linarith only [hc] :
    t * (P i * sinh ξ - (X.energy i + X.offset - Y.offset) * cosh ξ) ≤ log (Y.total 1))
    (le_mul_of_one_le_left (log_nonneg (Y.total_one zero_lt_one)) ht₁)

open Set Filter Topology

private def phase (E p ξ : ℝ) := -E * cosh ξ + p * sinh ξ
private def slope (E p ξ : ℝ) := -E * sinh ξ + p * cosh ξ

private theorem phase_deriv (E p ξ : ℝ) :
    HasDerivAt (phase E p) (slope E p ξ) ξ :=
  ((hasDerivAt_cosh ξ).const_mul _).add ((hasDerivAt_sinh ξ).const_mul _)

private theorem slope_deriv (E p ξ : ℝ) :
    HasDerivAt (slope E p) (phase E p ξ) ξ :=
  ((hasDerivAt_sinh ξ).const_mul _).add ((hasDerivAt_cosh ξ).const_mul _)

private theorem near_zero : ∃ t : Set ℝ, IsOpen t ∧ IsPreconnected t ∧ 0 ∈ t ∧
    ∀ x ∈ t, |cosh x - 1| < 1/8 ∧ |sinh x| < 1/8 := by
  have hc : ∀ᶠ x in 𝓝 (0:ℝ), |cosh x - 1| < 1/8 :=
    ((continuous_cosh.sub continuous_const).abs.continuousAt).eventually
      (gt_mem_nhds (by norm_num))
  have hs : ∀ᶠ x in 𝓝 (0:ℝ), |sinh x| < 1/8 :=
    continuous_sinh.abs.continuousAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨a,b,hz,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.and hs)
  exact ⟨Ioo a b,isOpen_Ioo,isPreconnected_Ioo,hz,fun _ hy => hb hy⟩

private theorem envelope (E p ξ : ℝ) (hc : |cosh ξ - 1| < 1/8) (hs : |sinh ξ| < 1/8) :
    let a := phase E p ξ
    let b := slope E p ξ
    let M := 2048 * exp (-E + (|E| + |p|)/4)
    |exp a * b| ≤ M ∧ |exp a * b * b + exp a * a| ≤ M := by
  let d := |E| + |p|
  have hd : 0 ≤ d := by unfold d; positivity
  have h₁ : |cosh ξ| ≤ 2 := by rw [abs_lt] at hc; rw [abs_le]; constructor <;> linarith
  have h₂ : |sinh ξ| ≤ 2 := hs.le.trans (by norm_num)
  have he : |phase E p ξ + E| ≤ d/8 := by
    rw [show phase E p ξ + E = -E * (cosh ξ - 1) + p * sinh ξ by unfold phase; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg]
    unfold d
    linarith [mul_le_mul_of_nonneg_left hc.le (abs_nonneg E),
      mul_le_mul_of_nonneg_left hs.le (abs_nonneg p)]
  have hs' : |slope E p ξ| ≤ 2*d := by
    unfold slope d
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg]
    linarith [mul_le_mul_of_nonneg_left h₁ (abs_nonneg p),
      mul_le_mul_of_nonneg_left h₂ (abs_nonneg E)]
  have ha : |phase E p ξ| ≤ 2*d := by
    unfold phase d
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg]
    linarith [mul_le_mul_of_nonneg_left h₂ (abs_nonneg p),
      mul_le_mul_of_nonneg_left h₁ (abs_nonneg E)]
  have hv : 4*d^2+2*d ≤ 2048 * exp (d/8) := by
    have hu := pow_le_pow_left₀ (show 0 ≤ d/16+1 by positivity)
      (add_one_le_exp (d/16)) 2
    rw [← exp_nat_mul] at hu
    norm_num at hu
    rw [show 2*(d/16) = d/8 by ring] at hu
    nlinarith
  have hb : exp (phase E p ξ) * (4*d^2 + 2*d) ≤ 2048 * exp (-E+d/4) := by
    refine le_trans (mul_le_mul_of_nonneg_left hv (exp_pos _).le) ?_
    rw [mul_left_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [(abs_le.mp he).2]))
      (by norm_num)
  dsimp only
  constructor
  · rw [abs_mul, abs_of_pos (exp_pos _)]
    refine le_trans ?_ hb
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg d]) (exp_pos _).le
  · refine (abs_add_le _ _).trans (le_trans ?_ hb)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _), mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hs' 2]

variable (X : Section ι)

/-- The absolute energy in time units. -/
def scaledEnergy (t : ℝ) (i : ι) := t * (X.energy i + X.offset)

/-- Thermal weights with the common volume subtraction. -/
def weight (t : ℝ) (i : ι) := exp (-X.scaledEnergy t i)

lemma weight_summable {t : ℝ} (ht : 0 < t) : Summable (X.weight t) := by
  refine ((X.finite t ht).mul_right (exp (-t * X.offset))).congr fun i => ?_
  rw [weight, scaledEnergy, ← exp_add]
  congr 1
  ring

private lemma envelope_summable (P : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (hp : ∀ i, |P i| ≤ X.energy i + |X.offset|) :
    Summable fun i => 2048 * exp
        (-X.scaledEnergy t i + (|X.scaledEnergy t i| + |t * P i|)/4) := by
  apply Summable.mul_left
  refine ((X.finite (t/2) (by positivity)).mul_right
    (exp (-t * X.offset + t * |X.offset|/2))).of_nonneg_of_le
      (fun _ => (exp_pos _).le) fun i => ?_
  rw [scaledEnergy, abs_mul, abs_mul, abs_of_pos ht, ← exp_add, exp_le_exp]
  have h := abs_add_le (X.energy i) X.offset
  rw [abs_of_nonneg (X.nonneg i)] at h
  linarith only [mul_le_mul_of_nonneg_left h ht.le, mul_le_mul_of_nonneg_left (hp i) ht.le]

private theorem boost_derivatives (P : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (hp : ∀ i, |P i| ≤ X.energy i + |X.offset|) :
    HasSum (fun i => X.weight t i * (t * P i))
      (deriv (fun ξ => ∑' i, X.boosted P t ξ i) 0) ∧
    HasSum (fun i => X.weight t i * ((t * P i)^2 - X.scaledEnergy t i))
      (deriv (deriv (fun ξ => ∑' i, X.boosted P t ξ i)) 0) := by
  let a i := phase (X.scaledEnergy t i) (t * P i)
  let b i := slope (X.scaledEnergy t i) (t * P i)
  let f (i : ι) (x : ℝ) := exp (a i x)
  let g (i : ι) (x : ℝ) := f i x * b i x
  let h (i : ι) (x : ℝ) := g i x * b i x + f i x * a i x
  have hf (i x) : HasDerivAt (f i) (g i x) x :=
    (phase_deriv _ _ x).exp
  have hg (i x) : HasDerivAt (g i) (h i x) x :=
    (hf i x).mul (slope_deriv _ _ x)
  obtain ⟨s,hs,hc,h₀,he⟩ := near_zero
  let M i := 2048 * exp (-X.scaledEnergy t i + (|X.scaledEnergy t i| + |t*P i|)/4)
  have hm : Summable M := X.envelope_summable P ht hp
  have hb (i : ι) (x : ℝ) (hx : x ∈ s) :
      ‖g i x‖ ≤ M i ∧ ‖h i x‖ ≤ M i := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact envelope _ _ _ (he x hx).1 (he x hx).2
  have hsum : Summable fun i => f i 0 := by
    refine (X.weight_summable ht).congr fun i => ?_
    simp [f,a,phase,weight]
  have hsum' : Summable fun i => g i 0 :=
    .of_norm_bounded hm fun i => (hb i 0 h₀).1
  have hsum'' : Summable fun i => h i 0 :=
    .of_norm_bounded hm fun i => (hb i 0 h₀).2
  have hd : deriv (fun ξ => ∑' i, X.boosted P t ξ i) =ᶠ[𝓝 0] fun ξ => ∑' i, g i ξ := by
    have eq : (fun ξ => ∑' i, X.boosted P t ξ i) = fun ξ => ∑' i, f i ξ := by
      funext ξ
      refine tsum_congr fun i => ?_
      unfold boosted f a phase scaledEnergy
      congr 1
      ring
    rw [eq]
    filter_upwards [hs.mem_nhds h₀] with x hx
    exact (hasDerivAt_tsum_of_isPreconnected (g := f) (g' := g) hm hs hc
      (fun i y _ => hf i y) (fun i y hy => (hb i y hy).1) h₀ hsum hx).deriv
  constructor
  · rw [hd.self_of_nhds]
    refine hsum'.hasSum.congr_fun fun i => ?_
    simp [weight,g,f,a,b,phase,slope]
  rw [hd.deriv_eq, (hasDerivAt_tsum_of_isPreconnected (g := g) (g' := h) hm hs hc
    (fun i y _ => hg i y) (fun i y hy => (hb i y hy).2) h₀ hsum' h₀).deriv]
  refine hsum''.hasSum.congr_fun fun i => ?_
  simp [weight, h,g,f,a,b,phase,slope]
  ring

/-- The second rapidity derivative is the momentum square plus the
log-time derivative, assuming the measured momentum component is
bounded by the relative energy. -/
theorem boost_second (P : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (hp : ∀ i, |P i| ≤ X.energy i) :
    HasSum (fun i => X.weight t i * ((t * P i)^2 - X.scaledEnergy t i))
      (deriv (deriv (fun ξ => ∑' i, X.boosted P t ξ i)) 0) :=
  (X.boost_derivatives P ht (fun i => (hp i).trans (le_add_of_nonneg_right (abs_nonneg _)))).2

/-- An additive parameter for the logarithm of the duration. -/
def logTime (t s : ℝ) := ∑' i, X.weight (t * exp s) i

theorem logTime_derivatives {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => X.weight t i * (-X.scaledEnergy t i)) (deriv (X.logTime t) 0) ∧
    HasSum (fun i => X.weight t i * ((X.scaledEnergy t i)^2 - X.scaledEnergy t i))
      (deriv (deriv (X.logTime t)) 0) := by
  let p i := -(X.energy i + X.offset)
  have he : (fun s => ∑' i, X.boosted p t s i) = X.logTime t := by
    funext s
    unfold logTime
    refine tsum_congr fun i => ?_
    simp only [boosted,weight,scaledEnergy,p]
    congr 1
    rw [← cosh_add_sinh]
    ring
  have hp (i : ι) : |p i| ≤ X.energy i + |X.offset| := by
    simpa only [p, abs_neg, abs_of_nonneg (X.nonneg i)] using abs_add_le (X.energy i) X.offset
  have hm := X.boost_derivatives p ht hp
  rw [he] at hm
  simpa only [p, scaledEnergy, mul_neg, neg_sq] using hm

lemma logTime_value (t : ℝ) : X.logTime t 0 = ∑' i, X.weight t i := by
  simp [logTime]

/-- Retain any summable part of the slack in the momentum cone. -/
theorem time_inequality_source (Y : Fin 3 → Section κ)
    (P : Fin 3 → ι → ℝ) (Q : Fin 3 → κ → ℝ)
    {t a G : ℝ} {y : Fin 3 → ℝ} (ht : 0 < t) (hy : ∀ l, 0 < y l) (ha : 0 ≤ a)
    (hp : ∀ l i, |P l i| ≤ X.energy i) (hq : ∀ l i, |Q l i| ≤ (Y l).energy i)
    (hc : ∀ l ξ, (∑' i, X.boosted (P l) t ξ i) =
      ∑' i, (Y l).boosted (Q l) (y l) ξ i)
    {d : ι → ℝ} {S : ℝ} (hd : HasSum (fun i => X.weight t i * d i) S)
    (he : ∀ i, a * (∑ l, (t * P l i)^2) + d i ≤ (X.scaledEnergy t i + G)^2) :
    let T := deriv (X.logTime t) 0
    let T₂ := deriv (deriv (X.logTime t)) 0
    let D := T + ∑ l, deriv ((Y l).logTime (y l)) 0
    a * D + S + 2 * G * T - G^2 * X.logTime t 0 ≤ T₂ + (4*a - 1) * T := by
  let R (l : Fin 3) := deriv (deriv (fun ξ => ∑' i, X.boosted (P l) t ξ i)) 0
  have hr (l : Fin 3) : deriv ((Y l).logTime (y l)) 0 ≤ R l := by
    have eq := funext (hc l)
    unfold R
    rw [eq]
    refine hasSum_le ?_ ((Y l).logTime_derivatives (hy l)).1
      ((Y l).boost_second _ (hy l) (hq l))
    intro j
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (y l * Q l j)]) (exp_pos _).le
  have hm := hasSum_sum (s := Finset.univ) (fun l _ =>
    (X.boost_second (P l) ht (hp l) : HasSum _ (R l)))
  have h₀ : HasSum (X.weight t) (X.logTime t 0) := by
    rw [X.logTime_value]
    exact (X.weight_summable ht).hasSum
  obtain ⟨h₁,h₂⟩ := X.logTime_derivatives ht
  have hb := hasSum_le (by
      intro i
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      have h := mul_le_mul_of_nonneg_left (he i) (show 0 ≤ X.weight t i from (exp_pos _).le)
      linarith only [h])
    ((hm.mul_left a).add hd) ((h₂.add (h₁.mul_left (3*a - 1 - 2*G))).add (h₀.mul_left (G^2)))
  dsimp only
  linarith only [hb, mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (s := Finset.univ) (fun l _ => hr l)) ha]

/-- The time inequality on a four-dimensional thermal box. The two
log-time derivatives on the first cut refer to one fixed spatial
spectrum. Changing the other periods uses three separate cuts.
The last assumption is a Euclidean momentum estimate after adding G
to the energy in time units. -/
theorem time_inequality (Y : Fin 3 → Section κ)
    (P : Fin 3 → ι → ℝ) (Q : Fin 3 → κ → ℝ)
    {t a G : ℝ} {y : Fin 3 → ℝ} (ht : 0 < t) (hy : ∀ l, 0 < y l) (ha : 0 ≤ a)
    (hp : ∀ l i, |P l i| ≤ X.energy i) (hq : ∀ l i, |Q l i| ≤ (Y l).energy i)
    (hc : ∀ l ξ, (∑' i, X.boosted (P l) t ξ i) =
      ∑' i, (Y l).boosted (Q l) (y l) ξ i)
    (he : ∀ i, a * (∑ l, (t * P l i)^2) ≤ (X.scaledEnergy t i + G)^2) :
    let T := deriv (X.logTime t) 0
    let T₂ := deriv (deriv (X.logTime t)) 0
    let D := T + ∑ l, deriv ((Y l).logTime (y l)) 0
    a * D + 2 * G * T - G^2 * X.logTime t 0 ≤ T₂ + (4*a - 1) * T := by
  simpa only [zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using
    X.time_inequality_source Y P Q ht hy ha hp hq hc (G := G) (d := fun _ => 0)
      (S := 0) (by simp) (fun i => by simpa using he i)

/-- The squared absolute ground energy survives even if no state
other than the designated ground state gives a positive surplus. -/
theorem time_ground (Y : Fin 3 → Section κ)
    (P : Fin 3 → ι → ℝ) (Q : Fin 3 → κ → ℝ)
    (i₀ : ι) {t a : ℝ} {y : Fin 3 → ℝ} (ht : 0 < t) (hy : ∀ l, 0 < y l) (ha : 0 ≤ a)
    (hp : ∀ l i, |P l i| ≤ X.energy i) (hq : ∀ l i, |Q l i| ≤ (Y l).energy i)
    (hc : ∀ l ξ, (∑' i, X.boosted (P l) t ξ i) =
      ∑' i, (Y l).boosted (Q l) (y l) ξ i)
    (hg : X.energy i₀ = 0) (ho : X.offset ≤ 0)
    (he : ∀ i, a * (∑ l, (t * P l i)^2) ≤ X.scaledEnergy t i ^ 2) :
    let T := deriv (X.logTime t) 0
    let T₂ := deriv (deriv (X.logTime t)) 0
    let D := T + ∑ l, deriv ((Y l).logTime (y l)) 0
    a * D + (t * X.offset)^2 ≤ T₂ + (4*a - 1) * T := by
  classical
  let d (i : ι) := if i = i₀ then (t * X.offset)^2 else 0
  have hd : HasSum (fun i => X.weight t i * d i) (X.weight t i₀ * (t * X.offset)^2) := by
    have hw : (fun i => X.weight t i * d i) =
        (fun i => if i = i₀ then X.weight t i₀ * (t * X.offset)^2 else 0) := by
      funext i
      by_cases h : i = i₀ <;> simp [h, d]
    rw [hw]
    exact hasSum_ite_eq _ _
  have hc' (i : ι) : a * (∑ l, (t * P l i)^2) + d i ≤ (X.scaledEnergy t i + 0)^2 := by
    by_cases h : i = i₀
    · subst i
      have hz (l) : P l i₀ = 0 := abs_nonpos_iff.mp ((hp l i₀).trans_eq hg)
      simp [d, scaledEnergy, hg, hz]
    · simpa [d, h] using he i
  have hs := X.time_inequality_source Y P Q ht hy ha hp hq hc hd hc'
  have hw : 1 ≤ X.weight t i₀ := by
    apply one_le_exp_iff.mpr
    simp only [scaledEnergy, hg, zero_add, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le ho
  dsimp only at hs ⊢
  linarith only [hs, mul_le_mul_of_nonneg_right hw (sq_nonneg (t * X.offset))]

end Section
end Mettapedia.QuantumTheory.YangMills.TransferDefect.Momentum
