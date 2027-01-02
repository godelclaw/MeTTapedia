import Mettapedia.QuantumTheory.YangMills.SU2WilsonBalancedCoverage
import Mettapedia.QuantumTheory.YangMills.SU2WilsonBalancedSource
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCurvature

/-!
# Volume-uniform Wilson entry for the positive support estimate

The fine links of one direction have two parity classes. No elementary
plaquette touches two distinct links in the same class. The larger
class therefore gives a bound for joint coverage of any set of
parallel links. All concentrations of the observations are allowed,
subject to the exact two-crossing condition.
-/

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Real

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonBalanced

open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedBlock (Field)
open WilsonLocalResponse (DependsOn)
open SU2BoundaryResponse (plaquetteTrace plaquetteTrace_local abs_plaquetteTrace_le)
open Mettapedia.ProbabilityTheory.RandomSupport (mass mass_le)

variable {n : ℕ}

private lemma incidence (e : Link 4 n) :
    ((univ.filter fun p : Plaquette 4 n => e ∈ support p).card : ℝ) ≤ 6 := by
  let f (l : Link 4 n) : ℝ := if l = e then 1 else 0
  have hn (l) : 0 ≤ f l := by
    unfold f
    split <;> norm_num
  have he (p : Plaquette 4 n) :
      (if e ∈ support p then (1:ℝ) else 0) ≤ ∑ i, f (linkAt p i) := by
    split
    next h =>
      obtain ⟨i,hi,hi'⟩ := mem_image.mp h
      simpa only [hi',f,↓reduceIte] using
        single_le_sum (s := univ) (f := fun i => f (linkAt p i)) (fun _ _ => hn _) hi
    next => exact sum_nonneg fun _ _ => hn _
  have hs := sum_le_sum (s := univ) (fun p _ => he p)
  rw [← sum_filter,SU2WilsonAveragedCurvature.sum_linkAt_total] at hs
  simpa [f] using hs

private lemma half_colour (S : Finset (Link 4 (doubleIndex n))) {μ : Fin 4}
    (h : ∀ i ∈ S, i.2 = μ) :
    ∃ T ⊆ S, S.card ≤ 2*T.card ∧ ∀ x ∈ T, ∀ y ∈ T, linkColour x = linkColour y := by
  let Z (l : Link 4 (doubleIndex n)) := siteParity l.1 = 0
  let : DecidablePred Z := fun _ => inferInstanceAs (Decidable (_ = (0 : ZMod 2)))
  have ha := card_filter_add_card_filter_not (s := S) Z
  by_cases hh : S.card ≤ 2*(S.filter Z).card
  · refine ⟨_,filter_subset Z S,hh,?_⟩
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact Prod.ext ((h _ hx).trans (h _ hy).symm) (Eq.trans hx' (Eq.symm hy'))
  · refine ⟨_,filter_subset (fun l => ¬ Z l) S,by omega,?_⟩
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have hu : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x = y := by decide
    exact Prod.ext ((h _ hx).trans (h _ hy).symm) (hu _ _ hx' hy')

private lemma parallel_mass {S : Finset (Link 4 (doubleIndex n))} {μ : Fin 4}
    (hS : ∀ i ∈ S, i.2 = μ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {w : Plaquette 4 (doubleIndex n) → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hp : ∀ i ∈ S, (1-r^2) * (∏ p with i ∈ support p, (1 + w p)) ≤ 1) :
    mass univ support w S ≤ r^S.card * ∏ p, (1 + w p) := by
  obtain ⟨T,ht,ht',hc⟩ := half_colour S hS
  have he : ∀ p : Plaquette 4 (doubleIndex n), p ∈ (univ : Finset (Plaquette 4 (doubleIndex n))) →
      ∀ i ∈ T, ∀ j ∈ T,
      i ∈ support p → j ∈ support p → i = j :=
    fun p _ i hi j hj hi' hj' => link_eq_of_colour_eq_of_mem_support p hi' hj' (hc _ hi _ hj)
  have hh := mass_le hw (sq_nonneg r) he (fun i hi => hp _ (ht hi))
  apply le_trans _ (hh.trans ?_)
  · unfold mass
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun A hA => mem_filter.mpr ⟨(mem_filter.mp hA).1,ht.trans (mem_filter.mp hA).2⟩
    · exact fun _ _ _ => prod_nonneg fun i _ => hw i
  · rw [← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr' ht')
      (prod_nonneg fun p _ => add_nonneg zero_le_one (hw p))


private def face (b : Plaquette 4 n → ℝ) (p : Plaquette 4 n) : C(Field n, ℝ) :=
  ⟨fun U => Real.exp (|b p| + (-b p) * plaquetteTrace p U) - 1, by fun_prop⟩

private lemma face_bounds (b : Plaquette 4 n → ℝ) (p : Plaquette 4 n) (U : Field n) :
    0 ≤ face b p U ∧ 1 + face b p U ≤ Real.exp (2 * |b p|) := by
  have ha : |(-b p) * plaquetteTrace p U| ≤ |b p| := by
    rw [abs_mul,abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_plaquetteTrace_le p U)
  have := abs_le.mp ha
  change 0 ≤ Real.exp _ - 1 ∧ 1 + (Real.exp _ - 1) ≤ _
  rw [sub_nonneg,Real.one_le_exp_iff,add_comm 1,sub_add_cancel,Real.exp_le_exp]
  constructor <;> linarith

variable {B : Finset (Link 4 (doubleIndex n))} {μ : Fin 4} {r : ℝ}
    {b : Plaquette 4 (doubleIndex n) → ℝ} {c : ℝ}
    {H : C(Field (doubleIndex n), ℝ)}

/-- Local entry condition only on the indicated bundle of parallel links.
The couplings off this bundle and the additive scalar are unrestricted. -/
theorem incident_entry (hB : ∀ i ∈ B, i.2 = μ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hb : ∀ i ∈ B, 1-r^2 ≤ Real.exp (-(∑ p with i ∈ support p, 2 * |b p|)))
    (hH : ∀ U, H U = Real.exp (source b U + c)) : Covered B r 1 H := by
  let a := Real.exp (c - ∑ p, |b p|)
  have ha : 0 < a := Real.exp_pos _
  let W (A : Finset (Plaquette 4 (doubleIndex n))) := a • (∏ p ∈ A, face b p)
  have hs (U) : H U = a * ∏ p, (1 + face b p U) := by
    have hu (p) : 1 + face b p U = Real.exp (|b p| + (-b p) * plaquetteTrace p U) := by
      simp only [face,ContinuousMap.coe_mk]
      ring
    simp only [hu,← Real.exp_sum,hH,a,← Real.exp_add,source,
      ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,sum_add_distrib]
    congr 1
    ring
  refine ⟨_,univ.powerset,fun A => A.biUnion support,W,?_,?_,?_,?_⟩
  · intro A _ U
    change 0 ≤ W A U
    simp only [W,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.prod_apply]
    exact mul_nonneg ha.le (prod_nonneg fun p _ => (face_bounds b p U).1)
  · intro A _ U V huv
    simp only [W,ContinuousMap.smul_apply,ContinuousMap.prod_apply]
    refine congrArg (a • ·) (prod_congr rfl fun p hp => ?_)
    have he := plaquetteTrace_local p U V
      (fun l hl => huv l (mem_biUnion.mpr ⟨p,hp,hl⟩))
    simp only [face,ContinuousMap.coe_mk,he]
  · ext U
    simp only [ContinuousMap.sum_apply,W,ContinuousMap.smul_apply,ContinuousMap.prod_apply,
      smul_eq_mul,hs,prod_one_add,mul_sum]
  intro S hS U
  have ht (i) (hi : i ∈ S) : (1-r^2) * (∏ p with i ∈ support p, (1 + face b p U)) ≤ 1 := by
    have hp (p) := face_bounds b p U
    have he : 0 ≤ 1-r^2 := by nlinarith
    refine (mul_le_mul_of_nonneg_left (prod_le_prod₀
      (fun p _ => add_nonneg zero_le_one (hp p).1) (fun p _ => (hp p).2)) he).trans ?_
    rw [← Real.exp_sum]
    exact (mul_le_mul_of_nonneg_right (hb _ (hS hi)) (Real.exp_pos _).le).trans_eq
      (by rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'])
  have ht' := parallel_mass (fun i hi => hB _ (hS hi)) hr hr'
    (fun p => (face_bounds b p U).1) ht
  simp only [W,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.prod_apply,← mul_sum,hs,one_mul]
  rw [mul_left_comm (r ^ S.card)]
  exact mul_le_mul_of_nonneg_left ht' ha.le


/-- The factor 12 is twice the sharp four-dimensional link incidence. -/
theorem wilson_entry (hB : ∀ i ∈ B, i.2 = μ) (hr : 0 ≤ r) (hr' : r ≤ 1) {β : ℝ}
    (hb : 1 - r^2 ≤ Real.exp (-(12 * |β|))) :
    Covered B r 1 (SU2WilsonAveragedBlock.wilsonDensity n β) := by
  refine incident_entry hB hr hr' ?_ (fine_exponent n β)
  intro i _
  refine hb.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [incidence i]) (abs_nonneg β)

def initialRate (β : ℝ) := Real.sqrt (1 - Real.exp (-(12 * |β|)))

lemma initialRate_nonneg (β : ℝ) : 0 ≤ initialRate β := Real.sqrt_nonneg _

theorem initialRate_sq (β : ℝ) :
    initialRate β ^ 2 = 1 - Real.exp (-(12 * |β|)) :=
  Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (mul_nonneg (by norm_num) (abs_nonneg β)))))

lemma initialRate_le (β : ℝ) : initialRate β ≤ 1 := by
  nlinarith only [initialRate_sq β,Real.exp_pos (-(12 * |β|))]

theorem initialRate_subcritical {β : ℝ} (hb : |β| < Real.log 2 / 12) :
    2 * initialRate β ^ 2 < 1 := by
  rw [initialRate_sq,Real.exp_neg]
  have h : Real.exp (12 * |β|) < 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mp (by linarith)
  have := one_div_lt_one_div_of_lt (Real.exp_pos _) h
  rw [one_div,one_div] at this
  linarith

variable (K : ∀ l, Observation l)

/-- Coverage of arbitrary collections of parallel edges under the
actual generated densities. The density includes the original vacuum. -/
theorem generated_cover (n j : ℕ) (β : ℝ) {B : Finset (Link 4 n)} {μ : Fin 4}
    (hB : ∀ i ∈ B, i.2 = μ) :
    Covered B (rate (initialRate β) (j+1)) 1
      (chain K n (j+1) (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β)) := by
  apply Covered.chain _ (initialRate_nonneg β) zero_le_one K
  exact wilson_entry (n := scaleIndex n j) (B := cone B (j+1))
    (cone_direction hB (j+1)) (initialRate_nonneg β) (initialRate_le β)
    (by rw [initialRate_sq,sub_sub_cancel])

theorem generated_compare (n j : ℕ) (β : ℝ) (e : Link 4 n) {V W : Field n}
    (hVW : ∀ l, l ≠ e → V l = W l) :
    (1-rate (initialRate β) (j+1)) *
      chain K n (j+1) (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β) V ≤
      chain K n (j+1) (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β) W := by
  have hh : ∀ i ∈ ({e} : Finset (Link 4 n)), i.2 = e.2 := by simp
  simpa only [mul_one] using (generated_cover K n j β hh).compare (mem_singleton_self e) hVW

/-- Only links of the mark in the iterated transverse crossing set
of e cost a factor. The activity r may be an upper bound common to
all couplings under consideration. -/
theorem marked_compare (n j : ℕ) {β : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hb : 1 - r^2 ≤ Real.exp (-(12 * |β|))) (e : Link 4 n) {V W : Field n}
    (hVW : ∀ l, l ≠ e → V l = W l)
    {E : Finset (Link 4 (doubleIndex (scaleIndex n j)))}
    {F : C(Field (doubleIndex (scaleIndex n j)), ℝ)} (hF : DependsOn E F) (hf : 0 ≤ F) :
    let m := ((cone {e} (j+1) : Finset (Link 4 (doubleIndex (scaleIndex n j)))) ∩ E).card
    (1-rate r (j+1) * (r^m)⁻¹) *
      chain K n (j+1) (F * SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β) V ≤
      chain K n (j+1) (F * SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β) W := by
  have hh : ∀ i ∈ ({e} : Finset (Link 4 n)), i.2 = e.2 := by simp
  have hw := wilson_entry (n := scaleIndex n j) (B := cone {e} (j+1))
    (cone_direction hh (j+1)) hr.le hr' hb
  have hc := Covered.chain (n := n) (B := {e}) (j := j+1) (hw.mark hr hr' hF hf)
    hr.le (by positivity) K
  exact hc.compare (mem_singleton_self e) hVW

open Filter Topology

theorem rate_tendsto_zero (hr : 0 ≤ r) (hs : 2*r^2 < 1) :
    Tendsto (rate r) atTop (𝓝 0) := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hs).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 7))
  have he (j) : rate r j = Real.sqrt ((2*r^2)^(7^j) / 2) := by
    rw [← rate_sq, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.sqrt_sq (rate_nonneg hr _)]
  rw [funext he]
  simpa only [zero_div,Real.sqrt_zero,Function.comp_def] using (hh.div_const 2).sqrt

theorem wilson_tendsto_zero {β : ℝ} (hb : |β| < Real.log 2 / 12) :
    Tendsto (rate (initialRate β)) atTop (𝓝 0) :=
  rate_tendsto_zero (initialRate_nonneg β) (initialRate_subcritical hb)

/-- Fix the coupling and error first. The same depth works for all
lattice sizes, terminal fields and admitted observation sequences. -/
theorem uniform_one_link {β ε : ℝ} (hb : |β| < Real.log 2 / 12) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ (n : ℕ) (K : ∀ l, Observation l)
      (e : Link 4 n) (V W : Field n), (∀ l, l ≠ e → V l = W l) →
      (1-ε) * chain K n (j+1) (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β) V ≤
        chain K n (j+1) (SU2WilsonAveragedBlock.wilsonDensity (scaleIndex n j) β) W := by
  have hh := (wilson_tendsto_zero hb).eventually (gt_mem_nhds hε)
  apply (tendsto_add_atTop_nat 1 |>.eventually hh).mono
  intro j hj n K e V W h
  have he : ∀ i ∈ ({e} : Finset (Link 4 n)), i.2 = e.2 := by simp
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (le_of_lt hj) 1)
    ((generated_cover K n j β he).nonneg V)).trans (generated_compare K n j β e h)

end Mettapedia.QuantumTheory.YangMills.SU2WilsonBalanced
