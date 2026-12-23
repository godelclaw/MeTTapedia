import Mettapedia.ProbabilityTheory.HellingerCycle
import Mettapedia.ProbabilityTheory.ConditionalMoments

/-!
# Recovering an amplitude after observation

A nonnegative kernel with unit row norms defines a pair law by its
pointwise square. The change in the four-cycle affinity under observation
controls the squared error of the amplitude recovered from the observed
density. The bound uses a diagonal majorant for the original kernel.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace Mettapedia.ProbabilityTheory.HellingerCycle

variable {X S V : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [TopologicalSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    [TopologicalSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

omit [SecondCountableTopology X] in
private lemma ci {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (h : Continuous f) : Integrable f μ :=
  ConditionalMoments.integrable_continuous μ ⟨_,h⟩

omit [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology X] in
@[local fun_prop] private lemma cavg {μ : Measure X} [IsProbabilityMeasure μ]
    {f : S → X → ℝ} (h : Continuous (Function.uncurry f)) :
    Continuous (fun s => ∫ x, f s x ∂μ) :=
  ConditionalMoments.continuous_integral_compact μ _ h

omit [SecondCountableTopology X] in
private lemma scalar_cs {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (cf : Continuous f) (cg : Continuous g) :
    (∫ x, f x * g x ∂μ) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h := observe (fun x => sq_nonneg (f x)) (fun x => sq_nonneg (g x))
    (μ := μ) (ci (cf.pow 2)) (ci (cg.pow 2))
  simpa only [Real.sqrt_sq (hf _), Real.sqrt_sq (hg _)] using h

/-- The product of two independently integrated factors. -/
private lemma pair_mul {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Continuous f) :
    (∫ p, f p.1 * f p.2 ∂μ.prod μ) = (∫ x, f x ∂μ) ^ 2 := by
  rw [integral_prod _ (ci (by fun_prop))]
  simp_rw [integral_const_mul, integral_mul_const, sq]

/-- At one posterior the mean square row error is at most twice
the deficit in the second moment of the row overlap. -/
lemma posterior_row {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure S} [IsProbabilityMeasure ν] {g : S × X → ℝ} {h : X → ℝ}
    (cg : Continuous g) (ch : Continuous h)
    (hg : ∀ s x, 0 ≤ g (s,x)) (hh : ∀ x, 0 ≤ h x)
    (ng : ∀ s, (∫ x, g (s,x)^2 ∂μ) = 1)
    (nh : (∫ x, h x ^ 2 ∂μ) = 1) :
    (∫ s, ∫ x, (g (s,x) - h x)^2 ∂μ ∂ν) ≤
    2 * ∫ p, (h p.1 * h p.2 - (∫ s, g (s,p.1) * g (s,p.2) ∂ν)) *
        (h p.1 * h p.2) ∂μ.prod μ := by
  let u (s : S) := ∫ x, g (s,x) * h x ∂μ
  have main (s : S) : (∫ x, (g (s,x) - h x)^2 ∂μ) ≤ 2 * (1 - u s ^ 2) := by
    have hu : 0 ≤ u s := integral_nonneg fun x => mul_nonneg (hg _ _) (hh _)
    have hv : u s ≤ 1 := by
      have h₀ := scalar_cs (μ := μ) (hg s) hh (by fun_prop) ch
      simpa only [ng, nh, Real.sqrt_one, mul_one] using h₀
    simp_rw [show ∀ x, (g (s,x) - h x)^2 =
      g (s,x)^2 + h x ^ 2 - 2 * (g (s,x) * h x) from fun x => by ring]
    rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop)),
      integral_add (ci (by fun_prop)) (ci (by fun_prop)), integral_const_mul, ng, nh]
    change 1 + 1 - 2 * u s ≤ _
    nlinarith only [mul_nonneg hu (sub_nonneg.mpr hv)]
  have cu : Continuous u := by unfold u; fun_prop
  refine (integral_mono (ci (by fun_prop)) (ci (by fun_prop)) main).trans_eq ?_
  simp_rw [sub_mul, ← integral_mul_const]
  rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop)),
    integral_integral_swap (ci (by fun_prop))]
  have first : (∫ p, h p.1 * h p.2 * (h p.1 * h p.2) ∂μ.prod μ) = 1 := by
    simp_rw [← sq, mul_pow]
    rw [pair_mul (f := fun x => h x ^ 2) (by fun_prop), nh, one_pow]
  have next (s : S) : (∫ p, g (s,p.1) * g (s,p.2) * (h p.1 * h p.2) ∂μ.prod μ) = u s ^ 2 := by
    simp_rw [mul_mul_mul_comm (g (s,_)) (g (s,_)) (h _) (h _)]
    exact pair_mul (f := fun x => g (s,x) * h x) (by fun_prop)
  simp_rw [first, next]
  rw [integral_const_mul, integral_sub (integrable_const _) (ci (by fun_prop))]
  simp

/-- Reconstructed row after forgetting the input under a posterior. -/
def amplitude (ν : Measure S) (g : S × X → ℝ) (x : X) :=
  Real.sqrt (∫ s, g (s,x)^2 ∂ν)

/-- Difference between the reconstructed row product and the true
row product averaged under the same posterior. -/
def defect (ν : Measure S) (g : S × X → ℝ) (p : X × X) :=
  amplitude ν g p.1 * amplitude ν g p.2 - ∫ s, g (s,p.1) * g (s,p.2) ∂ν

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology S] in
lemma amplitude_continuous (ν : Measure S) [IsProbabilityMeasure ν]
    {g : S × X → ℝ} (cg : Continuous g) :
    Continuous (amplitude ν g) := by unfold amplitude; fun_prop

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology S] in
lemma defect_continuous (ν : Measure S) [IsProbabilityMeasure ν]
    {g : S × X → ℝ} (cg : Continuous g) :
    Continuous (defect ν g) := by
  have := amplitude_continuous ν cg
  unfold defect
  fun_prop

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [SecondCountableTopology X] [SecondCountableTopology S] in
lemma defect_nonneg (ν : Measure S) [IsProbabilityMeasure ν]
    {g : S × X → ℝ} (cg : Continuous g) (hg : ∀ s x, 0 ≤ g (s,x)) (p : X × X) :
    0 ≤ defect ν g p :=
  sub_nonneg.mpr (scalar_cs (fun s => hg s p.1) (fun s => hg s p.2)
    (by fun_prop) (by fun_prop))

lemma amplitude_unit {μ : Measure X} [IsProbabilityMeasure μ]
    (ν : Measure S) [IsProbabilityMeasure ν]
    {g : S × X → ℝ} (cg : Continuous g) (ng : ∀ s, (∫ x, g (s,x)^2 ∂μ) = 1) :
    (∫ x, amplitude ν g x ^ 2 ∂μ) = 1 := by
  have pos (x : X) : 0 ≤ ∫ s, g (s,x)^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  simp_rw [amplitude, Real.sq_sqrt (pos _)]
  rw [integral_integral_swap (ci (by fun_prop))]
  simp [ng]

/-- Row error under an arbitrary posterior. The majorant separates
into a function of the input and one of the opposite endpoint. -/
theorem posterior_bound {μ : Measure X} [IsProbabilityMeasure μ]
    (ν : Measure S) [IsProbabilityMeasure ν]
    {g : S × X → ℝ} (cg : Continuous g) (hg : ∀ s x, 0 ≤ g (s,x))
    (ng : ∀ s, (∫ x, g (s,x)^2 ∂μ) = 1)
    {r : S → ℝ} {a : X → ℝ} (cr : Continuous r) (ca : Continuous a)
    (ha : ∀ x, 0 ≤ a x) (major : ∀ s x, g (s,x)^2 ≤ r s ^ 2 * a x ^ 2) :
    (∫ s, ∫ x, (g (s,x) - amplitude ν g x) ^ 2 ∂μ ∂ν) ≤
      2 * (Real.sqrt (∫ s, r s ^ 2 ∂ν) *
        Real.sqrt (∫ p, defect ν g p * (a p.1 * a p.2) ∂μ.prod μ)) := by
  let h := amplitude ν g
  let D := defect ν g
  have ch : Continuous h := amplitude_continuous ν cg
  have cd : Continuous D := defect_continuous ν cg
  have hd : ∀ p, 0 ≤ D p := defect_nonneg ν cg hg
  have hh (x : X) : 0 ≤ h x := Real.sqrt_nonneg _
  have nh : (∫ x, h x ^ 2 ∂μ) = 1 := amplitude_unit ν cg ng
  let m := ∫ s, r s ^ 2 ∂ν
  have hm : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  have cap (x : X) : h x ≤ Real.sqrt m * a x := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (ha x))
    rw [mul_pow, Real.sq_sqrt hm]
    unfold h amplitude m
    rw [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)), ← integral_mul_const]
    have c₁ : Continuous fun s : S => g (s,x)^2 := by fun_prop
    exact integral_mono (ci c₁) (ci (by fun_prop)) (fun s => major s x)
  let u := ∫ p, D p * (h p.1 * h p.2) ∂μ.prod μ
  have hu : 0 ≤ u := integral_nonneg fun p => mul_nonneg (hd p) (mul_nonneg (hh _) (hh _))
  have h₁ : u ≤ 1 := by
    have cap' (p : X × X) : D p ≤ h p.1 * h p.2 :=
      sub_le_self _ (integral_nonneg fun s => mul_nonneg (hg _ _) (hg _ _))
    refine le_trans (b := ∫ p, h p.1 ^ 2 * h p.2 ^ 2 ∂μ.prod μ)
      (integral_mono (ci (by fun_prop)) (ci (by fun_prop)) (fun p => ?_)) ?_
    · rw [← mul_pow, sq]
      exact mul_le_mul_of_nonneg_right (cap' p) (mul_nonneg (hh _) (hh _))
    · rw [pair_mul (f := fun x => h x ^ 2) (by fun_prop), nh, one_pow]
  have h₂ : u ≤ m * ∫ p, D p * (a p.1 * a p.2) ∂μ.prod μ := by
    rw [← integral_const_mul]
    refine integral_mono (ci (by fun_prop)) (ci (by fun_prop)) fun p => ?_
    have aux := mul_le_mul (cap p.1) (cap p.2) (hh _) ((hh _).trans (cap _))
    rw [mul_mul_mul_comm (Real.sqrt m), ← sq, Real.sq_sqrt hm] at aux
    rw [mul_left_comm m]
    exact mul_le_mul_of_nonneg_left aux (hd _)
  refine (posterior_row cg ch hg hh ng nh).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  change u ≤ Real.sqrt m * _
  rw [← Real.sqrt_mul hm]
  exact Real.le_sqrt_of_sq_le (le_trans (by nlinarith only [hu,h₁] : u ^ 2 ≤ u) h₂)

omit [CompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology S] in
private lemma cposterior {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    [CompactSpace R] {τ : Measure S} [IsProbabilityMeasure τ]
    {P : V → Measure S} {w : V × S → ℝ} (cw : Continuous w)
    (posterior : ∀ v (f : S → ℝ), Continuous f →
      (∫ s, f s ∂P v) = ∫ s, w (v,s) * f s ∂τ)
    {v : R → V} (cv : Continuous v) {f : R → S → ℝ} (cf : Continuous (Function.uncurry f)) :
    Continuous (fun r => ∫ s, f r s ∂P (v r)) := by
  have eq (r : R) : (∫ s, f r s ∂P (v r)) = ∫ s, w (v r,s) * f r s ∂τ :=
    posterior _ _ (cf.comp (continuous_const.prodMk continuous_id))
  simp_rw [eq]
  apply cavg
  exact (cw.comp ((cv.comp continuous_fst).prodMk continuous_snd)).mul cf

omit [SecondCountableTopology X] in
private lemma cs_mean {μ : Measure X} [IsProbabilityMeasure μ] {a b d : X → ℝ}
    (ca : Continuous a) (cb : Continuous b) (cd : Continuous d)
    (hb : ∀ x, 0 ≤ b x) (le : ∀ x, b x ≤ a x) (hd : ∀ x, 0 ≤ d x) :
    (∫ x, (a x - b x) * d x ∂μ) ≤
      Real.sqrt ((∫ x, a x ^ 2 ∂μ) - ∫ x, b x ^ 2 ∂μ) * Real.sqrt (∫ x, d x ^ 2 ∂μ) := by
  exact (scalar_cs (fun x => sub_nonneg.mpr (le x)) hd (ca.sub cb) cd).trans
    (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (loss hb le (ci (by fun_prop)) (ci (by fun_prop))))
      (Real.sqrt_nonneg _))

/-- The Gram kernel before observation of the input. -/
def before (τ : Measure S) (g : S × X → ℝ) (p : X × X) :=
  ∫ s, g (s,p.1) * g (s,p.2) ∂τ

/-- The Gram kernel of the rows reconstructed after observation. -/
def after (ν : Measure V) (P : V → Measure S) (g : S × X → ℝ) (p : X × X) :=
  ∫ v, amplitude (P v) g p.1 * amplitude (P v) g p.2 ∂ν

/-- The squared error is averaged over the true posterior. In the symmetric
case one can take both majorants to be square roots of the diagonal
of a positive semidefinite kernel. -/
theorem recovery {μ : Measure X} [IsProbabilityMeasure μ]
    {τ : Measure S} [IsProbabilityMeasure τ] {ν : Measure V} [IsProbabilityMeasure ν]
    (P : V → Measure S) [∀ v, IsProbabilityMeasure (P v)]
    {w : V × S → ℝ} (cw : Continuous w)
    (posterior : ∀ v (f : S → ℝ), Continuous f →
      (∫ s, f s ∂P v) = ∫ s, w (v,s) * f s ∂τ)
    (prior : ∀ f : S → ℝ, Continuous f → (∫ v, ∫ s, f s ∂P v ∂ν) = ∫ s, f s ∂τ)
    {g : S × X → ℝ} (cg : Continuous g) (hg : ∀ s x, 0 ≤ g (s,x))
    (ng : ∀ s, (∫ x, g (s,x)^2 ∂μ) = 1)
    {r : S → ℝ} {a : X → ℝ} (cr : Continuous r) (ca : Continuous a)
    (ha : ∀ x, 0 ≤ a x) (major : ∀ s x, g (s,x)^2 ≤ r s ^ 2 * a x ^ 2) :
    (∫ v, ∫ s, ∫ x, (g (s,x) - amplitude (P v) g x) ^ 2 ∂μ ∂P v ∂ν) ≤
      2 * (Real.sqrt (∫ s, r s ^ 2 ∂τ) * Real.sqrt
        (Real.sqrt ((∫ p, after ν P g p ^ 2 ∂μ.prod μ) - ∫ p, before τ g p ^ 2 ∂μ.prod μ) *
          (∫ x, a x ^ 2 ∂μ))) := by
  let M (v : V) := ∫ s, r s ^ 2 ∂P v
  let A (p : X × X) := a p.1 * a p.2
  let N (v : V) := ∫ p, defect (P v) g p * A p ∂μ.prod μ
  have cM : Continuous M :=
    cposterior cw posterior (v := id) continuous_id
      (f := fun _ s => r s ^ 2) (by fun_prop)
  have cA : Continuous A := by unfold A; fun_prop
  have hA (p : X × X) : 0 ≤ A p := mul_nonneg (ha _) (ha _)
  have ch : Continuous (fun p : V × X => amplitude (P p.1) g p.2) :=
    Real.continuous_sqrt.comp (cposterior cw posterior (v := Prod.fst) continuous_fst
      (f := fun p s => g (s,p.2) ^ 2) (by fun_prop))
  have cb : Continuous (fun p : V × (X × X) => before (P p.1) g p.2) :=
    cposterior cw posterior (v := Prod.fst) continuous_fst
      (f := fun (p : V × (X × X)) s => g (s,p.2.1) * g (s,p.2.2)) (by fun_prop)
  have cD : Continuous (fun p : V × (X × X) => defect (P p.1) g p.2) :=
    ((ch.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      (ch.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).sub cb
  have cN : Continuous N :=
    cavg (μ := μ.prod μ) (f := fun v p => defect (P v) g p * A p)
      (cD.mul (cA.comp continuous_snd))
  have hN (v : V) : 0 ≤ N v :=
    integral_nonneg fun p => mul_nonneg (defect_nonneg (P v) cg hg p) (hA p)
  have cErr : Continuous (fun v => ∫ s, ∫ x, (g (s,x) - amplitude (P v) g x)^2 ∂μ ∂P v) := by
    refine cposterior cw posterior (v := id) continuous_id
      (f := fun v s => ∫ x, (g (s,x) - amplitude (P v) g x)^2 ∂μ) ?_
    apply cavg (f := fun p : V × S => fun x => (g (p.2,x) - amplitude (P p.1) g x)^2)
    exact ((cg.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).sub
      (ch.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).pow 2
  refine le_trans (b := ∫ v, 2 * (Real.sqrt (M v) * Real.sqrt (N v)) ∂ν)
    (integral_mono (ci cErr) (ci (by fun_prop))
      (fun v => posterior_bound (P v) cg hg ng cr ca ha major)) ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((observe (fun v => show 0 ≤ M v from
    integral_nonneg fun _ => sq_nonneg _) hN (ci cM) (ci cN)).trans ?_) (by norm_num)
  rw [show (∫ v, M v ∂ν) = ∫ s, r s ^ 2 ∂τ from prior _ (cr.pow 2)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  have cB : Continuous (before τ g) := by unfold before; fun_prop
  have cH : Continuous (after ν P g) := by
    unfold after
    apply cavg
    exact (ch.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).mul
      (ch.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have diff (p : X × X) : (∫ v, defect (P v) g p ∂ν) = after ν P g p - before τ g p := by
    have c₁ : Continuous (fun v => amplitude (P v) g p.1 * amplitude (P v) g p.2) :=
      (ch.comp (continuous_id.prodMk continuous_const)).mul
        (ch.comp (continuous_id.prodMk continuous_const))
    have c₂ : Continuous (fun v => ∫ s, g (s,p.1) * g (s,p.2) ∂P v) :=
      cb.comp (continuous_id.prodMk continuous_const)
    unfold defect after before
    rw [integral_sub (ci c₁) (ci c₂), prior _ (by fun_prop)]
  have nonneg (p : X × X) : 0 ≤ before τ g p := integral_nonneg fun _ => mul_nonneg (hg _ _) (hg _ _)
  have le (p : X × X) : before τ g p ≤ after ν P g p := by
    rw [← sub_nonneg, ← diff]
    exact integral_nonneg fun v => defect_nonneg (P v) cg hg p
  unfold N
  rw [integral_integral_swap (ci (cD.mul (cA.comp continuous_snd)))]
  simp_rw [integral_mul_const, diff]
  refine (cs_mean cH cB cA nonneg le hA).trans_eq ?_
  have fact : (∫ p, A p ^ 2 ∂μ.prod μ) = (∫ x, a x ^ 2 ∂μ)^2 := by
    simp_rw [A, mul_pow]
    exact pair_mul (f := fun x => a x ^ 2) (by fun_prop)
  rw [fact, Real.sqrt_sq (integral_nonneg (fun _ => sq_nonneg _))]

omit [SecondCountableTopology X] in
private lemma rms_error {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (cf : Continuous f) (hf : ∀ x, 0 ≤ f x) (m : ℝ) :
    (∫ x, (f x - Real.sqrt (∫ y, f y ^ 2 ∂μ)) ^ 2 ∂μ) ≤ 2 * ∫ x, (f x - m) ^ 2 ∂μ := by
  let r := Real.sqrt (∫ y, f y ^ 2 ∂μ)
  let u := ∫ x, f x ∂μ
  have hr : r ^ 2 = ∫ y, f y ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
  have hu : 0 ≤ u := integral_nonneg hf
  have h : u ≤ r := by
    have := scalar_cs (μ := μ) hf (fun _ => zero_le_one) cf continuous_const
    simpa [r,u] using this
  have err (c : ℝ) : (∫ x, (f x - c)^2 ∂μ) = r^2 - 2*u*c + c^2 := by
    simp_rw [sub_sq]
    rw [integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      integral_sub (ci (by fun_prop)) (ci (by fun_prop)), integral_mul_const,
      integral_const_mul, integral_const, probReal_univ, one_smul, hr]
  change (∫ x, (f x - r) ^ 2 ∂μ) ≤ _
  rw [err, err]
  nlinarith only [sq_nonneg (m-u), mul_nonneg hu (sub_nonneg.mpr h)]

/-- On each pair of independent posterior draws, two one-sided
predictions pay for the error in the square root of the pair density. -/
theorem two_sided {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure S} [IsProbabilityMeasure ν] {g : S × X → ℝ}
    (cg : Continuous g) (hg : ∀ p, 0 ≤ g p)
    {a : X → ℝ} {b : S → ℝ} (ca : Continuous a) (cb : Continuous b) :
    (∫ p, (g p - Real.sqrt (∫ q, g q ^ 2 ∂ν.prod μ))^2 ∂ν.prod μ) ≤
      2 * ((∫ p, (g p - a p.2)^2 ∂ν.prod μ) + ∫ p, (g p - b p.1)^2 ∂ν.prod μ) := by
  let m := ∫ s, b s ∂ν
  have zero : (∫ p, (a p.2 - m) * (b p.1 - m) ∂ν.prod μ) = 0 := by
    rw [integral_prod _ (ci (by fun_prop))]
    simp_rw [integral_mul_const, integral_const_mul]
    rw [integral_sub (ci cb) (integrable_const _), integral_const, probReal_univ, one_smul]
    simp [m]
  refine (rms_error cg hg m).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← integral_add (f := fun p : S × X => (g p - a p.2)^2)
    (ci (by fun_prop)) (ci (by fun_prop))]
  calc
    _ ≤ ∫ p, ((g p - a p.2)^2 + (g p - b p.1)^2) + 2 * ((a p.2 - m) * (b p.1 - m))
          ∂ν.prod μ := by
      refine integral_mono (ci (by fun_prop)) (ci (by fun_prop)) fun p => ?_
      nlinarith only [sq_nonneg (g p - a p.2 - b p.1 + m)]
    _ = _ := by
      rw [integral_add (ci (by fun_prop)) (ci (by fun_prop)), integral_const_mul, zero,
        mul_zero, add_zero]

/-- Passing directly to square-root densities in the comparison between
an open record and a cyclic pair avoids a second square-root loss. -/
lemma geometric_mean_error {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt (u*v) - w)^2 ≤ (u-w)^2 + (v-w)^2 := by
  have bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      x ≤ Real.sqrt (x*y) ∧ Real.sqrt (x*y) ≤ y :=
    ⟨Real.le_sqrt_of_sq_le (by simpa only [sq] using mul_le_mul_of_nonneg_left hxy hx),
     (Real.sqrt_le_iff).mpr ⟨hx.trans hxy, by
      simpa only [sq] using mul_le_mul_of_nonneg_right hxy (hx.trans hxy)⟩⟩
  rcases le_total u v with h | h
  · obtain ⟨lo,hi⟩ := bounds hu h
    nlinarith only [sq_nonneg (u+v-w-Real.sqrt (u*v)),
      mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  · rw [mul_comm u v]
    obtain ⟨lo,hi⟩ := bounds hv h
    nlinarith only [sq_nonneg (v+u-w-Real.sqrt (v*u)),
      mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

omit [MeasurableSpace V] [BorelSpace V] in
private lemma cpair {μ : Measure X} [IsProbabilityMeasure μ]
    {P : V → Measure X} [∀ v, IsProbabilityMeasure (P v)]
    {w : V × X → ℝ} (cw : Continuous w)
    (posterior : ∀ v (f : X → ℝ), Continuous f →
      (∫ x, f x ∂P v) = ∫ x, w (v,x) * f x ∂μ)
    {F : (V × V) × X × X → ℝ} (cf : Continuous F) :
    Continuous (fun p : V × V => ∫ q, F (p,q) ∂(P p.1).prod (P p.2)) := by
  have eq (p : V × V) : (∫ q, F (p,q) ∂(P p.1).prod (P p.2)) =
      ∫ x, ∫ y, F (p,x,y) ∂P p.2 ∂P p.1 := integral_prod _ (ci (by fun_prop))
  simp_rw [eq]
  apply cposterior cw posterior (v := Prod.fst) continuous_fst
    (f := fun p x => ∫ y, F (p,x,y) ∂P p.2)
  exact cposterior cw posterior (v := fun p : (V × V) × X => p.1.2) (by fun_prop)
    (f := fun p y => F (p.1,p.2,y)) (by fun_prop)

/-- A single change in four-cycle affinity controls simultaneous
reconstruction at both ends of a symmetric kernel. -/
theorem pair_recovery {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure V} [IsProbabilityMeasure ν]
    (P : V → Measure X) [∀ v, IsProbabilityMeasure (P v)]
    {w : V × X → ℝ} (cw : Continuous w)
    (posterior : ∀ v (f : X → ℝ), Continuous f →
      (∫ x, f x ∂P v) = ∫ x, w (v,x) * f x ∂μ)
    (prior : ∀ f : X → ℝ, Continuous f → (∫ v, ∫ x, f x ∂P v ∂ν) = ∫ x, f x ∂μ)
    {g : X × X → ℝ} (cg : Continuous g) (hg : ∀ p, 0 ≤ g p)
    (symm : ∀ x y, g (x,y) = g (y,x)) (ng : ∀ s, (∫ x, g (s,x)^2 ∂μ) = 1)
    {a : X → ℝ} (ca : Continuous a) (ha : ∀ x, 0 ≤ a x)
    (major : ∀ x y, g (x,y)^2 ≤ a x ^ 2 * a y ^ 2) :
    (∫ p, ∫ q, (g q - Real.sqrt (∫ z, g z ^ 2 ∂(P p.1).prod (P p.2))) ^ 2
      ∂(P p.1).prod (P p.2) ∂ν.prod ν) ≤
      8 * (∫ x, a x ^ 2 ∂μ) * Real.sqrt (Real.sqrt
        ((∫ p, after ν P g p ^ 2 ∂μ.prod μ) - ∫ p, before μ g p ^ 2 ∂μ.prod μ)) := by
  let L (p : V × V) := ∫ q, (g q - amplitude (P p.1) g q.2)^2 ∂(P p.1).prod (P p.2)
  have ch : Continuous (fun p : V × X => amplitude (P p.1) g p.2) :=
    Real.continuous_sqrt.comp (cposterior cw posterior (v := Prod.fst) continuous_fst
      (f := fun p s => g (s,p.2) ^ 2) (by fun_prop))
  have cL : Continuous L :=
    cpair cw posterior (F := fun u => (g u.2 - amplitude (P u.1.1) g u.2.2)^2)
      (((cg.comp continuous_snd).sub (ch.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)))).pow 2)
  have left (v : V) : (∫ w', L (v,w') ∂ν) =
      ∫ x, ∫ y, (g (x,y) - amplitude (P v) g y)^2 ∂μ ∂P v := by
    let F (y : X) := ∫ x, (g (x,y) - amplitude (P v) g y)^2 ∂P v
    have chv := amplitude_continuous (P v) cg
    have cF : Continuous F := by unfold F; fun_prop
    have he (w' : V) : L (v,w') = ∫ y, F y ∂P w' :=
      integral_prod_symm _ (ci (by fun_prop))
    simp_rw [he]
    rw [prior F cF]
    exact integral_integral_swap (ci (by fun_prop))
  have one := recovery P cw posterior prior cg (fun x y => hg (x,y)) ng ca ca ha major
  rw [← show (∫ p, L p ∂ν.prod ν) = _ from
    (integral_prod _ (ci cL)).trans (integral_congr_ae (.of_forall left))] at one
  have both (p : V × V) :
      (∫ q, (g q - Real.sqrt (∫ z, g z ^ 2 ∂(P p.1).prod (P p.2))) ^ 2
        ∂(P p.1).prod (P p.2)) ≤ 2 * (L p + L p.swap) := by
    have flip : L p.swap =
        ∫ q, (g q - amplitude (P p.2) g q.1)^2 ∂(P p.1).prod (P p.2) := by
      unfold L
      rw [← integral_prod_swap]
      refine integral_congr_ae (.of_forall fun q => ?_)
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [show g q.swap = g q from symm _ _]
    rw [flip]
    exact two_sided cg hg (amplitude_continuous (P p.1) cg) (amplitude_continuous (P p.2) cg)
  have cR : Continuous (fun p => L (Prod.swap p)) := cL.comp continuous_swap
  have cQ : Continuous (fun p : V × V => ∫ z, g z ^ 2 ∂(P p.1).prod (P p.2)) :=
    cpair cw posterior (F := fun u => g u.2 ^ 2) (by fun_prop)
  have cE : Continuous (fun p : V × V => ∫ q,
      (g q - Real.sqrt (∫ z, g z ^ 2 ∂(P p.1).prod (P p.2))) ^ 2 ∂(P p.1).prod (P p.2)) :=
    cpair cw posterior (F := fun u => (g u.2 - Real.sqrt
      (∫ z, g z ^ 2 ∂(P u.1.1).prod (P u.1.2))) ^ 2)
      (((cg.comp continuous_snd).sub (Real.continuous_sqrt.comp (cQ.comp continuous_fst))).pow 2)
  refine (integral_mono (ci cE) (ci (by fun_prop)) both).trans ?_
  rw [integral_const_mul, integral_add (ci cL) (ci cR), integral_prod_swap]
  rw [Real.sqrt_mul (Real.sqrt_nonneg _), mul_left_comm (Real.sqrt (∫ x, a x ^ 2 ∂μ)),
    ← sq, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at one
  linarith only [one]

end Mettapedia.ProbabilityTheory.HellingerCycle
