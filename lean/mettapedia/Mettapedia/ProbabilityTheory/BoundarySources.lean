import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# Exponential sources with a boundary charge

A common random threshold extends estimates tested on regions to a
spatial weight. A charge for cutting a neighborhood is multiplied by
the oscillation of the weight there. A charge for merely touching it
is multiplied by the local maximum. The proof uses a finite mixture,
and works on a general measure space.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical

namespace Mettapedia.ProbabilityTheory.BoundarySources

/-- A finite analogue of a uniform threshold on the specified levels. -/
theorem threshold (s : Finset ℝ) (hs : ∀ t ∈ s, 0 ≤ t) :
    ∃ p : ℝ → ℝ, (∀ t ∈ s, 0 ≤ p t) ∧
      (∀ t ∈ s, ∑ u ∈ s with u ≤ t, p u = t) ∧
      (∀ t : ℝ, 0 ≤ t → ∑ u ∈ s with u ≤ t, p u ≤ t) := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | insert a s h ih =>
    rw [forall_mem_insert] at hs
    obtain ⟨p,hp,he,hu⟩ := ih hs.2
    have ha : a ∉ s := fun ha => (h a ha).false
    have hsum : ∑ u ∈ s, p u ≤ a := by
      have hh := hu a hs.1
      rwa [filter_true_of_mem (fun u hu => (h u hu).le)] at hh
    let q := Function.update p a (a - ∑ u ∈ s, p u)
    have hq (u) (hu : u ∈ s) : q u = p u := Function.update_of_ne (h u hu).ne _ _
    have htotal : ∑ u ∈ insert a s, q u = a := by
      rw [sum_insert ha,sum_congr (s₂ := s) (g := p) rfl hq]
      simp [q]
    have hlt (t : ℝ) (ht : t < a) :
        ∑ u ∈ insert a s with u ≤ t, q u = ∑ u ∈ s with u ≤ t, p u := by
      rw [filter_insert,ite_eq_right ht.not_ge]
      exact sum_congr rfl fun u hu => hq u (mem_filter.mp hu).1
    have hge (t : ℝ) (ht : a ≤ t) :
        ∑ u ∈ insert a s with u ≤ t, q u = a := by
      rw [filter_true_of_mem ((forall_mem_insert a s (fun x => x ≤ t)).mpr
        ⟨ht,fun u hu => (h u hu).le.trans ht⟩)]
      exact htotal
    refine ⟨q,?_,?_,?_⟩
    · rw [forall_mem_insert]
      exact ⟨by simpa [q] using sub_nonneg.mpr hsum,fun u hu => hq u hu ▸ hp u hu⟩
    · rw [forall_mem_insert]
      exact ⟨hge a le_rfl,
        fun u hu => (hlt u (h u hu)).trans (he u hu)⟩
    · intro t ht
      rcases lt_or_ge t a with hta | hta
      · exact le_trans (hlt t hta).le (hu t ht)
      · exact le_trans (hge t hta).le hta

variable {ι Ω : Type*} [Fintype ι]

def touches (N B : Finset ι) : Prop := ∃ i ∈ N, i ∈ B

def cuts (N B : Finset ι) : Prop := touches N B ∧ ∃ i ∈ N, i ∉ B

def term (N : ι → Finset ι) (f b h : ι → ℝ) (B : Finset ι) (i : ι) :=
  (if i ∈ B then f i else 0) - (if cuts (N i) B then b i else 0) -
    (if touches (N i) B then h i else 0)

def above (w : ι → ℝ) (t : ℝ) := univ.filter fun i => t ≤ w i


theorem term_le {N : ι → Finset ι} {w lo hi : ι → ℝ} (f b h : ι → ℝ)
    {s : Finset ℝ} {p : ℝ → ℝ}
    (hp : ∀ t ∈ s, 0 ≤ p t) (he : ∀ t ∈ s, ∑ u ∈ s with u ≤ t, p u = t)
    (hu : ∀ t : ℝ, 0 ≤ t → ∑ u ∈ s with u ≤ t, p u ≤ t) (i : ι)
    (hw : w i ∈ s) (hl : lo i ∈ s) (hh : 0 ≤ hi i) (hlh : lo i ≤ hi i)
    (hN : ∀ j ∈ N i, lo i ≤ w j ∧ w j ≤ hi i)
    (hb : 0 ≤ b i) (hc : 0 ≤ h i) :
    w i * f i - (hi i-lo i) * b i - hi i * h i ≤
      ∑ t ∈ s, p t * term N f b h (above w t) i := by
  have ha (t) (ht : touches (N i) (above w t)) : t ≤ hi i := by
    obtain ⟨j,hj,hjt⟩ := ht
    exact (mem_filter.mp hjt).2.trans (hN j hj).2
  have hcut (t) (ht : cuts (N i) (above w t)) : lo i < t := by
    obtain ⟨j,hj,hjt⟩ := ht.2
    exact lt_of_le_of_lt (hN j hj).1 (lt_of_not_ge fun e =>
      hjt (mem_filter.mpr ⟨mem_univ _,e⟩))
  have hs : ∑ t ∈ s with cuts (N i) (above w t), p t ≤ hi i - lo i := by
    rw [le_sub_iff_add_le,← he _ hl]
    refine le_trans ?_ (hu _ hh)
    rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    by_cases hm : cuts (N i) (above w t)
    · rw [ite_eq_left hm,ite_eq_right (hcut t hm).not_ge,ite_eq_left (ha t hm.1),add_zero]
    · rw [ite_eq_right hm,zero_add]
      split
      · next h0 => rw [ite_eq_left (h0.trans hlh)]
      · split <;> first | exact le_rfl | exact hp t ht
  have ht : ∑ t ∈ s with touches (N i) (above w t), p t ≤ hi i := by
    refine le_trans ?_ (hu _ hh)
    exact sum_le_sum_of_subset_of_nonneg
      (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,ha t (mem_filter.mp ht).2⟩)
      fun t ht _ => hp t (mem_filter.mp ht).1
  have hf : ∑ t ∈ s with i ∈ above w t, p t = w i := by
    simpa [above] using he _ hw
  simp only [term,mul_sub,sum_sub_distrib,mul_ite,mul_zero,← sum_filter,← sum_mul,hf]
  exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hs hb))
    (mul_le_mul_of_nonneg_right ht hc)

variable [MeasurableSpace Ω]

/-- Passing from integral sources to a convex combination of exponents
also proves integrability of any measurable exponential below it. -/
theorem mixture (μ : Measure Ω) (s : Finset ℝ) (p : ℝ → ℝ)
    (hp : ∀ t ∈ s, 0 ≤ p t) (h1 : ∑ t ∈ s, p t = 1)
    (G : ℝ → Ω → ℝ) (g : Ω → ℝ)
    (hi : ∀ t ∈ s, Integrable (fun x => exp (G t x)) μ)
    (hb : ∀ t ∈ s, (∫ x, exp (G t x) ∂μ) ≤ 1) (hm : Measurable g)
    (he : ∀ x, g x ≤ ∑ t ∈ s, p t * G t x) :
    Integrable (fun x => exp (g x)) μ ∧ (∫ x, exp (g x) ∂μ) ≤ 1 := by
  have hl (x : Ω) : exp (g x) ≤ ∑ t ∈ s, p t * exp (G t x) := by
    refine (exp_le_exp.mpr (he x)).trans ?_
    simpa only [smul_eq_mul] using convexOn_exp.map_sum_le (p := fun t => G t x)
      hp h1 (fun _ _ => Set.mem_univ _)
  have hc := integrable_finsetSum s (fun t ht => (hi t ht).const_mul (p t))
  have hd : Integrable (fun x => exp (g x)) μ :=
    hc.mono' hm.exp.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact hl x)
  refine ⟨hd,(integral_mono hd hc hl).trans ?_⟩
  rw [integral_finsetSum _ (fun t ht => (hi t ht).const_mul _),← h1]
  simp_rw [integral_const_mul]
  exact sum_le_sum fun t ht => mul_le_of_le_one_right (hp _ ht) (hb _ ht)


/-- The oscillation price applies to arbitrary neighborhoods and
nonnegative, possibly unbounded random charges. The source can have
either sign. The effects of cutting and touching are kept separate. -/
theorem weighted (μ : Measure Ω) (N : ι → Finset ι) (f b : Ω → ι → ℝ)
    (h w lo hi : ι → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (hl : ∀ i, lo i ∈ Set.Icc (0:ℝ) 1)
    (hlh : ∀ i, lo i ≤ hi i) (hN : ∀ i, ∀ j ∈ N i, lo i ≤ w j ∧ w j ≤ hi i)
    (hb : ∀ x i, 0 ≤ b x i) (hc : ∀ i, 0 ≤ h i)
    (hInt : ∀ B, Integrable (fun x => exp (∑ i, term N (f x) (b x) h B i)) μ)
    (hBound : ∀ B, (∫ x, exp (∑ i, term N (f x) (b x) h B i) ∂μ) ≤ 1)
    {g : Ω → ℝ} (hm : Measurable g)
    (hg : ∀ x, g x ≤ ∑ i, (w i * f x i - (hi i-lo i) * b x i - hi i * h i)) :
    Integrable (fun x => exp (g x)) μ ∧ (∫ x, exp (g x) ∂μ) ≤ 1 := by
  let s := insert 1 (univ.image w ∪ univ.image lo)
  have hc' (t) (ht : t ∈ s) : t ∈ Set.Icc (0:ℝ) 1 := by
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨zero_le_one,le_rfl⟩
    rcases mem_union.mp ht with hu|hu
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact hw i
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact hl i
  obtain ⟨p,hp,he,hu⟩ := threshold s fun t ht => (hc' t ht).1
  have h1 := he 1 (mem_insert_self _ _)
  rw [filter_true_of_mem (fun t ht => (hc' t ht).2)] at h1
  refine mixture μ s p hp h1 (fun t x => ∑ i, term N (f x) (b x) h (above w t) i) g
    (fun _ _ => hInt _) (fun _ _ => hBound _) hm ?_
  intro x
  simp_rw [mul_sum]
  rw [sum_comm]
  exact (hg x).trans (sum_le_sum fun i _ =>
    term_le (w := w) (lo := lo) (hi := hi) (f x) (b x) h hp he hu i
      (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
      (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
      ((hl i).1.trans (hlh i)) (hlh i) (hN i) (hb x i) (hc i))

/-- A slowly varying weight absorbs the boundary term. The price for
touching a prescribed defect uses only its local upper weight. -/
theorem absorb (μ : Measure Ω) (N : ι → Finset ι) (D : Ω → ι → ℝ)
    (a h w : ι → ℝ) (t A l u : ℝ)
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hl : l ∈ Set.Icc (0:ℝ) 1) (hu : 1 ≤ u)
    (hN : ∀ i, ∀ j ∈ N i, l*w i ≤ w j ∧ w j ≤ u*w i)
    (hA : 0 ≤ A) (ht : A*(u-l) ≤ t/2)
    (hb : ∀ x i, 0 ≤ D x i) (hc : ∀ i, 0 ≤ h i)
    (hInt : ∀ B, Integrable (fun x => exp (∑ i,
      term N (fun j => t*D x j-a j) (fun j => A*D x j) h B i)) μ)
    (hBound : ∀ B, (∫ x, exp (∑ i,
      term N (fun j => t*D x j-a j) (fun j => A*D x j) h B i) ∂μ) ≤ 1)
    (hm : ∀ i, Measurable (fun x => D x i)) :
    Integrable (fun x => exp (t/2 * ∑ i, w i * D x i)) μ ∧
      (∫ x, exp (t/2 * ∑ i, w i * D x i) ∂μ) ≤ exp (∑ i, w i * (a i + u*h i)) := by
  let c := ∑ i, w i * (a i + u*h i)
  let g (x) := t/2 * (∑ i, w i * D x i) - c
  have hg : Measurable g :=
    (Measurable.const_mul (Finset.measurable_sum _ fun i _ => (hm i).const_mul _) _).sub_const c
  have hd := weighted μ N (fun x j => t*D x j-a j) (fun x j => A*D x j)
    h w (fun i => l*w i) (fun i => u*w i) hw
    (fun i => ⟨mul_nonneg hl.1 (hw i).1,mul_le_one₀ hl.2 (hw i).1 (hw i).2⟩)
    (fun i => mul_le_mul_of_nonneg_right (hl.2.trans hu) (hw i).1) hN
    (fun x i => mul_nonneg hA (hb x i)) hc hInt hBound hg (by
      intro x
      simp only [g,c,mul_sum,← sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg (hw i).1 (hb x i))])
  have he (x) : exp (t/2 * ∑ i, w i * D x i) = exp c * exp (g x) := by
    rw [← exp_add]
    unfold g
    ring_nf
  simp_rw [he]
  refine ⟨hd.1.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (exp_nonneg _) hd.2

/-- Localize to the zero set of a nonnegative function whose variation
on each neighborhood is at most R. The charge per site is summed with
an exponential weight, without a factor for the ambient volume. -/
theorem local_source (μ : Measure Ω) (N : ι → Finset ι) (D : Ω → ι → ℝ)
    (a h d : ι → ℝ) (t A R η : ℝ)
    (hd : ∀ i, 0 ≤ d i) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hN : ∀ i, ∀ j ∈ N i, |d i - d j| ≤ R)
    (hA : 0 ≤ A) (ht : A*(exp (η*R)-exp (-(η*R))) ≤ t/2)
    (hb : ∀ x i, 0 ≤ D x i) (hc : ∀ i, 0 ≤ h i)
    (hInt : ∀ B, Integrable (fun x => exp (∑ i,
      term N (fun j => t*D x j-a j) (fun j => A*D x j) h B i)) μ)
    (hBound : ∀ B, (∫ x, exp (∑ i,
      term N (fun j => t*D x j-a j) (fun j => A*D x j) h B i) ∂μ) ≤ 1)
    (hm : ∀ i, Measurable (fun x => D x i)) :
    let S := univ.filter (fun i => d i = 0)
    Integrable (fun x => exp (t/2 * ∑ i ∈ S, D x i)) μ ∧
      (∫ x, exp (t/2 * ∑ i ∈ S, D x i) ∂μ) ≤
        exp (∑ i, exp (-(η*d i)) * (a i + exp (η*R)*h i)) := by
  let w (i) := exp (-(η*d i))
  have hw (i) : w i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨exp_nonneg _,exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hη (hd _)))⟩
  have hl : exp (-(η*R)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨exp_nonneg _,exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hη hR))⟩
  have hu := one_le_exp (mul_nonneg hη hR)
  have he (i) (j) (hj : j ∈ N i) :
      exp (-(η*R)) * w i ≤ w j ∧ w j ≤ exp (η*R) * w i := by
    obtain ⟨hlo,hup⟩ := abs_le.mp (hN i j hj)
    unfold w
    rw [← exp_add,← exp_add,exp_le_exp,exp_le_exp]
    constructor <;> nlinarith
  obtain ⟨hi,hb'⟩ := absorb μ N D a h w t A _ _ hw hl hu he hA ht hb hc hInt hBound hm
  let S := univ.filter (fun i => d i = 0)
  have ht' := (mul_nonneg hA (sub_nonneg.mpr (hl.2.trans hu))).trans ht
  have hx (x) : exp (t/2 * ∑ i ∈ S, D x i) ≤ exp (t/2 * ∑ i, w i * D x i) := by
    rw [exp_le_exp,show ∑ i ∈ S, D x i = ∑ i ∈ S, w i * D x i from
      sum_congr rfl fun i hi => by simp [w,(mem_filter.mp hi).2]]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun i _ _ => mul_nonneg (hw i).1 (hb _ _)) ht'
  have hm' : Measurable (fun x => exp (t/2 * ∑ i ∈ S, D x i)) :=
    ((Finset.measurable_sum S (fun i _ => hm i)).const_mul _).exp
  have hs : Integrable (fun x => exp (t/2 * ∑ i ∈ S, D x i)) μ :=
    hi.mono' hm'.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact hx x)
  exact ⟨hs,(integral_mono hs hi hx).trans hb'⟩

end Mettapedia.ProbabilityTheory.BoundarySources
