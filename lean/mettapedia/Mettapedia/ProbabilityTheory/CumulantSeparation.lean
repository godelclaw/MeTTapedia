import Mettapedia.ProbabilityTheory.CumulantReconstruction
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Comparing product moments by the cumulants crossing a cut

Moments and logarithmic derivatives are indexed by subsets of slots.
The quotient of two normalized moment series satisfies a recursion
involving only the differences of their logarithmic derivatives.
Estimating that quotient in absolute coefficient sum counts each
nonempty subset once. In particular a covariance of bounded products
is controlled by the absolute sum of the cumulants meeting both
sides, without a partition factor.
-/

set_option autoImplicit false
noncomputable section

open Finset

namespace Mettapedia.ProbabilityTheory.CumulantSeparation

open CumulantResampling CumulantReconstruction

variable {ι : Type*} [DecidableEq ι] {i : ι} {s : Finset ι}
    {f g m n : Finset ι → ℂ}

/-- Multiplication of squarefree series with repeated slots set to zero. -/
def conv (f g : Finset ι → ℂ) (s : Finset ι) :=
  ∑ t ∈ s.powerset, f t * g (s \ t)

def pick (f : Finset ι → ℂ) (i : ι) (s : Finset ι) := f (insert i s)

def mass (f : Finset ι → ℂ) (s : Finset ι) :=
  ∑ t ∈ s.powerset, ‖f t‖

@[simp] lemma conv_empty (f g : Finset ι → ℂ) : conv f g ∅ = f ∅ * g ∅ := by
  simp [conv]

lemma conv_insert (hi : i ∉ s) (f g : Finset ι → ℂ) :
    conv f g (insert i s) =
      conv f (pick g i) s + conv (pick f i) g s := by
  unfold conv
  rw [sum_powerset_insert hi]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun t ht => ?_
    have he : insert i s \ t = insert i (s \ t) := by
      have ht' : i ∉ t := notMem_mono (mem_powerset.mp ht) hi
      ext x
      by_cases hx : x = i <;> simp [hx,ht']
    simp [he,pick]
  · refine sum_congr rfl fun t _ => ?_
    have he : insert i s \ insert i t = s \ t := by
      ext x
      by_cases hx : x = i <;> simp [hx,hi]
    rw [he,pick]

lemma mass_insert (hi : i ∉ s) (f : Finset ι → ℂ) :
    mass f (insert i s) = mass f s + mass (pick f i) s := by
  unfold mass
  rw [sum_powerset_insert hi]
  rfl

lemma conv_comm (f g : Finset ι → ℂ) : conv f g = conv g f := by
  ext1 s
  refine sum_bij' (fun t _ => s \ t) (fun t _ => s \ t)
    (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro t ht
  simp only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht), mul_comm]

lemma conv_add (f g h : Finset ι → ℂ) :
    conv f (g + h) = conv f g + conv f h := by
  ext1 s
  simp [conv,mul_add,sum_add_distrib]

lemma conv_congr (hf : ∀ t ⊆ s, f t = g t) (h : Finset ι → ℂ) :
    conv f h s = conv g h s := by
  exact sum_congr rfl fun t ht => congrArg (· * h (s \ t)) (hf t (mem_powerset.mp ht))

lemma pick_conv (hi : i ∉ s) (f g h : Finset ι → ℂ) :
    conv (pick (conv f g) i) h s =
      conv (conv f (pick g i) + conv (pick f i) g) h s :=
  conv_congr (fun _ ht => conv_insert (notMem_mono ht hi) f g) h

lemma conv_assoc (f g h : Finset ι → ℂ) :
    conv (conv f g) h = conv f (conv g h) := by
  ext1 s
  induction s using Finset.induction_on generalizing f g h with
  | empty => simp [mul_assoc]
  | @insert i s hi ih =>
    rw [conv_insert hi, conv_insert hi, pick_conv hi, conv_comm f (pick (conv g h) i),
        pick_conv hi, conv_comm (_ + _) f, conv_add, conv_comm (_ + _) h, conv_add,
        conv_comm h, conv_comm h, Pi.add_apply, Pi.add_apply, ih, ih, ih, add_assoc]

omit [DecidableEq ι] in
lemma mass_nonneg (f : Finset ι → ℂ) (s : Finset ι) : 0 ≤ mass f s :=
  sum_nonneg fun _ _ => norm_nonneg _

omit [DecidableEq ι] in
lemma mass_add (f g : Finset ι → ℂ) (s : Finset ι) :
    mass (f + g) s ≤ mass f s + mass g s := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_add_le _ _

lemma mass_conv (f g : Finset ι → ℂ) (s : Finset ι) :
    mass (conv f g) s ≤ mass f s * mass g s := by
  induction s using Finset.induction_on generalizing f g with
  | empty => simp [mass]
  | @insert i s hi ih =>
    rw [mass_insert hi, mass_insert hi, mass_insert hi]
    have he : mass (pick (conv f g) i) s =
        mass (conv f (pick g i) + conv (pick f i) g) s :=
      sum_congr rfl fun _ ht => congrArg norm (conv_insert
        (notMem_mono (mem_powerset.mp ht) hi) f g)
    rw [he]
    refine (add_le_add (ih _ _) ((mass_add _ _ _).trans (add_le_add (ih _ _) (ih _ _)))).trans ?_
    linarith only [mul_nonneg (mass_nonneg (pick f i) s) (mass_nonneg (pick g i) s)]

lemma row_unique (hm : m ∅ = 1) (h : ∀ t ⊆ s, conv f m t = m (insert i t)) :
    row m i s = f s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [row,coeff_eq]
    change m (insert i s) - ∑ t ∈ s.powerset.erase s, row m i t * m (s \ t) = _
    rw [← h s Subset.rfl]
    unfold conv
    rw [← sum_erase_add _ _ (mem_powerset_self s), Finset.sdiff_self, hm, mul_one]
    have he (t : Finset ι) (ht : t ∈ s.powerset.erase s) :
        row m i t * m (s \ t) = f t * m (s \ t) := by
      have hts := mem_powerset.mp (mem_erase.mp ht).2
      rw [ih t (Finset.ssubset_iff_subset_ne.mpr ⟨hts,(mem_erase.mp ht).1⟩)
          (fun u hu => h u (hu.trans hts))]
    rw [sum_congr rfl he, add_sub_cancel_left]

lemma conv_row (hm : m ∅ = 1) (i : ι) : conv (row m i) m = pick m i :=
  funext fun s => (restore hm i s).symm

lemma row_conv (hm : m ∅ = 1) (hn : n ∅ = 1) (hi : i ∉ s) :
    row (conv m n) i s = row m i s + row n i s := by
  change _ = (row m i + row n i) s
  apply row_unique (by simp [hm,hn])
  intro t ht
  rw [conv_insert (notMem_mono ht hi), conv_comm (_ + _), conv_add, Pi.add_apply,
    conv_comm (conv m n) (row m i), ← conv_assoc, conv_row hm,
    conv_comm m n, conv_comm (conv n m) (row n i), ← conv_assoc, conv_row hn,
    conv_comm (pick n i), add_comm]

lemma quotient (hn : n ∅ = 1) (m : Finset ι → ℂ) : conv (coeff n m) n = m :=
  funext (reconstruct hn m)

lemma coeff_empty (m n : Finset ι → ℂ) : coeff n m ∅ = m ∅ := by
  rw [coeff_eq]
  simp

/-- Only differences of the connected coefficients enter the quotient. -/
theorem row_quotient (hm : m ∅ = 1) (hn : n ∅ = 1) (hi : i ∉ s) :
    row (coeff n m) i s = row m i s - row n i s := by
  have he := row_conv (show coeff n m ∅ = 1 by rw [coeff_empty,hm]) hn hi
  rw [quotient hn] at he
  exact eq_sub_of_add_eq he.symm

lemma mass_bound (hm : m ∅ = 1) (e : Finset ι → ℝ)
    (he : e ∅ = 0)
    (h : ∀ i t, i ∉ t → insert i t ⊆ s → ‖row m i t‖ ≤ e (insert i t)) :
    mass m s ≤ Real.exp (∑ t ∈ s.powerset, e t) := by
  induction s using Finset.induction_on with
  | empty => simp [mass,hm,he]
  | @insert i s hi ih =>
    have h₁ : mass m s ≤ Real.exp (∑ t ∈ s.powerset, e t) :=
      ih (fun j t hj ht => h j t hj (ht.trans (subset_insert i s)))
    have h₂ : mass (row m i) s ≤ ∑ t ∈ s.powerset, e (insert i t) :=
      sum_le_sum fun t ht => h i t (notMem_mono (mem_powerset.mp ht) hi)
        (insert_subset_insert i (mem_powerset.mp ht))
    rw [mass_insert hi, ← conv_row hm, sum_powerset_insert hi, Real.exp_add]
    refine (add_le_add le_rfl (mass_conv _ _ _)).trans ?_
    rw [mul_comm (mass (row m i) s),← mul_one_add]
    refine mul_le_mul h₁ ?_ (by have := mass_nonneg (row m i) s; positivity)
      (Real.exp_pos _).le
    rw [add_comm]
    exact (add_le_add_left h₂ 1).trans (Real.add_one_le_exp _)

/-- Large connected coefficients common to the two laws incur zero cost.
The moments need only be bounded by one on the subsets being compared. -/
theorem difference (hm : m ∅ = 1) (hn : n ∅ = 1)
    (bm : ‖m s‖ ≤ 1) (bn : ∀ t ⊆ s, ‖n t‖ ≤ 1)
    (e : Finset ι → ℝ) (he : e ∅ = 0)
    (h : ∀ i t, i ∉ t → insert i t ⊆ s →
      ‖row m i t - row n i t‖ ≤ e (insert i t)) :
    ‖m s - n s‖ ≤ 2 * ∑ t ∈ s.powerset, e t := by
  let z := ∑ t ∈ s.powerset, e t
  rcases le_total 1 z with h₁ | h₁
  · exact (norm_sub_le _ _).trans ((add_le_add bm (bn s Subset.rfl)).trans (by linarith))
  have hz : 0 ≤ z := by
    refine sum_nonneg fun t ht => ?_
    rcases t.eq_empty_or_nonempty with h₀ | ⟨i,hi⟩
    · simp [h₀,he]
    have hb := (norm_nonneg _).trans (h i (t.erase i) (notMem_erase i t)
      (by rw [insert_erase hi]; exact mem_powerset.mp ht))
    rwa [insert_erase hi] at hb
  have hb : mass (coeff n m) s ≤ Real.exp z :=
    mass_bound (by rw [coeff_empty,hm]) e he fun j t hj ht =>
      (by rw [row_quotient hm hn hj]; exact h j t hj ht)
  have heq : m s - n s =
      ∑ t ∈ s.powerset.erase ∅, coeff n m t * n (s \ t) := by
    have hq := reconstruct hn m s
    rw [← sum_erase_add _ _ (empty_mem_powerset s), coeff_empty, hm,
      one_mul, Finset.sdiff_empty] at hq
    exact sub_eq_of_eq_add hq.symm
  rw [heq]
  refine (norm_sum_le _ _).trans (le_trans
    (b := ∑ t ∈ s.powerset.erase ∅, ‖coeff n m t‖) ?_ ?_)
  · exact sum_le_sum fun t _ => (norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (bn _ sdiff_subset))
  · unfold mass at hb
    rw [← sum_erase_add _ _ (empty_mem_powerset s),coeff_empty,hm,norm_one] at hb
    have he' := (le_abs_self _).trans (Real.abs_exp_sub_one_le
      (show |z| ≤ 1 by rw [abs_of_nonneg hz]; exact h₁))
    rw [abs_of_nonneg hz] at he'
    change _ ≤ 2 * z
    linarith only [hb,he']

section Cut

variable (p : ι → Prop) [DecidablePred p]

/-- Retain just the slots on one side of the cut. -/
def keep (m : Finset ι → ℂ) (s : Finset ι) := if ∀ j ∈ s, p j then m s else 0

omit [DecidableEq ι] in
@[simp] lemma keep_empty (m : Finset ι → ℂ) : keep p m ∅ = m ∅ := by
  simp [keep]

lemma row_keep (hm : m ∅ = 1) (i : ι) (s : Finset ι) :
    row (keep p m) i s = if ∀ j ∈ insert i s, p j then row m i s else 0 := by
  let r (t : Finset ι) := if ∀ j ∈ insert i t, p j then row m i t else 0
  change _ = r s
  apply row_unique (by simp [hm])
  intro u _
  by_cases hu : ∀ j ∈ insert i u, p j
  · rw [keep,ite_eq_left hu,restore hm]
    refine sum_congr rfl fun t ht => ?_
    have ht' := mem_powerset.mp ht
    have h₁ : ∀ j ∈ insert i t, p j := fun j hj => hu j (insert_subset_insert i ht' hj)
    have h₂ : ∀ j ∈ u \ t, p j := fun j hj => hu j (mem_insert_of_mem (mem_sdiff.mp hj).1)
    simp only [r,keep,ite_eq_left h₁,ite_eq_left h₂]
  · rw [keep,ite_eq_right hu]
    refine sum_eq_zero fun t _ => ?_
    by_cases ht : ∀ j ∈ insert i t, p j
    · have h₂ : ¬ ∀ j ∈ u \ t, p j := by
        intro h'
        apply hu
        intro j hj
        rcases mem_insert.mp hj with rfl | hj'
        · exact ht _ (mem_insert_self _ _)
        by_cases h : j ∈ t
        · exact ht _ (mem_insert_of_mem h)
        exact h' j (mem_sdiff.mpr ⟨hj',h⟩)
      simp only [keep,ite_eq_right h₂,mul_zero]
    · simp only [r,ite_eq_right ht,zero_mul]

lemma separate (m : Finset ι → ℂ) (s : Finset ι) :
    conv (keep p m) (keep (fun i => ¬ p i) m) s =
      m (s.filter p) * m (s.filter (fun i => ¬ p i)) := by
  unfold conv
  rw [sum_eq_single_of_mem (s.filter p) (mem_powerset.mpr (filter_subset _ _))]
  · have he : s \ s.filter p = s.filter (fun i => ¬ p i) := by
      ext i
      by_cases hi : i ∈ s <;> simp [hi]
    rw [he,keep,keep,ite_eq_left (fun _ hi => (mem_filter.mp hi).2),
      ite_eq_left (fun _ hi => (mem_filter.mp hi).2)]
  · intro t ht hn
    by_cases h : ∀ i ∈ t, p i
    · have h' : ¬ ∀ i ∈ s \ t, ¬ p i := by
        intro hk
        apply hn
        refine Subset.antisymm (fun i hi => mem_filter.mpr
          ⟨mem_powerset.mp ht hi,h i hi⟩) ?_
        intro i hi
        by_contra ht'
        exact hk i (mem_sdiff.mpr ⟨(mem_filter.mp hi).1,ht'⟩) (mem_filter.mp hi).2
      rw [keep,keep,ite_eq_right h',mul_zero]
    · rw [keep,ite_eq_right h,zero_mul]

def Crosses (s : Finset ι) := (∃ i ∈ s, p i) ∧ ∃ j ∈ s, ¬ p j

open scoped Classical in
/-- For a cut of the slots, only mixed cumulants are needed. The bound
uses each subset once and allows complex moments. -/
theorem covariance (hm : m ∅ = 1) (bm : ∀ t ⊆ s, ‖m t‖ ≤ 1)
    (e : Finset ι → ℝ)
    (h : ∀ i t, i ∉ t → insert i t ⊆ s → Crosses p (insert i t) →
      ‖row m i t‖ ≤ e (insert i t)) :
    ‖m s - m (s.filter p) * m (s.filter (fun i => ¬ p i))‖ ≤
      2 * ∑ t ∈ s.powerset with Crosses p t, e t := by
  have h₁ : keep p m ∅ = 1 := by simp [hm]
  have h₂ : keep (fun i => ¬ p i) m ∅ = 1 := by simp [hm]
  rw [← separate, sum_filter]
  refine difference hm (by rw [conv_empty,h₁,h₂,one_mul]) (bm _ Subset.rfl) ?_
    (fun t => if Crosses p t then e t else 0) (by simp [Crosses]) ?_
  · intro t ht
    rw [separate,norm_mul]
    exact mul_le_one₀ (bm _ ((filter_subset _ _).trans ht)) (norm_nonneg _)
      (bm _ ((filter_subset _ _).trans ht))
  · intro i t hi ht
    rw [row_conv h₁ h₂ hi,row_keep _ hm,row_keep _ hm]
    by_cases hp : ∀ j ∈ insert i t, p j
    · have hn : ¬ ∀ j ∈ insert i t, ¬ p j :=
        fun h' => h' i (mem_insert_self _ _) (hp i (mem_insert_self _ _))
      have hc : ¬ Crosses p (insert i t) := fun h' => by
        obtain ⟨j,hj,hj'⟩ := h'.2
        exact hj' (hp j hj)
      rw [ite_eq_left hp,ite_eq_right hn,ite_eq_right hc,add_zero,sub_self,norm_zero]
    by_cases hn : ∀ j ∈ insert i t, ¬ p j
    · have hc : ¬ Crosses p (insert i t) := fun h' => by
        obtain ⟨j,hj,hj'⟩ := h'.1
        exact hn j hj hj'
      rw [ite_eq_right hp,ite_eq_left hn,ite_eq_right hc,zero_add,sub_self,norm_zero]
    have hc : Crosses p (insert i t) := by
      push Not at hp hn
      exact ⟨hn,hp⟩
    rw [ite_eq_right hp,ite_eq_right hn,ite_eq_left hc,zero_add,sub_zero]
    exact h i t hi ht hc

end Cut

end Mettapedia.ProbabilityTheory.CumulantSeparation
