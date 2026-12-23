import Mettapedia.Combinatorics.WitnessRigidity.JointTestMarginals

/-!
# Discarding null worlds preserves every joint budget
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

abbrev Live (p : X → ℝ) := {x // 0 < p x}

def reduced (p : X → ℝ) (x : Live p) := p x.val

def trim (p : X → ℝ) (q : Y → ℝ) (f : X × Y → ℝ) (z : Live p × Live q) : ℝ :=
  f (z.1.val,z.2.val)

theorem sum_live (p : X → ℝ) (f : X → ℝ) (h : ∀ x, p x ≤ 0 → f x = 0) :
    ∑ x : Live p, f x.val = ∑ x : X, f x := by
  have he : ∑ x : {x // ¬ 0 < p x}, f x.val = 0 :=
    sum_eq_zero fun x _ => h x.val (le_of_not_gt x.property)
  simpa only [he,add_zero] using Fintype.sum_subtype_add_sum_subtype (fun x => 0 < p x) f

theorem Law.reduced_law (hp : Law p) : Law (reduced p) := by
  refine ⟨fun x => x.property.le,?_⟩
  exact (sum_live p p (fun x h => le_antisymm h (hp.nn x))).trans hp.total

theorem Joint.null_row (h : Joint p q π) {x : X} (hx : p x ≤ 0) (y : Y) : π (x,y) = 0 :=
  le_antisymm ((h.le_row x y).trans hx) (h.nn _)

theorem Joint.null_col (h : Joint p q π) {y : Y} (hy : q y ≤ 0) (x : X) : π (x,y) = 0 :=
  h.flip.null_row hy x

theorem Joint.trim_plan (h : Joint p q π) :
    Joint (reduced p) (reduced q) (trim p q π) := by
  refine ⟨fun _ => h.nn _,?_,?_⟩
  · intro x
    exact (sum_live q (fun y => π (x.val,y))
      (fun _ hy => h.null_col hy _)).trans (h.row x.val)
  · intro y
    exact (sum_live p (fun x => π (x,y.val))
      (fun _ hx => h.null_row hx _)).trans (h.col y.val)

theorem Joint.trim_mean (h : Joint p q π) (f : X × Y → ℝ) :
    mean (trim p q π) (trim p q f) = mean π f := by
  unfold mean trim
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have h1 (x : X) := sum_live q (fun y => π (x,y) * f (x,y))
    (fun y hy => by simp [h.null_col hy])
  simp_rw [h1]
  apply sum_live p (fun x => ∑ y, π (x,y) * f (x,y))
  intro x hx
  simp [h.null_row hx]

def extend (p : X → ℝ) (q : Y → ℝ) (ρ : Live p × Live q → ℝ) (z : X × Y) :=
  if hx : 0 < p z.1 then
    if hy : 0 < q z.2 then ρ (⟨z.1,hx⟩,⟨z.2,hy⟩) else 0
  else 0

omit [Fintype X] [Fintype Y] in
theorem trim_extend (ρ : Live p × Live q → ℝ) :
    trim p q (extend p q ρ) = ρ := by
  ext ⟨x,y⟩
  simp [trim,extend,x.property,y.property]

theorem extend_plan (hp : Law p) (hq : Law q)
    {ρ : Live p × Live q → ℝ} (h : Joint (reduced p) (reduced q) ρ) :
    Joint p q (extend p q ρ) := by
  constructor
  · intro z
    unfold extend
    split
    · split
      · exact h.nn _
      exact le_rfl
    exact le_rfl
  · intro x
    by_cases hx : 0 < p x
    · rw [← sum_live q _ (by intro y hy; simp [extend,not_lt.mpr hy])]
      refine Eq.trans ?_ (h.row ⟨x,hx⟩)
      exact sum_congr rfl fun y _ => by simp [extend,hx,y.property]
    simp [extend,show p x = 0 from le_antisymm (le_of_not_gt hx) (hp.nn x)]
  · intro y
    by_cases hy : 0 < q y
    · rw [← sum_live p _ (by intro x hx; simp [extend,not_lt.mpr hx])]
      refine Eq.trans ?_ (h.col ⟨y,hy⟩)
      exact sum_congr rfl fun x _ => by simp [extend,hy,x.property]
    simp [extend,show q y = 0 from le_antisymm (le_of_not_gt hy) (hq.nn y)]

theorem trim_iff (hp : Law p) (hq : Law q) (loss : I → X × Y → ℝ) :
    (∃ π, Joint p q π ∧ ∀ i, mean π (loss i) ≤ 0) ↔
    (∃ ρ, Joint (reduced p) (reduced q) ρ ∧ ∀ i, mean ρ (trim p q (loss i)) ≤ 0) := by
  constructor
  · rintro ⟨π,hπ,hi⟩
    exact ⟨_,hπ.trim_plan,fun i => (hπ.trim_mean (loss i)).trans_le (hi i)⟩
  rintro ⟨ρ,hρ,hi⟩
  have he := extend_plan hp hq hρ
  refine ⟨_,he,fun i => ?_⟩
  rw [← he.trim_mean,trim_extend]
  exact hi i

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
