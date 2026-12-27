import Mettapedia.Combinatorics.WitnessRigidity.LinearBudgetSupport

/-!
# Two marginal price lists suffice for pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
open Finset JointTest
open scoped Classical

variable {I X : Type*} [Fintype X]

noncomputable section

variable {Y : Type*} [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π ρ : X × Y → ℝ}
variable {f : X × Y → ℝ} {T : X × Y → Prop}

def marginals : X ⊕ Y → X × Y → ℝ :=
  Sum.elim (fun x z => point x z.1) (fun y z => point y z.2)

theorem marginals_price (u : X ⊕ Y → ℝ) (z : X × Y) :
    charge univ u marginals z = u (.inl z.1) + u (.inr z.2) := by
  simp [charge,Fintype.sum_sum_type,marginals,point]

theorem rows (π : X × Y → ℝ) (x : X) :
    mean π (marginals (.inl x)) = ∑ y, π (x,y) := by
  simp [mean,marginals,point,Fintype.sum_prod_type]
  rw [sum_comm]
  simp

theorem cols (π : X × Y → ℝ) (y : Y) :
    mean π (marginals (.inr y)) = ∑ x, π (x,y) := by
  simp [mean,marginals,point,Fintype.sum_prod_type]

theorem matched (hπ : Joint p q π) (hρ : Joint p q ρ) (i : X ⊕ Y) :
    mean π (marginals i) = mean ρ (marginals i) := by
  cases i
  · rw [rows,rows,hπ.row,hρ.row]
  · rw [cols,cols,hπ.col,hρ.col]

/-- Passing the threshold transfers from every plan to every plan on
the selected support with the same two marginals. -/
def Passes (T : X × Y → Prop) (f : X × Y → ℝ) :=
  ∀ ⦃p q π ρ⦄, Joint p q π → Joint p q ρ → (∀ z, 0 < ρ z → T z) →
    mean π f ≤ 0 → mean ρ f ≤ 0

def Prices (T : X × Y → Prop) (f : X × Y → ℝ) :=
  ∃ (l : ℝ) (a : X → ℝ) (b : Y → ℝ), 0 ≤ l ∧
    (∀ x y, a x + b y ≤ l * f (x,y)) ∧ ∀ x y, T (x,y) → f (x,y) ≤ a x + b y

theorem passes_iff : Passes T f ↔ Prices T f := by
  have he : Passes T f ↔ Preserves marginals T f := by
    constructor
    · intro h π ρ hp hq ht hm
      apply h (p := fun x => ∑ y, π (x,y)) (q := fun y => ∑ x, π (x,y))
        ⟨hp,fun _ => rfl,fun _ => rfl⟩ _ ht
      refine ⟨hq,fun x => ?_,fun y => ?_⟩
      · rw [← rows,← rows,hm]
      · rw [← cols,← cols,hm]
    · intro h p q π ρ hπ hρ ht
      exact h π ρ hπ.nn hρ.nn ht (matched hπ hρ)
  rw [he,preserves_iff]
  constructor
  · rintro ⟨l,u,hl,hu,hv⟩
    refine ⟨l,fun x => u (.inl x),fun y => u (.inr y),hl,?_,?_⟩
    · exact fun x y => (marginals_price u (x,y)).symm.trans_le (hu (x,y))
    · exact fun x y h => (hv (x,y) h).trans_eq (marginals_price u (x,y))
  · rintro ⟨l,a,b,hl,hu,hv⟩
    refine ⟨l,Sum.elim a b,hl,?_,?_⟩
    · rintro ⟨x,y⟩
      rw [marginals_price]
      exact hu x y
    · rintro ⟨x,y⟩ h
      rw [marginals_price]
      exact hv x y h

end

end Mettapedia.Combinatorics.WitnessRigidity.LinearBudget
