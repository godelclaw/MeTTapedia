import MettapediaFourColor.LocalPortSpreadUnique

/-!
# Find one permutation in a square matrix with equal positive line sums
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Sheets
attribute [local instance] Classical.propDecidable
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

theorem supported (w : X → X → ℕ) (pos : 0 < n)
    (row : ∀ i, ∑ j, w i j = n) (col : ∀ j, ∑ i, w i j = n) :
    ∃ f : Equiv.Perm X, ∀ i, 0 < w i (f i) := by
  let R : X → X → Prop := fun i j => 0 < w i j
  have hall (B : Finset X) :
      B.card ≤ (Finset.univ.filter fun j => ∃ i ∈ B, R i j).card := by
    let T := Finset.univ.filter fun j => ∃ i ∈ B, R i j
    have le : B.card * n ≤ T.card * n := by
      calc
        _ = ∑ i ∈ B, ∑ j, w i j := by simp [row]
        _ = ∑ j ∈ T, ∑ i ∈ B, w i j := by
          rw [Finset.sum_comm]
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ h
          apply Finset.sum_eq_zero
          intro i a
          exact Nat.eq_zero_of_not_pos fun k => h (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,i,a,k⟩)
        _ ≤ ∑ j ∈ T, ∑ i, w i j := Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = _ := by simp [col]
    exact Nat.le_of_mul_le_mul_right le pos
  obtain ⟨f,inj,h⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,h⟩

def row (R : X → Y → Prop) (x : X) := Finset.univ.filter (R x)
def col (R : X → Y → Prop) (y : Y) := Finset.univ.filter (fun x => R x y)

def pad (R : X → Y → Prop) (n : ℕ) : X ⊕ Y → X ⊕ Y → ℕ
  | .inl x, .inl u => if x = u then n - (row R x).card else 0
  | .inr y, .inr v => if y = v then n - (col R y).card else 0
  | .inl x, .inr y | .inr y, .inl x => if R x y then 1 else 0

theorem symmetric (R : X → Y → Prop) (n : ℕ) (i j : X ⊕ Y) :
    pad R n i j = pad R n j i := by
  cases i <;> cases j <;> simp only [pad] <;> split_ifs <;> simp_all [eq_comm]

theorem line (R : X → Y → Prop)
    (a : ∀ x, (row R x).card ≤ n) (b : ∀ y, (col R y).card ≤ n) (i : X ⊕ Y) :
    ∑ j, pad R n i j = n := by
  rw [Fintype.sum_sum_type]
  cases i with
  | inl x =>
    simp only [pad,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Fence.tally]
    exact Nat.sub_add_cancel (a x)
  | inr y =>
    simp only [pad,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Fence.tally]
    exact Nat.add_sub_of_le (b y)

end Sheets

end
end FourColor.Augment.Local.Port.Height
