import Mettapedia.Combinatorics.WitnessRigidity.FractionalSearchColumns

/-!
# An upper bound on every signed rectangle lower bound

The board need not itself have product form. The only requirements are
the symmetry on cells, the legality of all selections within each panel
and the two finite incidence checks in a tiling.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FractionalSearch
open Finset
open scoped Classical

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]

noncomputable section

variable {B C G : Type*} [Fintype B] [Fintype C] [Fintype G] [Nonempty G]
    {id : B → I} {legal : Finset B → Prop} {move : G → Equiv.Perm B}
    {profile : J → I → ℕ} {mult : R → J → ℕ} {target : I → ℕ}
    {price : R → ℕ} {amount : J → ℕ} {scale copies : ℕ}

theorem ceiling (a : Symmetry legal id move)
    (data : ∀ r, Panel legal id profile (mult r) C)
    (total : ∀ i, counts id univ i = copies * target i)
    (t : Tiling profile mult target price amount scale)
    {s : B → ℝ} (h : Normal legal s) :
    (scale : ℝ) * (∑ x, s x) ≤ (copies : ℝ) * ∑ r, (price r : ℝ) := by
  obtain ⟨u,ok,sum⟩ := average a h
  have e := obstruction t u (fun _ => 1) (fun r => (data r).test u ok)
  simp only [mul_one] at e
  rw [← sum,← dot,scale_dot total,mul_left_comm]
  exact mul_le_mul_of_nonneg_left e (Nat.cast_nonneg copies)

/-- The numerical consequence for 8192 copies per syndrome and four
physical columns per compressed column. -/
theorem below (a : Symmetry legal id move)
    (data : ∀ r, Panel legal id profile (mult r) C)
    (total : ∀ i, counts id univ i = 8192 * target i)
    (t : Tiling profile mult target price amount 604800)
    (cost : ∑ r, price r = 150675) {s : B → ℝ} (h : Normal legal s) :
    9 * (∑ x, s x) ≤ 18368 ∧ (∑ x, s x) < 2048 := by
  have e := ceiling a data total t h
  rw [← Nat.cast_sum,cost] at e
  norm_num at e
  constructor <;> linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.FractionalSearch
