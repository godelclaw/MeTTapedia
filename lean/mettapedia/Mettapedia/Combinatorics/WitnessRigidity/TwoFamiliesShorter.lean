import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesColumns

/-!
# The column bound for strength two and its weighted form
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open Circle

variable [Fintype J] {Z : I → Finset J}


theorem ArrayCovers.rows_pos (h : ArrayCovers G 2) : 0 < G.card := by
  obtain ⟨S,hs,_⟩ := h ∅ ∅ (by simp) (by simp)
  exact card_pos.mpr ⟨S,hs⟩

def capacityTwo (m : ℕ) := (m-1).choose (m/2-1)

theorem capacityTwo_mono : Monotone capacityTwo := by
  intro m n hm
  exact (Nat.choose_le_choose (m/2-1) (by omega : m-1 ≤ n-1)).trans
    (choose_mono_left (by omega : m/2-1 ≤ n/2-1) (by omega))

variable [Fintype I]

theorem ArrayCovers.prices (h : ArrayCovers G 2) :
    ∑ i, price G.card (min (column G i).card (G.card-(column G i).card)) ≤ 1 := by
  let _ : NeZero (Fintype.card (↥G)) := ⟨by rw [Fintype.card_coe]; exact h.rows_pos.ne'⟩
  simpa only [side_size,Fintype.card_coe] using h.short.bollobas

theorem ArrayCovers.two_bound (h : ArrayCovers G 2) : Fintype.card I ≤ capacityTwo G.card := by
  let _ : NeZero (Fintype.card (↥G)) := ⟨by rw [Fintype.card_coe]; exact h.rows_pos.ne'⟩
  simpa only [capacityTwo,Fintype.card_coe] using h.short.size_le

def columnsToRows (Z : I → Finset J) (y : J) := univ.filter fun i => y ∈ Z i

theorem total_ones (Z : I → Finset J) :
    ∑ i, (Z i).card = ∑ y, (columnsToRows Z y).card := by
  calc
    _ = ∑ i, ∑ y : J, if y ∈ Z i then 1 else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      simp [columnsToRows]

theorem restore (G : Finset (Finset I)) (r : ↥G) : columnsToRows (column G) r = r.val := by
  ext i
  simp [columnsToRows,column_mem]

theorem side_cap (hw : ∀ S ∈ G, S.card ≤ k) :
    ∑ i, (side (column G) i).card ≤ G.card * k := by
  calc
    _ ≤ ∑ i, (column G i).card := sum_le_sum fun i _ => by rw [side_size]; exact min_le_left _ _
    _ = ∑ r : ↥G, r.val.card := by rw [total_ones]; simp_rw [restore]
    _ ≤ ∑ _r : ↥G, k := sum_le_sum fun r _ => hw _ r.property
    _ = _ := by simp

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
