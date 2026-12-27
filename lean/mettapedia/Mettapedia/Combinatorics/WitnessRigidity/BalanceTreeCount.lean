import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeWindow

/-!
# Counting paired contexts without assuming a nonempty coordinate type
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable [Fintype I] {w : Table I}

def other (i : I) : Half i ≃ {y : Vec I // ¬ y i = false} where
  toFun y := ⟨flip i y.val,by simp [flip_at,y.property]⟩
  invFun y := ⟨flip i y.val,by simpa [flip_at] using y.property⟩
  left_inv y := Subtype.ext (twice i y.val)
  right_inv y := Subtype.ext (twice i y.val)

theorem half_count (i : I) : Fintype.card (Half i) * 2 = Fintype.card (Vec I) := by
  have he := Fintype.card_congr (other i)
  rw [Fintype.card_subtype_compl] at he
  unfold Half at *
  omega

theorem vertex_count (I : Type*) [Fintype I] :
    Fintype.card (Vertex I) = Fintype.card (Vec I) - 1 := by
  unfold Vertex
  rw [Fintype.card_subtype_compl (fun x : Vec I => x = blank)]
  simp

theorem count (I : Type*) [Fintype I] :
    Fintype.card (Window I) * 2 = (Fintype.card (Vec I) - 1) * Fintype.card (Vec I) := by
  unfold Window
  rw [Fintype.card_sigma,sum_mul]
  simp only [half_count,sum_const,card_univ,smul_eq_mul,vertex_count]

theorem square (I : Type*) [Fintype I] :
    Fintype.card (Window I) * 2 + Fintype.card (Vec I) =
      Fintype.card (Vec I) * Fintype.card (Vec I) := by
  have hp : 1 ≤ Fintype.card (Vec I) := Fintype.card_pos
  rw [count,Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp)]

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
