import Mettapedia.Combinatorics.WitnessRigidity.IsolationPartition
import Mettapedia.Combinatorics.WitnessRigidity.PricedBlocks

/-!
# An exact capacity criterion for priced isolation under every list
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset CrossRead Isolation LabelCover
open scoped Classical

noncomputable section

variable {W X P Y K : Type*} [Preorder P] {R : W → X → Prop} {p : W → X → P}
variable {s : Finset W} {F : K → Finset Y} {d : Y} {A : Y → Finset W}
variable {allowed : Finset W → Prop} {C : Finset (Finset W)}

variable [Fintype K] [Fintype Y]

/-- Every context and budget is tested against one common placement
of permitted witness groups. The placement can depend on the list. -/
def UniversalPlacement (K Y : Type*) (R : W → X → Prop) (p : W → X → P)
    (s : Finset W) (allowed : Finset W → Prop) :=
  ∀ F : K → Finset Y, ∃ (d : Y) (A : Y → Finset W),
    Permitted s allowed A ∧ Reveals R p s F d A

theorem placement_iff [Nonempty K] (h0 : allowed ∅) :
    UniversalPlacement K Y R p s allowed ↔
      ∃ C, BlockCover R p s allowed C ∧ Fintype.card K * C.card < Fintype.card Y := by
  refine ⟨fun h => ?_,fun ⟨_,hc,hu⟩ => hc.suffices h0 hu⟩
  let k := Fintype.card K
  let n := Fintype.card Y - 1
  have hk : 0 < k := Fintype.card_pos
  have hm : Fintype.card Y ≤ k * (n/k+1) := by
    have hh := Nat.div_add_mod n k
    have hl := Nat.mod_lt n hk
    rw [mul_add,mul_one]
    unfold n at *
    omega
  obtain ⟨F,hF⟩ := Isolation.partition (K := K) hm
  obtain ⟨d,A,ha,hr⟩ := h F
  obtain ⟨j,hj⟩ := hF.1 d
  refine ⟨_,hr.blocks ha hj,?_⟩
  have hs : (((F j).erase d).image A).card ≤ n / k := by
    apply card_image_le.trans
    rw [card_erase_of_mem hj]
    exact (Nat.sub_le_sub_right (hF.2 j) 1).trans_eq (Nat.add_sub_cancel _ _)
  have hy : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨d⟩
  exact ((Nat.mul_le_mul_left k hs).trans (Nat.mul_div_le n k)).trans_lt
    (by unfold n;omega)


end

end Mettapedia.Combinatorics.WitnessRigidity.Priced
