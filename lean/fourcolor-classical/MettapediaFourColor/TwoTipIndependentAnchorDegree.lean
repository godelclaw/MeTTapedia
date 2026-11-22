import MettapediaFourColor.TwoTipIndependentCluster
import MettapediaFourColor.StarClusterFacialDegree

/-!
# Six retained ports each lose at least two incidences

Three consecutive neighbours of every even outer port belong to the
cluster. Each adjacent pair gives a literal old triangular corner which
becomes a digon. Facial normalization removes both incidences, leaving
six distinct low neighbours of the identified core.
-/
namespace FourColor.TwoTipIndependentAnchorDegree

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open TwoTipHatChordSupply (NoFour)
open TwoTipOuterIncidence (circuit extraAt tip)
open TwoTipOuterDisk (forward toAfter toBefore keep retained)
open TwoTipIndependentCluster (cluster odd_successor odd_predecessor hat_inside rim_inside)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

local notation "U" => cluster N
local notation "R" => N.rotation
local notation "P" => circuit N
local notation "T" => TwoTipFourRecognition.triangular N

theorem two_digons (noFour : NoFour N) (distinct : extraAt N 0 ≠ extraAt N (tip N))
    (a : Fin 12) (even : a.val % 2 = 0) :
    2 ≤ (SingleClusterFacialNormalization.digons R T U (P a)).card := by
  let d := forward N a
  have outside : d.fst ∉ U := TwoTipIndependentCluster.anchor_outside N noFour distinct a even
  have zero : (WheelNeighborhood.around R d 0).snd ∈ U := by
    simp only [WheelNeighborhood.around,pow_zero,Perm.one_apply]
    exact hat_inside N _ (odd_successor a even)
  have one : (WheelNeighborhood.around R d 1).snd ∈ U := by
    simp only [d,WheelNeighborhood.around,pow_one,TwoTipOuterDisk.first_turn]
    exact rim_inside N _
  have two : (WheelNeighborhood.around R d 2).snd ∈ U := by
    simp only [d,WheelNeighborhood.around,pow_two,Perm.mul_apply,TwoTipOuterDisk.first_turn]
    rcases TwoTipOuterDisk.middle_turn N a with same | step
    · rw [same,TwoTipOuterDisk.last_turn]
      exact hat_inside N _ (odd_predecessor a even)
    · rw [step]
      exact rim_inside N _
  have away := ((FiveRimOuterReturns.mem_keep R N.d (n := 5) (P a)).mp (retained N a)).1
  have profile : G.degree d.fst = 5 ∨ G.degree d.fst = 6 := by
    rw [G.degree_instance_independent d.fst _ _]
    exact N.profile _ away
  let n := G.degree d.fst - 5
  have arity : G.degree d.fst = n + 5 := by rcases profile with h | h <;> omega
  have exactCount := StarClusterFacialDegree.count R d N.sphere.cyclic arity T U outside
  let x : Fin (n + 5) := ⟨1,by omega⟩
  let y : Fin (n + 5) := ⟨2,by omega⟩
  have diff : x ≠ y := by intro eq; cases congrArg Fin.val eq
  have readX : (x - 1).val = 0 :=
    Fin.val_sub_one_of_ne_zero (by intro eq; cases congrArg Fin.val eq)
  have readY : (y - 1).val = 1 :=
    Fin.val_sub_one_of_ne_zero (by intro eq; cases congrArg Fin.val eq)
  have included : ({x,y} : Finset (Fin (n + 5))) ⊆
      StarClusterFacialDegree.losses R d (n := n) U := by
    intro z found
    rw [Finset.mem_insert,Finset.mem_singleton] at found
    simp only [StarClusterFacialDegree.losses,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases found with rfl | rfl
    · change (WheelNeighborhood.around R d 1).snd ∈ U ∧
        (WheelNeighborhood.around R d (x - 1).val).snd ∈ U
      rw [readX]
      exact ⟨one,zero⟩
    · change (WheelNeighborhood.around R d 2).snd ∈ U ∧
        (WheelNeighborhood.around R d (y - 1).val).snd ∈ U
      rw [readY]
      exact ⟨two,one⟩
  have low := Finset.card_le_card included
  rw [Finset.card_pair diff] at low
  exact exactCount.symm ▸ low

end
end FourColor.TwoTipIndependentAnchorDegree
