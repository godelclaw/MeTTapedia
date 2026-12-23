import MettapediaFourColor.LocalPortFanSelect

/-!
# Counting the ends of runs

A five with only one high neighbour must be next to a non-five
on that neighbour's rim. Each such non-five has only two places
beside it. All other fives on the rim count towards the shared
incidences.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Budget
open CurvatureSixStarSupply
local instance (W : Type) : DecidableEq W := Classical.typeDecidableEq W
variable {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R)

omit [Fintype V] in
include geo in
theorem sides [Finite V] {y z : V} (edge : G.Adj y z) :
    (G.neighborFinset y ∩ G.neighborFinset z).card ≤ 2 := by
  let d : G.Dart := ⟨(y,z),edge⟩
  let n := G.degree y - 5
  have deg : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (geo.minimum_degree y)).symm
  let p := fun i : Index n => petal R d i
  have at0 : p 0 = z := by
    change (WheelNeighborhood.around R d 0).snd = _
    rw [WheelNeighborhood.around,pow_zero]
    rfl
  have sub : G.neighborFinset y ∩ G.neighborFinset z ⊆ {p 1,p (-1)} := by
    intro w hw
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hw
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg
      ((G.mem_neighborFinset _ _).mp a)
    have link : G.Adj (p 0) (p i) := by rw [at0]; exact (G.mem_neighborFinset _ _).mp b
    have order := (petal_edge_iff R d geo.cyclic deg geo.triangular geo.triangle_facial 0 i).mp link
    rcases order with eq|eq
    · exact Finset.mem_insert.mpr (.inl (congrArg p (eq.trans (zero_add _))))
    exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr
      (congrArg p (eq_neg_of_add_eq_zero_left eq.symm))))
  exact (Finset.card_le_card sub).trans (Finset.card_le_two)

theorem twice {x y z : V} (d : G.degree x = 5) (e : G.Adj x y) (hi : 7 ≤ G.degree y)
    (f : G.Adj x z) (hj : 7 ≤ G.degree z) (ne : y ≠ z) : x ∈ shared G := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩,?_⟩
  unfold contacts
  exact Finset.one_lt_card.mpr
    ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,e.symm⟩,
      z,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,f.symm⟩,ne⟩

include geo in
theorem limit {y : V} (hy : 7 ≤ G.degree y)
    (run : ∀ x, G.degree x = 5 → G.Adj x y →
      (∀ z, G.Adj x z → G.Adj y z → G.degree z = 5) →
        ∃ z, G.Adj x z ∧ z ≠ y ∧ 7 ≤ G.degree z) :
    G.degree y ≤ other G y + load G y := by
  classical
  let N := (G.neighborFinset y).filter (fun z => G.degree z ≠ 5)
  let S := (shared G).filter (fun x => G.Adj y x)
  let side := fun z => G.neighborFinset y ∩ G.neighborFinset z
  have size : (N.biUnion side).card ≤ 2 * N.card := by
    refine Finset.card_biUnion_le.trans ?_
    have f (z) (hz : z ∈ N) : (side z).card ≤ 2 :=
      sides geo ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hz).1)
    exact (Finset.sum_le_sum f).trans (by simp [Nat.mul_comm])
  have cover : G.neighborFinset y ⊆ N ∪ (N.biUnion side ∪ S) := by
    intro x hx
    have yx := (G.mem_neighborFinset _ _).mp hx
    by_cases five : G.degree x = 5
    · apply Finset.mem_union_right
      by_cases good : ∀ z, G.Adj x z → G.Adj y z → G.degree z = 5
      · obtain ⟨z,e,ne,h⟩ := run x five yx.symm good
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨twice five yx.symm hy e h ne.symm,yx⟩)
      push Not at good
      obtain ⟨z,xz,yz,not5⟩ := good
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨z,Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr yz,not5⟩,
          Finset.mem_inter.mpr ⟨hx,(G.mem_neighborFinset _ _).mpr xz.symm⟩⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,five⟩)
  rw [load,row]
  change G.degree y ≤ N.card + (2 * N.card + S.card)
  rw [← G.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add_right size _)) _))

end Budget
end
end FourColor.Augment.Local.Port.Wheel
