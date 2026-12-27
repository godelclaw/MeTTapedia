import MettapediaFourColor.StraightOpen
import MettapediaFourColor.SphericalSixStarSupply

/-!
# Opening a five and a six leaves an edge deficit of sixteen
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

namespace Strip

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [G.LocallyFinite]

theorem surface_count {R : Data G} (sphere : SphericalSixStarSupply.Sphere G R) :
    G.edgeSet.ncard + 6 = 3 * Nat.card V := by
  have curv := SphericalSixStarSupply.curvature G R sphere
  have eq : (∑ x : V, G.degree x) = 2 * G.edgeFinset.card := by
    refine Eq.trans ?_ G.sum_degrees_eq_twice_card_edges
    exact Finset.sum_congr rfl fun v _ => G.degree_instance_independent v _ _
  rw [Finset.sum_sub_distrib,← Nat.cast_sum,eq] at curv
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at curv
  rw [← Set.fintypeCard_eq_ncard,G.card_edgeSet,Nat.card_eq_fintype_card]
  omega

variable {s : Strip G 1}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem opening_count [Finite V] (t : s.Seat)
    (five : G.degree (s.c 0) = 5) (six : G.degree (s.c 1) = 6)
    (room : G.edgeSet.ncard + 6 ≤ 3 * Nat.card V) :
    s.opened.edgeSet.ncard + 16 ≤ 3 * Nat.card V := by
  classical
  let _ := Fintype.ofFinite V
  have size (i : ℕ) : (G.incidenceSet (s.c i)).ncard = G.degree (s.c i) := by
    rw [← Set.fintypeCard_eq_ncard,G.card_incidenceSet_eq_degree]
  have sum := Set.ncard_union_add_ncard_inter (G.incidenceSet (s.c 0)) (G.incidenceSet (s.c 1))
  rw [G.incidenceSet_inter_incidenceSet_of_adj t.middle,Set.ncard_singleton,
    size,size,five,six] at sum
  have separate (i : ℕ) (h : i ≤ 1) :
      Disjoint s.opened.edgeSet (G.incidenceSet (s.c i)) := by
    refine Set.disjoint_left.mpr ?_
    rintro ⟨x,y⟩ e f
    change s.opened.Adj x y at e
    rcases Sym2.mem_iff.mp f.2 with a|a
    · exact e.2.1 i h a
    exact e.2.2 i h a
  have sub : s.opened.edgeSet ⊆ G.edgeSet := by
    rintro ⟨x,y⟩ e
    exact (show s.opened.Adj x y from e).1
  have le := Set.ncard_mono (Set.union_subset sub
    (Set.union_subset (G.incidenceSet_subset (s.c 0)) (G.incidenceSet_subset (s.c 1))))
  rw [Set.ncard_union_eq (Disjoint.union_right (separate 0 (by decide)) (separate 1 le_rfl))] at le
  omega

end Strip

end
end FourColor.Augment.Local.Straight
