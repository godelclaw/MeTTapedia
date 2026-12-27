import MettapediaFourColor.StraightRootCount

/-!
# Every three distinct differences must account for the full edge deficit
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Rigid

theorem distinct {a b : Ink} (h : a ≠ b) :
    Disjoint (Vertex.chains H p a).edgeSet (Vertex.chains H p b).edgeSet := by
  refine Set.disjoint_left.mpr ?_
  rintro ⟨x,y⟩ e f
  change (Vertex.chains H p a).Adj x y at e
  change (Vertex.chains H p b).Adj x y at f
  exact h (e.2.symm.trans f.2)

theorem sub : (Vertex.chains H p d).edgeSet ⊆ H.edgeSet := by
  rintro ⟨x,y⟩ e
  exact (show (Vertex.chains H p d).Adj x y from e).1

theorem budget [Finite V] {a b c : Ink} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {r s t : List V} (first : Roots (Vertex.chains H p a) r)
    (second : Roots (Vertex.chains H p b) s)
    (third : Roots (Vertex.chains H p c) t) :
    3 * Nat.card V ≤ H.edgeSet.ncard + r.length + s.length + t.length := by
  have room : ((Vertex.chains H p a).edgeSet ∪ (Vertex.chains H p b).edgeSet ∪
      (Vertex.chains H p c).edgeSet) ⊆ H.edgeSet :=
    Set.union_subset (Set.union_subset sub sub) sub
  have e := Set.ncard_mono room
  rw [Set.ncard_union_eq (Disjoint.union_left (distinct ac) (distinct bc)),
    Set.ncard_union_eq (distinct ab)] at e
  have x := root_count first
  have y := root_count second
  have z := root_count third
  omega

end Rigid

end
end FourColor.Augment.Local.Straight
