import MettapediaFourColor.StraightDifferenceBudget

/-!
# Equality forces distinct listed roots to lie in different components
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

theorem Roots.remove {i j : V} {l r : List V} (cover : Roots H (l ++ i :: j :: r))
    (h : H.Reachable i j) : Roots H (l ++ j :: r) := by
  intro v
  obtain ⟨x,m,e⟩ := cover v
  rcases List.mem_append.mp m with a|a
  · exact ⟨x,List.mem_append.mpr (.inl a),e⟩
  rcases List.mem_cons.mp a with rfl|a
  · exact ⟨j,by simp,h.symm.trans e⟩
  exact ⟨x,List.mem_append.mpr (.inr a),e⟩

theorem forced [Finite V] {a b c : Ink} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {i j : V} (l r : List V) {s t : List V}
    (first : Roots (Vertex.chains H p a) (l ++ i :: j :: r))
    (second : Roots (Vertex.chains H p b) s)
    (third : Roots (Vertex.chains H p c) t)
    (tight : H.edgeSet.ncard + (l ++ i :: j :: r).length + s.length + t.length
      ≤ 3 * Nat.card V) :
    ¬ (Vertex.chains H p a).Reachable i j := by
  intro path
  have n := budget ab ac bc (first.remove path) second third
  simp only [List.length_append,List.length_cons] at n tight
  omega

end Rigid

end
end FourColor.Augment.Local.Straight
