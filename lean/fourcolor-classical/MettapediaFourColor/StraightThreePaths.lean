import MettapediaFourColor.StraightOffPair

/-!
# Three paths forced by failure at a paired contact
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

namespace Window
variable {s : Window H}

/-- The first two tests use opposite colour pairs of a single
difference. The last uses a different difference. -/
structure Links (s : Window H) (p : V → Ink) : Prop where
  endpt : let K := Vertex.chains H p (p s.u + p s.z)
          K.Reachable s.b s.u ∨ K.Reachable s.b s.v
  outer : let K := Vertex.chains H p (p s.u + p s.z)
          K.Reachable s.w s.j ∨ K.Reachable s.w s.k
  across : (Vertex.chains H p (p s.u + p s.w)).Reachable s.b s.z

theorem links (ok : Vertex.Proper H p) (e : s.Paired p) (a : s.Aligned p)
    (stuck : ¬s.Quick p) : s.Links p := by
  have uz : p s.u ≠ p s.z := e.1.symm ▸ ok s.vz
  have uw := (ok s.wu).symm
  have zw := ok s.zw
  have bz := a.1
  have jw := a.2
  have kw := e.2.symm.trans jw
  have f : p s.u + p s.z ≠ p s.b + p s.w := by
    rw [bz,add_comm (p s.u)]
    exact fun h => uw (add_left_cancel h)
  have g : p s.u + p s.w ≠ p s.b + p s.w := by
    rw [bz]
    exact fun h => uz (add_right_cancel h)
  have x := (ink_zero _ _).not.mpr uz
  have y := (ink_zero _ _).not.mpr uw
  constructor
  · by_contra miss
    obtain ⟨l,r⟩ := not_or.mp miss
    have reach := front ok e a stuck x f
      ⟨l,r,separated (ok s.jb).symm (by rw [jw]; exact f),
        separated (ok s.bk) (by rw [kw]; exact f)⟩
    exact r (reach.trans (show (Vertex.chains H p (p s.u + p s.z)).Adj s.z s.v from
      ⟨s.vz.symm,by rw [← e.1,add_comm]⟩).reachable)
  · by_contra miss
    obtain ⟨l,r⟩ := not_or.mp miss
    refine rear ok e a stuck x f ⟨separated uw.symm ?_,separated ?_ ?_,l,r⟩
    · rw [add_comm (p s.w)]
      exact fun h => zw (add_left_cancel h)
    · rw [← e.1]
      exact uw.symm
    rw [← e.1,add_comm (p s.w)]
    exact fun h => zw (add_left_cancel h)
  · refine front ok e a stuck y g ⟨separated ?_ ?_,separated ?_ ?_,
      separated (ok s.jb).symm (by rw [jw];exact g),separated (ok s.bk) (by rw [kw];exact g)⟩
    · rw [bz]; exact uz.symm
    · rw [bz,add_comm (p s.z)]
      exact fun h => zw (add_left_cancel h.symm)
    · rw [bz,← e.1]; exact uz.symm
    rw [bz,← e.1,add_comm (p s.z)]
    exact fun h => zw (add_left_cancel h.symm)

end Window

end
end FourColor.Augment.Local.Straight
