import MettapediaFourColor.StraightCrossed

/-!
# An explicit second exchange at the back of the window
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

def finishPivot (s : Window H) (p : V → Ink) :=
  Vertex.flip H p (p s.u + p s.z) s.z

theorem finish_step (ok : Vertex.Proper H p) (e : s.Crossed p) :
    Vertex.Step H p (s.finishPivot p) :=
  ⟨_,(ink_zero _ _).not.mpr (show p s.u ≠ p s.z by
    rw [e.1,← e.2.2.1]; exact (ok s.bk).symm),s.z,rfl⟩

theorem finish_crossed (ok : Vertex.Proper H p) (e : s.Crossed p) (miss : ¬s.Joined p) :
    s.Fill (s.finishPivot p) := by
  obtain ⟨uk,jv,bz,jw⟩ := e
  have uw := (ok s.wu).symm
  have zw := ok s.zw
  have uz : p s.u ≠ p s.z := by rw [uk,← bz]; exact (ok s.bk).symm
  let d := p s.u + p s.z
  let K := Vertex.chains H p d
  let r := s.finishPivot p
  have stay (t : V) (col : p t = p s.w) : r t = p s.w := by
    have off : ¬K.Reachable s.z t := by
      refine separated (by rw [col]; exact zw) ?_
      unfold d
      rw [col,add_comm (p s.u)]
      exact fun h => uw (add_left_cancel h)
    unfold K d at off
    simp [r,finishPivot,Vertex.flip,off,col]
  have z : r s.z = p s.u := by
    simp only [r,finishPivot,Vertex.flip,Reachable.refl,ite_true]
    rw [add_comm (p s.u),←add_assoc,ink_twice,zero_add]
  have u : r s.u = p s.u := by
    have off : ¬K.Reachable s.z s.u := fun h => miss h.symm
    unfold K d at off
    simp [r,finishPivot,Vertex.flip,off]
  obtain ⟨y,yu,yz,yw⟩ := (show ∀ x z w : Ink, ∃ t : Ink, t ≠ x ∧ t ≠ z ∧ t ≠ w
    by decide +kernel) (p s.u) (p s.z) (p s.w)
  have avoid (t : V) (c : p t = p s.u ∨ p t = p s.z) : y ≠ r t := by
    unfold r finishPivot Vertex.flip
    split
    · rcases c with h|h
      · rw [h,←add_assoc,ink_twice,zero_add]; exact yz
      rw [h,add_comm (p s.u),←add_assoc,ink_twice,zero_add]; exact yu
    rcases c with h|h
    · rwa [h]
    rwa [h]
  have v := stay s.v (jv.symm.trans jw)
  change s.Fill r
  exact ⟨p s.z,y,yz.symm,by rw [u]; exact uz.symm,by rwa [v],by rw [z]; exact uz.symm,
    by rwa [stay s.w rfl],by rwa [u],by rwa [stay s.j jw],
    avoid s.b (.inr bz),avoid s.k (.inl uk.symm),by rwa [v]⟩

end Window

end
end FourColor.Augment.Local.Straight
