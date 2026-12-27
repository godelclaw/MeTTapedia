import MettapediaFourColor.StraightTurnV

/-!
# A second separating path releases the back vertex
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

variable {c : Names}
open Names

theorem release_b (disk : s.Disk) (ok : Vertex.Proper H p)
    (r : s.Row p c 0 2 1 0 2 1 3)
    (path : (Vertex.chains H p (c 0 + c 2)).Reachable s.u s.v) :
    s.Row (Vertex.flip H p (c 1+c 3) s.b) c 0 2 3 0 2 1 3 := by
  rw [(match_diff c).2] at path
  have stop' (l : Fin 7) (h : Dual.PlanarCuts.Ordered 5 0 2 l) :
      ¬(Vertex.chains H p (c 1+c 3)).Reachable s.b (s.rim l) :=
    separated_switch disk ok 5 0 2 l h path r.left r.back (e := 3)
      rfl (by decide) (by decide) (by decide)
  have miss (t : V) (no : ¬(Vertex.chains H p (c 1+c 3)).Reachable s.b t) :
      Vertex.flip H p (c 1+c 3) s.b t = p t := by simp [Vertex.flip,no]
  exact ⟨off r.back r.left (by decide) (by decide),off r.back r.front (by decide) (by decide),
    vertex r.back 3,off r.back r.next (by decide) (by decide),
    off r.back r.right (by decide) (by decide),
    (miss _ (stop' 3 (by unfold Dual.PlanarCuts.Ordered; decide))).trans r.base,
    (miss _ (stop' 4 (by unfold Dual.PlanarCuts.Ordered; decide))).trans r.top⟩

theorem third (disk : s.Disk) (ok : Vertex.Proper H p)
    (r : s.Row p c 0 2 1 0 2 1 3) :
    ∃ f, Vertex.Step H p f ∧ Vertex.Proper H f ∧
      (s.Fill f ∨ (f = Vertex.flip H p (c 1+c 3) s.b ∧ s.Row f c 0 2 3 0 2 1 3)) := by
  by_cases path : (Vertex.chains H p (c 0+c 2)).Reachable s.u s.v
  · exact ⟨_,⟨_,nz c (by decide),_,rfl⟩,Vertex.flip_proper ok,
      .inr ⟨rfl,release_b disk ok r path⟩⟩
  exact ⟨_,⟨_,nz c (by decide),_,rfl⟩,Vertex.flip_proper ok,.inl (lift_v r path)⟩

end Window

end
end FourColor.Augment.Local.Straight
