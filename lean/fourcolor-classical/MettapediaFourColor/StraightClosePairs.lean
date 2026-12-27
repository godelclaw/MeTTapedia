import MettapediaFourColor.StraightReleaseZ

/-!
# Closing the pairs with the opposite agreement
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

theorem lift_b (r : s.Row p c 0 2 3 0 2 0 3)
    (away : ¬(Vertex.chains H p (c 3+c 1)).Reachable s.b s.w) :
    s.Fill (Vertex.flip H p (c 3+c 1) s.b) := by
  let f := Vertex.flip H p (c 3+c 1) s.b
  have t : s.Row f c 0 2 1 0 2 0 3 :=
    ⟨off r.back r.left (by decide) (by decide),off r.back r.front (by decide) (by decide),
     vertex r.back 1,off r.back r.next (by decide) (by decide),
     off r.back r.right (by decide) (by decide),off r.back r.base (by decide) (by decide),
     by simp [f,Vertex.flip,away,r.top]⟩
  change s.Fill f
  refine ⟨c 1,c 3,?_⟩
  simp only [Fit,t.left,t.front,t.back,t.next,t.right,t.base,t.top]
  repeat' first | constructor | exact diff c (by decide)

/-- If b still cannot be separated from w, u and v can be
separated. Swap on the v side to restore both equalities. -/
theorem fifth (disk : s.Disk) (ok : Vertex.Proper H p)
    (r : s.Row p c 0 2 3 0 2 0 3) :
    ∃ f, Vertex.Step H p f ∧ Vertex.Proper H f ∧
      (s.Fill f ∨ (f = Vertex.flip H p (c 0+c 2) s.v ∧ s.Row f c 0 2 3 2 0 2 3)) := by
  by_cases path : (Vertex.chains H p (c 3+c 1)).Reachable s.b s.w
  · rw [add_comm,←(match_diff c).2] at path
    have sep : ¬(Vertex.chains H p (c 0+c 2)).Reachable s.u s.v :=
      separated_switch disk ok 4 5 0 2 (by unfold Dual.PlanarCuts.Ordered; decide)
        path.symm r.top r.left (e := 2) rfl (by decide) (by decide) (by decide)
    exact ⟨_,⟨_,nz c (by decide),_,rfl⟩,Vertex.flip_proper ok,
      .inr ⟨rfl,turn_v r (by decide) (by decide) (.inl rfl) sep⟩⟩
  exact ⟨_,⟨_,nz c (by decide),_,rfl⟩,Vertex.flip_proper ok,.inl (lift_b r path)⟩

end Window

end
end FourColor.Augment.Local.Straight
