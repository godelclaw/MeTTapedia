import MettapediaFourColor.StraightReleaseB

/-!
# The next failure separates z from both vertices of colour zero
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

theorem release_z (disk : s.Disk) (ok : Vertex.Proper H p)
    (r : s.Row p c 0 2 3 0 2 1 3)
    (path : (Vertex.chains H p (c 3 + c 2)).Reachable s.v s.w) :
    s.Row (Vertex.flip H p (c 1+c 0) s.z) c 0 2 3 0 2 0 3 := by
  rw [add_comm,← (match_diff c).1,add_comm] at path
  have stop' (l : Fin 7) (h : Dual.PlanarCuts.Ordered 2 3 4 l) :
      ¬(Vertex.chains H p (c 1+c 0)).Reachable s.z (s.rim l) :=
    separated_switch disk ok 2 3 4 l h path r.right r.base (e := 0)
      rfl (by decide) (by decide) (by decide)
  have miss (t : V) (no : ¬(Vertex.chains H p (c 1+c 0)).Reachable s.z t) :
      Vertex.flip H p (c 1+c 0) s.z t = p t := by simp [Vertex.flip,no]
  exact ⟨(miss _ (stop' 5 (by unfold Dual.PlanarCuts.Ordered; decide))).trans r.left,
    off r.base r.front (by decide) (by decide),off r.base r.back (by decide) (by decide),
    (miss _ (stop' 1 (by unfold Dual.PlanarCuts.Ordered; decide))).trans r.next,
    off r.base r.right (by decide) (by decide),vertex r.base 0,
    off r.base r.top (by decide) (by decide)⟩

theorem lift_w (r : s.Row p c 0 2 3 0 2 1 3)
    (away : ¬(Vertex.chains H p (c 3+c 2)).Reachable s.v s.w) :
    s.Fill (Vertex.flip H p (c 3+c 2) s.w) := by
  let f := Vertex.flip H p (c 3+c 2) s.w
  have u : f s.u = c 0 := off r.top r.left (by decide) (by decide)
  have k : f s.k = c 0 := off r.top r.next (by decide) (by decide)
  have z : f s.z = c 1 := off r.top r.base (by decide) (by decide)
  have w : f s.w = c 2 := vertex r.top _
  have stay : ¬(Vertex.chains H p (c 3+c 2)).Reachable s.w s.v := fun h => away h.symm
  have v : f s.v = c 2 := by simp [f,Vertex.flip,stay,r.right]
  have j : c 1 ≠ f s.j := avoid r.top (by decide) (by decide)
    (by rw [r.front]; exact diff c (by decide))
  have b : c 1 ≠ f s.b := avoid r.top (by decide) (by decide)
    (by rw [r.back]; exact diff c (by decide))
  change s.Fill f
  refine ⟨c 3,c 1,?_⟩
  simp only [Fit,u,v,z,w,k]
  repeat' first | constructor | assumption | exact diff c (by decide)

theorem fourth (disk : s.Disk) (ok : Vertex.Proper H p)
    (r : s.Row p c 0 2 3 0 2 1 3) :
    ∃ f, Vertex.Step H p f ∧ Vertex.Proper H f ∧
      (s.Fill f ∨ (f = Vertex.flip H p (c 1+c 0) s.z ∧ s.Row f c 0 2 3 0 2 0 3)) := by
  by_cases path : (Vertex.chains H p (c 3+c 2)).Reachable s.v s.w
  · exact ⟨_,⟨_,nz c (by decide),_,rfl⟩,Vertex.flip_proper ok,
      .inr ⟨rfl,release_z disk ok r path⟩⟩
  exact ⟨_,⟨_,nz c (by decide),_,rfl⟩,Vertex.flip_proper ok,.inl (lift_w r path)⟩

end Window

end
end FourColor.Augment.Local.Straight
