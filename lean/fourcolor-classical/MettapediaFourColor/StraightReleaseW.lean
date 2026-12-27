import MettapediaFourColor.StraightNames

/-!
# The first failure releases w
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

/-- A path from u to z keeps w out of both the j and v components. -/
theorem release_w (disk : s.Disk) (ok : Vertex.Proper H p)
    (r : s.Row p c 0 2 1 0 2 1 2) (path : s.Joined p) :
    s.Row (Vertex.flip H p (c 2 + c 3) s.w) c 0 2 1 0 2 1 3 := by
  unfold Joined at path
  rw [r.left,r.base,(match_diff c).1] at path
  have stop' (l : Fin 7) (h : Dual.PlanarCuts.Ordered 3 4 5 l) :
      ¬(Vertex.chains H p (c 2+c 3)).Reachable s.w (s.rim l) :=
    separated_switch disk ok 3 4 5 l h path.symm r.base r.top (e := 3)
      rfl (by decide) (by decide) (by decide)
  have miss (t : V) (eq : p t = c 2)
      (no : ¬(Vertex.chains H p (c 2+c 3)).Reachable s.w t) :
      Vertex.flip H p (c 2+c 3) s.w t = c 2 := by simp [Vertex.flip,no,eq]
  refine ⟨off r.top r.left (by decide) (by decide),miss _ r.front ?_,
    off r.top r.back (by decide) (by decide),off r.top r.next (by decide) (by decide),
    miss _ r.right ?_,off r.top r.base (by decide) (by decide),vertex r.top 3⟩
  · exact stop' 6 (by unfold Dual.PlanarCuts.Ordered; decide)
  exact stop' 2 (by unfold Dual.PlanarCuts.Ordered; decide)

/-- If no two switches fill the centres, the prescribed first two
switches expose the next window. -/
theorem second (disk : s.Disk) (ok : Vertex.Proper H p)
    (r : s.Row p c 0 2 1 2 0 1 2) (back : s.Back p) :
    ∃ q, Vertex.Step H p q ∧ ∃ f, Vertex.Step H q f ∧ Vertex.Proper H f ∧
      (s.Fill f ∨ (q = s.pivot p ∧
       f = Vertex.flip H q (c 2+c 3) s.w ∧ s.Row f c 0 2 1 0 2 1 3)) := by
  have e : s.Paired p := ⟨r.left.trans r.right.symm,r.front.trans r.next.symm⟩
  have a : s.Aligned p := ⟨r.back.trans r.base.symm,r.front.trans r.top.symm⟩
  have apart := apart_of_back disk ok e a back
  by_cases path : s.Joined (s.pivot p)
  · obtain ⟨⟨uk,jv,bz,jw⟩,u,z,w⟩ := pivot_values ok e a apart
    have row : s.Row (s.pivot p) c 0 2 1 0 2 1 2 :=
      ⟨u.trans r.left,jw.trans (w.trans r.top),bz.trans (z.trans r.base),
       uk.symm.trans (u.trans r.left),jv.symm.trans (jw.trans (w.trans r.top)),
       z.trans r.base,w.trans r.top⟩
    have good : Vertex.Proper H (s.pivot p) := Vertex.flip_proper ok
    exact ⟨_,pivot_step ok s,_,⟨_,nz c (by decide),_,rfl⟩,
      Vertex.flip_proper good,.inr ⟨rfl,rfl,release_w disk good row path⟩⟩
  obtain ⟨q,f,h,j,g,l⟩ := pivot_repair ok e a apart path
  exact ⟨q,h,f,j,g,.inl l⟩

end Window

end
end FourColor.Augment.Local.Straight
