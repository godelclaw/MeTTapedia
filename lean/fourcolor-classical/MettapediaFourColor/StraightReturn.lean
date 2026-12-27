import MettapediaFourColor.StraightEdges
import MettapediaFourColor.StraightBack

/-!
# Reconstruction on a straight strip with one short end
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
variable (s : Strip G n) {f : V → Ink}

def Side (i : ℕ) (v : V) := G.Adj (s.l i) v ∨ G.Adj (s.r i) v

theorem side_diff (paint : Region.Paints G s.cell f) {i : ℕ} (u : i ≤ n)
    {v : V} (away : s.Off v) (meet : s.Side i v) : f (s.l i) ≠ f v := by
  rcases meet with e|e
  · exact s.off_diff paint e (s.side i u).1 away
  rw [s.equal paint u]
  exact s.off_diff paint e (s.side i u).2 away

/-- The first and last endpoints are adjacent. For odd lengths the
extra back neighbour must touch a side vertex at each end. -/
structure Return : Prop where
  pos : 0 < n
  endpt : s.w = s.last
  edge : G.Adj (s.c 0) s.last
  short : n % 2 = 0 ∨ (s.Side 0 s.z ∧ G.Adj s.last s.z ∧ s.Side n s.z)

theorem free (h : s.Return) (paint : Region.Paints G s.cell f) :
    Starts (f ∘ s.l) (f s.z) (f s.last) n := by
  have joined : f (s.l 0) ≠ f s.last := by
    have top := paint.same 0 (s.l 0) (.inr (.inl rfl)) (s.c 0) (.inl rfl)
    rw [top]
    exact paint.diff h.edge fun j _ => s.last_free j
  apply from_back (s.next_diff paint) joined
  have off : s.Off s.z := fun i l => (s.outer i l).1
  rcases h.short with even|⟨u,v,w⟩
  · exact .inl even
  exact .inr ⟨s.side_diff paint (Nat.zero_le n) off u,
    s.off_diff paint v (fun i l => (s.outer i l).2.2) off,s.side_diff paint le_rfl off w⟩

theorem reconstruct (h : s.Return) (paint : Region.Paints G s.cell f) :
    ∃ g : G.Coloring Ink, ∀ v, s.Off v → g v = f v := by
  obtain ⟨_,u,v,w,p,r,last⟩ := s.free h paint
  obtain ⟨col,out,_⟩ := s.restore paint h.pos r u v (by rw [h.endpt]; exact w) last
  exact ⟨col,out⟩

variable [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (con : G.Connected)

include geo con in
theorem colour (h : s.Return) (small : Region.Supply G) :
    ∃ f, Region.Paints G s.cell f ∧ ∃ g : G.Coloring Ink, ∀ v, s.Off v → g v = f v := by
  obtain ⟨f,paint⟩ := s.paint geo con small
  exact ⟨f,paint,s.reconstruct h paint⟩

end Strip

end
end FourColor.Augment.Local.Straight
