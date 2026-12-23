import MettapediaFourColor.LocalPortSevenClosed
import MettapediaFourColor.LocalPortSiteCut

/-!
# Changing the opening while retaining the whole support of a split

At a single defect the colour class together with the gap consists
exactly of the primal edges joining equal bits of the dual colouring.
This lets the gap change when the centre changes within the same pair.
The support can branch at the ends of the gap.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}


theorem Reads.support_bit (r : Reads D m.fst m.snd p f)
    (s : Single G m.fst m.snd f) (g : Geometry G) (nz : a ≠ 0) (e : G.Dart) :
    (inkPair G f a).Adj e.fst e.snd ↔ bit a (p (left D e)) = bit a (p (outer D e)) := by
  have eq : p (left D e) + p (outer D e) = f e.edge := by
    by_cases h : e.edge = m.edge
    · have h₀ : amount G f m.fst = 0 := ((entry s).stalled g).mpr s
      simpa only [complete,Pi.add_apply,pulse,h₀,ite_self,add_zero] using r e
    exact r.edge h
  have law : ∀ a x y : Ink, a ≠ 0 → (x+y = 0 ∨ x+y = a ↔ bit a x = bit a y) := by
    decide +kernel
  rw [← law _ _ _ nz,eq]
  exact ⟨fun h => h.2,fun h => ⟨e.adj,h⟩⟩

theorem support_of_bits (g : Geometry G) (nz : a ≠ 0)
    (r : Reads D m.fst m.snd p f) (s : Single G m.fst m.snd f)
    (t : Reads D n.fst n.snd q h) (v : Single G n.fst n.snd h)
    (bits : ∀ x, bit a (p x) = bit a (q x)) :
    inkPair G f a = inkPair G h a := by
  ext x y
  by_cases xy : G.Adj x y
  · let e : G.Dart := ⟨(x,y),xy⟩
    exact (r.support_bit s g nz e).trans ((by rw [bits,bits] :
      bit a (p (left D e)) = bit a (p (outer D e)) ↔
      bit a (q (left D e)) = bit a (q (outer D e))).trans (t.support_bit v g nz e).symm)
  simp [inkPair,xy]

namespace Cycle
include sphere in
theorem mark_at (g : Geometry G) (c : Cycle D u d) (ok : Vertex.Proper (disk D u) p)
    {b : Ink} (eq : word D d p i = b) (other : ∀ l, l ≠ i → b ≠ word D d p l) :
    ∃ f, Single G (d i).fst (d i).snd f ∧ Model D u p (d i) f ∧
      Reads D (d i).fst (d i).snd (centre u p b) f := by
  have v := centre_ok (m := d i) (b := b) ok (by
    intro l mem n
    obtain ⟨j,rfl⟩ := c.onto l mem
    exact other j fun e => n (congrArg d e))
  obtain ⟨o,t⟩ := project D sphere g (d i).adj v
  refine ⟨_,(t.stalled o g).mp ?_,⟨c.mem _,o,_,t,centre_off _ _ _⟩,t⟩
  change centre u p b (left D (d i)) = centre u p b (outer D (d i))
  rw [c.mem,← centre_off _ _ _ _ (outside sphere (c.mem _))]
  exact (ite_eq_left rfl).trans eq.symm

include sphere in
theorem shift_marks (g : Geometry G) (c : Cycle D u d) (ok : Vertex.Proper (disk D u) p)
    (ok' : Vertex.Proper (disk D u) q) (nz : a ≠ 0)
    (bits : ∀ x, bit a (p x) = bit a (q x))
    (start : word D d p i = 0) (old : ∀ l, l ≠ i → 0 ≠ word D d p l)
    (stop : word D d q j = a) (last : ∀ l, l ≠ j → a ≠ word D d q l) :
    ∃ f h, Model D u p (d i) f ∧ Model D u q (d j) h ∧ inkPair G f a = inkPair G h a := by
  obtain ⟨f,s,y,b⟩ := mark_at sphere g c ok start old
  obtain ⟨h,v,z,r⟩ := mark_at sphere g c ok' stop last
  refine ⟨f,h,y,z,support_of_bits g nz b s r v ?_⟩
  intro x
  by_cases e : x = u
  · simp [centre,e,bit]
  rw [← centre_off _ _ _ x e,← centre_off _ _ _ x e,bits]

end Cycle


end
end FourColor.Augment.Local.Port.Dual
