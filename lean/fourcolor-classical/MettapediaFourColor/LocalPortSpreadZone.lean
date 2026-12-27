import MettapediaFourColor.LocalPortSpreadParity

/-!
# Separate the old marks by distance and the two ends of a missed mark by side
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Spread
open Fence FourColor.Augment.Local.Port.Dual
open Dual.Moment.Chamber.LowFaces Dual.Moment.Chamber.SideBit
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {p q : V → F2} {m d e : G.Dart} {n i j : ℕ} {u v : Face D}
  {A : Face D → Prop}

def Apart (D : Data G) (p : V → F2) (n : ℕ) :=
  ∀ d ∈ marked G (req G p), ∀ e ∈ marked G (req G p), d.edge ≠ e.edge →
    2*n < (dualGraph D).dist (left D d) (left D e)

def radius (M : SimpleGraph V) (n : ℕ) (d : G.Dart) :=
  if M.Adj d.fst d.snd then 0 else n

def zone (D : Data G) (A : Face D → Prop) (d : G.Dart) (i : ℕ) (u : Face D) :=
  (A (left D d) ↔ A u) ∧ (dualGraph D).Reachable (left D d) u ∧
    (dualGraph D).dist (left D d) u ≤ i

theorem centre (D : Data G) (A : Face D → Prop) (d : G.Dart) (i : ℕ) :
    zone D A d i (left D d) :=
  ⟨Iff.rfl,.rfl,by rw [dist_self]; omega⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem radius_le (M : SimpleGraph V) (d : G.Dart) (n : ℕ) : radius M n d ≤ n := by
  unfold radius
  split <;> omega

include sphere in
theorem exclusive (far : Apart D p n) (mir : Junction.Mirrors D A M)
    (a : d ∈ marked G (req G p)) (b : e ∈ marked G (req G p))
    (l : i ≤ radius M n d) (r : j ≤ radius M n e)
    (t : zone D A d i u) (w : zone D A e j u) : d = e := by
  by_cases z : d.edge = e.edge
  · rcases (dart_edge_eq_iff d e).mp z with eq|eq
    · exact eq
    subst d
    have same := (mir e).mp (w.1.trans t.1.symm)
    have z := w.2.1.dist_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (w.2.2.trans (by simpa [radius,same] using r : j ≤ 0)))
    have rev : M.Adj e.symm.fst e.symm.snd := same.symm
    rw [radius,ite_eq_left rev] at l
    have y := t.2.1.dist_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (t.2.2.trans l))
    exact (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere e (z.trans y.symm)).elim
  have gt := far d a e b z
  have q := t.2.1.dist_triangle_left (left D e)
  rw [dist_comm (u := u)] at q
  have lt := t.2.2.trans (l.trans (radius_le M d n))
  have rt := w.2.2.trans (r.trans (radius_le M e n))
  omega

end Spread

end
end FourColor.Augment.Local.Port.Height
