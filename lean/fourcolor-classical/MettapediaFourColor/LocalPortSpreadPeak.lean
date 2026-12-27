import MettapediaFourColor.LocalPortSpreadPole

/-!
# Every old end persists at the same face in a maximum cut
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

include sphere

theorem distinct (far : Apart D p n) (a : d ∈ marked G (req G p))
    (b : e ∈ marked G (req G p)) (eq : left D d = left D e) : d = e := by
  by_cases z : d.edge = e.edge
  · rcases (dart_edge_eq_iff d e).mp z with t|t
    · exact t
    subst d
    exact (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere e eq.symm).elim
  have t := far d a e b z
  rw [eq,dist_self] at t
  omega

theorem reflects (far : Apart D p n) (a : d ∈ marked G (req G p)) (q : V → F2) :
    ∃ t ∈ marked G (req G q), left D t = left D d := by
  obtain ⟨t,b,h,_⟩ := leaves (D := D) (A := fun x => x = left D d) q rfl
    (fun e z => ⟨distinct sphere far z a,fun k => k ▸ rfl⟩) a
  exact ⟨t,b,h⟩

def faces (D : Data G) (p : V → F2) := (marked G (req G p)).image (left D)

theorem cover (far : Apart D p n) (q : V → F2) : faces D p ⊆ faces D q := by
  intro u h
  obtain ⟨t,b,rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_image.mpr (reflects sphere far b q)

theorem faces_size (far : Apart D p n) : (faces D p).card = (marked G (req G p)).card :=
  Finset.card_image_iff.mpr (fun _ x _ y z => distinct sphere far x y z)

include g

theorem peak (h : Good G p) (far : Apart D p n) : Peak G p := by
  obtain ⟨r,l⟩ := peak_exists G
  have b := (Finset.card_le_card (cover sphere far r)).trans Finset.card_image_le
  rw [faces_size sphere far,Fence.twice h,Fence.twice (l.stable g)] at b
  intro q
  exact le_trans (show size (req G p) ≤ size (req G r) by omega) (l q)

theorem sharp (h : Good G p) (far : Apart D p n) (z : Peak G q) :
    faces D p = faces D q := by
  apply Finset.eq_of_subset_of_card_le (cover sphere far q)
  rw [faces_size sphere far,Fence.twice h]
  refine Finset.card_image_le.trans ?_
  rw [Fence.twice (z.stable g)]
  exact Nat.mul_le_mul_left 2 (z p)

end Spread

end
end FourColor.Augment.Local.Port.Height
