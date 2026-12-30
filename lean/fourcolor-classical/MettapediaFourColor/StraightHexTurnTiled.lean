import MettapediaFourColor.HexTurnDensity
import MettapediaFourColor.StraightHexTurn
import MettapediaFourColor.StraightBasinGain
import MettapediaFourColor.TriangularRotationSphere

/-!
# Disjoint pentagon triples in a cubic map
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood Port.Wheel.Parallel
attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open Surround EvenWheelBoundaryReading HexTurn

theorem two_links {W : Type} [Finite W] {H : SimpleGraph W} [H.LocallyFinite] {R : Data H}
    (geo : WheelGeometricDomain.Data R) (x : W) : HexTurn.Link H x := by
  intro y e
  let d : H.Dart := ⟨(x,y),e⟩
  let n := H.degree x - 5
  have num : H.degree d.fst = n + 5 := (Nat.sub_add_cancel (geo.minimum_degree x)).symm
  have edge := petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial
  have first : petal R d (0 : Index n) = y := rfl
  refine ⟨petal R d ((0 : Index n)-1),petal R d ((0 : Index n)+1),
    fun eq => steps 0 (petal_injective R d geo.cyclic num eq),?_⟩
  intro w
  constructor
  · rintro ⟨xw,yw⟩
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n+5) num xw
    rw [← first] at yw
    rcases (edge 0 i).mp yw with h|h
    · exact .inr (congrArg (petal R d) h)
    · exact .inl (congrArg (petal R d) (eq_sub_iff_add_eq.mpr h.symm))
  rintro (rfl|rfl)
  · exact ⟨petal_adjacent R d _,first ▸ (edge 0 _).mpr (.inr (sub_add_cancel _ _).symm)⟩
  exact ⟨petal_adjacent R d _,first ▸ (edge 0 _).mpr (.inl rfl)⟩

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G) (six : CubicDualInternallySixConnected G)
include g six
local notation "H" => (dual D sph)
local notation "B" => (Port.Height.Flood.turn D sph (unique_edges D sph g (And.left six)))

theorem tiled_sphere : SphericalSixStarSupply.Sphere H B := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  exact TriangularRotationSphere.of_curvature B geo.triangular
    (Port.Height.Flood.connected D sph) geo.cyclic (dual_euler D sph g six)

variable {s : V → F2} {U : Finset V} (state : Narrow G s U)
  {T : Face D → Prop}

theorem tiled_tait (deg : ∀ x, T x → (H).degree x = 5)
    (tr : Triples H T) (cov : HexTurn.Covered H T) : TaitColorable G := by
  have geo := geometry D sph (unique_edges D sph g six.1) g six
  obtain ⟨_,m⟩ := all_matches B (tiled_sphere D sph g six)
    (D := T) (fun x hx => ((H).degree_instance_independent x _ _).trans (deg x hx))
    (two_links geo) tr cov
  exact turn_tait D sph g (packed_of_triples (D := T)
    (fun x hx => ((H).degree_instance_independent x _ _).trans (deg x hx))
    (fun x _ => two_links geo x) tr) cov m

include state in
theorem tiled_gain (deg : ∀ x, T x → (H).degree x = 5)
    (tr : Triples H T) (cov : HexTurn.Covered H T) : ∃ r, Better G s r :=
  gain_of_tait g state (tiled_tait D sph g six deg tr cov)

/-- In a surviving dual every packing of disjoint pentagon triples
leaves room for at least two unmarked triangles. -/
def TwoFree {W : Type} [Fintype W] (K : SimpleGraph W) [K.LocallyFinite] : Prop :=
  ∀ T, (∀ x, T x → K.degree x = 5) → Triples K T →
    5 * Net.marks T + 9 ≤ 3 * Fintype.card W ∧
      12 ≤ Net.flags K (¬T ·) (¬T ·) (¬T ·)

include state in
theorem two_free_of_fail (fail : ¬∃ r, Better G s r) : TwoFree H := by
  intro T deg tr
  apply Net.twelve_flags H T B (tiled_sphere D sph g six)
    (fun x hx => ((H).degree_instance_independent x _ _).trans (deg x hx))
    (two_links (geometry D sph (unique_edges D sph g six.1) g six)) tr
  exact fun cov => fail (tiled_gain D sph g six state deg tr cov)

include state in
theorem density_gain (deg : ∀ x, T x → (H).degree x = 5)
    (tr : Triples H T)
    (bound : 3 * Fintype.card (Face D) ≤ 5 * Net.marks T + 6) :
    ∃ r, Better G s r := by
  by_contra fail
  have sm : 5 * Net.marks T + 9 ≤ 3 * Fintype.card (Face D) :=
    (two_free_of_fail D sph g six state fail T deg tr).1
  omega

end
end Sphere
end FourColor.Augment.Local.Straight
