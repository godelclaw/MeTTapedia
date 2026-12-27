import MettapediaFourColor.LocalPortSpreadPeak

/-!
# Uniqueness of the compulsory edges at a best cut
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

open GoertzelV24CyclicFiveFaceIntersections

include sphere g

theorem only (five : CyclicallyFiveEdgeConnected G)
    (h : Good G p) (far : Apart D p n) (pos : 0 < n) (z : Peak G q)
    (b : d ∈ marked G (req G q)) : d ∈ marked G (req G p) := by
  have shape := sharp sphere g h far z
  have near (t : G.Dart) (a : t ∈ marked G (req G q)) :
      ∃ e ∈ marked G (req G p), left D e = left D t := by
    refine (Finset.mem_image (s := marked G (req G p)) (f := left D)).mp ?_
    change left D t ∈ faces D p
    rw [shape]
    exact Finset.mem_image.mpr ⟨t,a,rfl⟩
  obtain ⟨x,u,l⟩ := near d b
  obtain ⟨y,v,r⟩ := near d.symm ((ticks _).mpr ((ticks d).mp b).symm)
  have link := Dual.Moment.Chamber.SideBit.link sphere d
  have same : x.edge = y.edge := by
    by_contra a
    have d₀ := far x u y v a
    rw [l,r,dist_eq_one_iff_adj.mpr link] at d₀
    omega
  have two := BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sphere
  have uniq := pairwiseUniqueSharedInteriorEdges_of_cyclicallyFiveEdgeConnected D two g.conn
    sphere.spherical sphere.vertexRotationCyclic five
  rcases (dart_edge_eq_iff y x).mp same.symm with eq|eq
  · subst y
    exact (two d (l.symm.trans r)).elim
  subst y
  have e : x = d := (ActualDualRotation.darts D.toRotationSystem two uniq).injective
    (SimpleGraph.Dart.ext _ _ (Prod.ext l r))
  exact e ▸ u

theorem unique (five : CyclicallyFiveEdgeConnected G)
    (h : Good G p) (far : Apart D p n) (pos : 0 < n) (z : Peak G q) :
    req G q = req G p := by
  have eq : marked G (req G q) = marked G (req G p) := by
    apply Finset.eq_of_subset_of_card_le (fun _ b => only sphere g five h far pos z b)
    rw [Fence.twice (z.stable g),Fence.twice h]
    exact Nat.mul_le_mul_left 2 (peak sphere g h far q)
  ext i j
  change G.Adj i j ∧ q i = q j ↔ G.Adj i j ∧ p i = p j
  by_cases a : G.Adj i j
  · let t : G.Dart := ⟨(i,j),a⟩
    rw [and_iff_right a,and_iff_right a]
    exact ((ticks t).symm.trans (by rw [eq]; exact ticks t))
  simp [a]

end Spread

end
end FourColor.Augment.Local.Port.Height
