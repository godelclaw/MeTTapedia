import MettapediaFourColor.BlockedCoreTriangle
import MettapediaFourColor.CoreCliqueShore

/-!
# A blocked core fold gives smaller problems in the same curvature domain

The separator comes from the source geometry. Both shores keep the original
core, remote minimum degree and remote-five budget. Their actual induced
rotations are spherical and strictly smaller. Any two complete smaller
colourings reconstruct through one common palette permutation on the seam.
-/
namespace FourColor.CoreTriangleSplitReduction

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EulerianFourStar CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (d : G.Dart) (four : EulerianSphere.degree rotation.toRotationSystem d.fst = 4)

local notation "R" => rotation.toRotationSystem
local notation "n" => neighbour R d

include sphere four in
theorem supplied (minimum : ∀ v, 3 ≤ G.degree v) (chord : G.Adj (n 0) (n 2))
    (lower : ∀ v, v ≠ n 0 → ¬ G.Adj (n 0) v → 5 ≤ G.degree v)
    (few : (CoreFringeCurvature.remoteFive G (n 0)).card ≤ 5) :
    ∃ left right, ∃ _cut : IntrinsicSphericalAssembly.NativeCut G rotation left right,
      ∃ coreLeft : n 0 ∈ left, ∃ coreRight : n 0 ∈ right,
      (∀ v : ↥(left : Set V), v ≠ CoreCliqueShore.coreVertex (n 0) coreLeft →
        ¬ (G.induce (left : Set V)).Adj (CoreCliqueShore.coreVertex (n 0) coreLeft) v →
        5 ≤ (G.induce (left : Set V)).degree v) ∧
      (∀ v : ↥(right : Set V), v ≠ CoreCliqueShore.coreVertex (n 0) coreRight →
        ¬ (G.induce (right : Set V)).Adj (CoreCliqueShore.coreVertex (n 0) coreRight) v →
        5 ≤ (G.induce (right : Set V)).degree v) ∧
      (CoreFringeCurvature.remoteFive (G.induce (left : Set V))
        (CoreCliqueShore.coreVertex (n 0) coreLeft)).card ≤ 5 ∧
      (CoreFringeCurvature.remoteFive (G.induce (right : Set V))
        (CoreCliqueShore.coreVertex (n 0) coreRight)).card ≤ 5 ∧
      (∀ a : ColouringOn G left (Fin 4), ∀ b : ColouringOn G right (Fin 4),
        ∃ palette : Equiv.Perm (Fin 4), ∃ full : G.Coloring (Fin 4),
          (∀ v (inside : v ∈ left), full v = a ⟨v,inside⟩) ∧
          (∀ v (inside : v ∈ right), full v = palette (b ⟨v,inside⟩))) := by
  obtain ⟨left,right,⟨cut⟩,seam,_⟩ :=
    BlockedCoreTriangle.supplied_cut rotation sphere d four minimum chord
  have member : n 0 ∈ left ∩ right := by rw [seam]; simp
  have near : ∀ v ∈ left ∩ right, v ≠ n 0 → G.Adj (n 0) v := by
    intro v hv different
    rw [seam] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (BlockedCoreTriangle.spoke_edge rotation d 0).symm
    · exact (different rfl).elim
    · exact chord
  have reverse := CliqueShoreGeometry.reverse_split G cut.split
  have memberR : n 0 ∈ right ∩ left := by simpa only [Finset.inter_comm] using member
  have nearR : ∀ v ∈ right ∩ left, v ≠ n 0 → G.Adj (n 0) v := by
    simpa only [Finset.inter_comm] using near
  have lm := CoreCliqueShore.remote_minimum G cut.split (n 0) member near lower
  have rm := CoreCliqueShore.remote_minimum G reverse (n 0) memberR nearR lower
  have lf := (CoreCliqueShore.remote_fives G cut.split (n 0) member near).trans few
  have rf := (CoreCliqueShore.remote_fives G reverse (n 0) memberR nearR).trans few
  exact ⟨left,right,cut,(Finset.mem_inter.mp member).1,(Finset.mem_inter.mp member).2,
    lm,rm,lf,rf,fun a b => IntrinsicSphericalAssembly.reconstruct G rotation cut a b⟩

end
end FourColor.CoreTriangleSplitReduction
