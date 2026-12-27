import MettapediaFourColor.FourCycleAssembly
import MettapediaFourColor.IntrinsicFanAssembly
import MettapediaFourColor.SphericalAtomGeometry

/-!
# Arbitrary assemblies of low-degree, Eulerian and antiprism pieces
-/
namespace FourColor.FourCycleDescent

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open IntrinsicSphericalAssembly IntrinsicCliqueAtoms

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

/-- Degrees are measured inside each maximal piece, before gluing.
Different pieces may qualify for different reasons. -/
def Pieces (A : SimpleGraph V) : Prop :=
  ∀ s : Finset V, IsMaximalAtom A Finset.univ s → 4 < s.card →
    (∀ v, (A.induce (s : Set V)).degree v ≤ 6) ∨
    (∀ v, Even ((A.induce (s : Set V)).degree v)) ∨
    IntrinsicFanAssembly.AntiprismPiece A s

include sphere in
theorem pieces_colourable (parts : Pieces G) : G.Colorable 4 := by
  have each (s : Finset V) (atom : IsMaximalAtom G Finset.univ s) :
      (G.induce (s : Set V)).Colorable 4 := by
    by_cases small : s.card ≤ 4
    · exact IntrinsicEulerianPieces.base_colourable G (Or.inl small)
    obtain ⟨r,geo⟩ := SphericalAtomGeometry.maximal_sphere G rotation sphere s atom
      (lt_of_not_ge small)
    rcases parts s atom (lt_of_not_ge small) with low | even | antiprism
    · exact colourable r geo low
    · refine IntrinsicEulerianPieces.base_colourable G (Or.inr ⟨r,geo,fun v => ?_⟩)
      exact (congrArg Even ((G.induce (s : Set V)).degree_instance_independent v _ _)).mp (even v)
    · exact IntrinsicFanAssembly.base_colourable G (Or.inr antiprism)
  obtain ⟨c⟩ := colorable_of_atoms G each
  exact ⟨.mk (fun v => c ⟨v,Finset.mem_univ v⟩) (fun edge => c.valid edge)⟩

end
end FourColor.FourCycleDescent
