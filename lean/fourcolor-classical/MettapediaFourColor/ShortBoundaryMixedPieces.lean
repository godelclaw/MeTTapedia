import MettapediaFourColor.ShortBoundaryMixedColouring
import MettapediaFourColor.StraightPoleMixedExamples
import MettapediaFourColor.ShortBoundaryFourChoicePieces

/-!
# One centre with distant exceptions and rational covers on intrinsic pieces
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open IntrinsicCliqueAtoms FourCycleDescent NativeTriangularDual
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24PrimalCycleSpace

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

open Augment.Local.Port.Height.Flood Augment.Local.Straight.Surround

include sphere in
theorem five_remote_colourable (a : V) (few : (Centre.remote G a).card ≤ 5) : G.Colorable 4 :=
  mixed_colourable rotation sphere (Balance.remote_five a few)

include sphere in
theorem remote_pair_colourable (a : V)
    (small : ∀ t ⊆ Centre.remote G a, Separate G t → t.card ≤ 2) : G.Colorable 4 :=
  mixed_colourable rotation sphere (Balance.remote_two a small)

include sphere in
theorem repeated_colourable {n k : ℕ} (p : 0 < n) (cheap : 29*k < 66*n) (s : Fin k → Finset V)
    (good : ∀ i, Centre.Region G (s i))
    (cover : ∀ x ∈ LargeFaces G, n ≤ (Finset.univ.filter fun i => x ∈ s i).card) :
    G.Colorable 4 :=
  mixed_colourable rotation sphere (Balance.repeated p cheap s good (by
    intro x m
    exact (cover x m).trans_eq (congrArg Finset.card (by ext; simp))))

/-- Degrees are measured inside each maximal piece, before gluing.
Different pieces may qualify for different reasons. -/
def MixedPieces (A : SimpleGraph V) : Prop :=
  ∀ s : Finset V, IsMaximalAtom A Finset.univ s → 4 < s.card →
    Balance.MixedCover (A.induce (s : Set V)) ∨
    (∀ v, Even ((A.induce (s : Set V)).degree v)) ∨
    IntrinsicFanAssembly.AntiprismPiece A s

include sphere in
theorem mixed_pieces_colourable (parts : MixedPieces G) : G.Colorable 4 := by
  have each (s : Finset V) (atom : IsMaximalAtom G Finset.univ s) :
      (G.induce (s : Set V)).Colorable 4 := by
    by_cases small : s.card ≤ 4
    · exact IntrinsicEulerianPieces.base_colourable G (Or.inl small)
    obtain ⟨r,geo⟩ := SphericalAtomGeometry.maximal_sphere G rotation sphere s atom
      (lt_of_not_ge small)
    rcases parts s atom (lt_of_not_ge small) with mixed | even | antiprism
    · exact mixed_colourable r geo mixed
    · refine IntrinsicEulerianPieces.base_colourable G (Or.inr ⟨r,geo,fun v => ?_⟩)
      exact (congrArg Even ((G.induce (s : Set V)).degree_instance_independent v _ _)).mp (even v)
    · exact IntrinsicFanAssembly.base_colourable G (Or.inr antiprism)
  obtain ⟨c⟩ := colorable_of_atoms G each
  exact ⟨.mk (fun v => c ⟨v,Finset.mem_univ v⟩) (fun edge => c.valid edge)⟩

end
end FourColor.ShortBoundary
