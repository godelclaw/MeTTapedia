import MettapediaFourColor.StellationRecognition
import MettapediaFourColor.SimplicialSphericalPruning

/-!
# Arbitrarily selected triangular face insertions

Retain the old graph and insert an apex in each selected face. Both the
spherical rotation and intrinsic recognition are derived. Shared edges
and vertices impose no independence condition on the selection.
-/

namespace FourColor.SelectedFaceInsertions

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarRotationSystem
open SphericalStellation IntrinsicEulerianPieces

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : SimpleGraphDartRotation.Data G)

def faceEmbedding : OrbitFace rotation.toRotationSystem ↪ StellarVertex rotation.toRotationSystem :=
  ⟨Sum.inr,Sum.inr_injective⟩

def oldVertices : Finset (StellarVertex rotation.toRotationSystem) :=
  Finset.univ.map (StellationRecognition.oldEmbedding G rotation).toEmbedding

def vertices (chosen : Finset (OrbitFace rotation.toRotationSystem)) :
    Finset (StellarVertex rotation.toRotationSystem) :=
  oldVertices G rotation ∪ chosen.map (faceEmbedding G rotation)

def graph (chosen : Finset (OrbitFace rotation.toRotationSystem)) :=
  (SphericalStellation.graph G rotation).induce (↑(vertices G rotation chosen) : Set _)

theorem vertex_count (chosen : Finset (OrbitFace rotation.toRotationSystem)) :
    (vertices G rotation chosen).card = Fintype.card V + chosen.card := by
  have separate : Disjoint (oldVertices G rotation) (chosen.map (faceEmbedding G rotation)) := by
    apply Finset.disjoint_left.mpr
    intro w old fresh
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp old
    obtain ⟨b,_,eq⟩ := Finset.mem_map.mp fresh
    cases eq
  rw [vertices,Finset.card_union_of_disjoint separate]
  simp [oldVertices]

theorem carrier_count (chosen : Finset (OrbitFace rotation.toRotationSystem)) :
    Fintype.card ↥(↑(vertices G rotation chosen) : Set (StellarVertex rotation.toRotationSystem)) = Fintype.card V + chosen.card := by
  calc
    _ = Fintype.card {v // v ∈ vertices G rotation chosen} :=
      Fintype.card_congr (Equiv.refl _)
    _ = (vertices G rotation chosen).card := Fintype.card_coe _
    _ = _ := vertex_count G rotation chosen

theorem new_member (chosen : Finset (OrbitFace rotation.toRotationSystem))
    {f : OrbitFace rotation.toRotationSystem} (member : f ∈ chosen) :
    Sum.inr f ∈ vertices G rotation chosen :=
  Finset.mem_union_right _ (Finset.mem_map.mpr ⟨f,member,rfl⟩)

theorem old_member (chosen : Finset (OrbitFace rotation.toRotationSystem)) (v : V) :
    Sum.inl v ∈ vertices G rotation chosen :=
  Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v,Finset.mem_univ v,rfl⟩)

theorem new_edge (chosen : Finset (OrbitFace rotation.toRotationSystem))
    (d : rotation.toRotationSystem.D) (member : dartOrbitFace rotation.toRotationSystem d ∈ chosen) :
    (graph G rotation chosen).Adj
      ⟨Sum.inr (dartOrbitFace rotation.toRotationSystem d),new_member G rotation chosen member⟩
      ⟨Sum.inl (rotation.toRotationSystem.vertOf (rotation.toRotationSystem.alpha d)),
        old_member G rotation chosen _⟩ := by
  exact ⟨GoertzelV24StellarSubdivision.rim d,rfl,rfl⟩

theorem exists_sphere (sphere : SphericalSixStarSupply.Sphere G rotation)
    (large : 4 ≤ Fintype.card V) (chosen : Finset (OrbitFace rotation.toRotationSystem)) :
    ∃ data : SimpleGraphDartRotation.Data (graph G rotation chosen),
      SphericalSixStarSupply.Sphere _ data := by
  apply SimplicialSphericalPruning.retained (SphericalStellation.graph G rotation)
    (data G rotation sphere) (SphericalStellation.sphere G rotation sphere)
  · rw [vertex_count]
    omega
  · intro v missing
    rcases v with v | f
    · exact False.elim (missing (old_member G rotation chosen v))
    · exact ⟨StellationRecognition.neighbours G rotation f,
        StellationRecognition.neighbours_clique G rotation sphere f,
        StellationRecognition.neighbours_small G rotation sphere f,
        StellationRecognition.neighbours_cover G rotation f⟩

def data (sphere : SphericalSixStarSupply.Sphere G rotation)
    (large : 4 ≤ Fintype.card V) (chosen : Finset (OrbitFace rotation.toRotationSystem)) :
    SimpleGraphDartRotation.Data (graph G rotation chosen) :=
  (exists_sphere G rotation sphere large chosen).choose

theorem sphere (original : SphericalSixStarSupply.Sphere G rotation)
    (large : 4 ≤ Fintype.card V) (chosen : Finset (OrbitFace rotation.toRotationSystem)) :
    SphericalSixStarSupply.Sphere _ (data G rotation original large chosen) :=
  (exists_sphere G rotation original large chosen).choose_spec

theorem recognized (sphere : SphericalSixStarSupply.Sphere G rotation)
    (original : RecognizedPieces G Finset.univ)
    (chosen : Finset (OrbitFace rotation.toRotationSystem)) :
    RecognizedPieces (graph G rotation chosen) Finset.univ := by
  apply IntrinsicPieceEmbeddings.recognized_induced
  apply SimplicialPieceRecognition.recognized_extension (SphericalStellation.graph G rotation)
    (core := oldVertices G rotation) Finset.subset_union_left
  · exact IntrinsicPieceEmbeddings.recognized_map (StellationRecognition.oldEmbedding G rotation) original
  · intro v _ fresh
    rcases v with v | f
    · exact False.elim (fresh (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩))
    · exact ⟨StellationRecognition.neighbours G rotation f,
        StellationRecognition.neighbours_clique G rotation sphere f,
        StellationRecognition.neighbours_small G rotation sphere f,
        StellationRecognition.neighbours_cover G rotation f⟩

theorem four_colourable (sphere : SphericalSixStarSupply.Sphere G rotation)
    (original : RecognizedPieces G Finset.univ)
    (chosen : Finset (OrbitFace rotation.toRotationSystem)) : (graph G rotation chosen).Colorable 4 :=
  IntrinsicEulerianPieces.four_colourable _ (recognized G rotation sphere original chosen)

end
end FourColor.SelectedFaceInsertions
