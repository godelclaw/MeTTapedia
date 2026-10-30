import MettapediaFourColor.SphericalStellation
import MettapediaFourColor.IntrinsicPieceEmbeddings
import MettapediaFourColor.SimplicialPieceRecognition

/-!
# Intrinsic recognition of simultaneous face insertions

The old graph remains an induced subgraph. Every new vertex has exactly
the three vertices of its actual triangular face as neighbours. These
facts, rather than a supplied construction tree, prove the intrinsic
Eulerian-piece recognition condition for the resulting spherical graph.
-/

namespace FourColor.StellationRecognition

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24StellarRotationSystem GoertzelV24StellarSubdivision
open SphericalStellation IntrinsicEulerianPieces

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : SimpleGraphDartRotation.Data G)

theorem old_adj {u v : V} :
    (graph G rotation).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := by
  constructor
  · rintro ⟨a,first,second⟩
    rcases a with a | a | a <;>
      simp only [native,rotationSystem_vertOf,rotationSystem_alpha,
        stellarFlip_old,stellarFlip_apex,stellarFlip_rim,
        stellarVertOf_old,stellarVertOf_apex,stellarVertOf_rim,
        Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at first second
    exact first ▸ second ▸ a.adj
  · intro adjacent
    exact ⟨old ⟨(u,v),adjacent⟩,rfl,rfl⟩

def oldEmbedding : G ↪g graph G rotation where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := old_adj G rotation

def neighbours (f : OrbitFace rotation.toRotationSystem) :
    Finset (StellarVertex rotation.toRotationSystem) :=
  (orbitFaceDarts rotation.toRotationSystem f).image
    (fun d => Sum.inl (rotation.toRotationSystem.vertOf (rotation.toRotationSystem.alpha d)))

theorem neighbours_cover (f : OrbitFace rotation.toRotationSystem)
    (w : StellarVertex rotation.toRotationSystem)
    (adjacent : (graph G rotation).Adj (Sum.inr f) w) : w ∈ neighbours G rotation f := by
  obtain ⟨a,first,second⟩ := adjacent
  rcases a with a | a | a <;>
    simp only [native,rotationSystem_vertOf,rotationSystem_alpha,
      stellarFlip_old,stellarFlip_apex,stellarFlip_rim,
      stellarVertOf_old,stellarVertOf_apex,stellarVertOf_rim,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at first second
  exact Finset.mem_image.mpr ⟨a,(mem_orbitFaceDarts_iff _ _ _).mpr first,second⟩

theorem neighbours_small (sphere : SphericalSixStarSupply.Sphere G rotation)
    (f : OrbitFace rotation.toRotationSystem) : (neighbours G rotation f).card ≤ 3 := by
  have bound := Finset.card_image_le (s := orbitFaceDarts rotation.toRotationSystem f)
    (f := fun d => (Sum.inl (rotation.toRotationSystem.vertOf
      (rotation.toRotationSystem.alpha d)) : StellarVertex rotation.toRotationSystem))
  exact bound.trans_eq (sphere.triangles f)

theorem neighbours_clique (sphere : SphericalSixStarSupply.Sphere G rotation)
    (f : OrbitFace rotation.toRotationSystem) :
    (graph G rotation).IsClique (↑(neighbours G rotation f) : Set _) := by
  intro u hu v hv different
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
  have same := ((mem_orbitFaceDarts_iff _ _ _).mp ha).trans
    ((mem_orbitFaceDarts_iff _ _ _).mp hb).symm
  have old := TriangularFaceVertices.target_adjacent rotation.toRotationSystem
    (EulerianSphere.ofSimple rotation sphere) same
    (fun equal => different (congrArg Sum.inl equal))
  obtain ⟨d,first,second⟩ := old
  apply (old_adj G rotation).mpr
  exact first ▸ second ▸ d.adj

theorem recognized (sphere : SphericalSixStarSupply.Sphere G rotation)
    (original : RecognizedPieces G Finset.univ) :
    RecognizedPieces (graph G rotation) Finset.univ := by
  let core := Finset.univ.map (oldEmbedding G rotation).toEmbedding
  apply SimplicialPieceRecognition.recognized_extension (graph G rotation)
    (core := core) (Finset.subset_univ _)
  · exact IntrinsicPieceEmbeddings.recognized_map (oldEmbedding G rotation) original
  · intro v _ fresh
    rcases v with v | f
    · exact False.elim (fresh (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩))
    · exact ⟨neighbours G rotation f,neighbours_clique G rotation sphere f,
        neighbours_small G rotation sphere f,neighbours_cover G rotation f⟩

theorem four_colourable (sphere : SphericalSixStarSupply.Sphere G rotation)
    (original : RecognizedPieces G Finset.univ) : (graph G rotation).Colorable 4 :=
  IntrinsicEulerianPieces.four_colourable _ (recognized G rotation sphere original)

end
end FourColor.StellationRecognition
