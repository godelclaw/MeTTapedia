import MettapediaFourColor.NativeFacialDegree
import MettapediaFourColor.NativeNormalizedLabels
import MettapediaFourColor.SourceTait
import MettapediaFourColor.NativeInducedShore

/-!
# A spherical rotation with digons supplies a faithful triangular normal form

The reference carrier keeps the actual darts, edges and labelled vertex
orbits. Native facial normalization retains exactly the original triangular
incidences. Connectedness, Euler equality and the two/three-face condition
are geometric inputs; no colouring or successful normalization is assumed.
-/
namespace FourColor.NativeRotationFacialNormalization

open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24StellarRotationSystem GoertzelV24ConnectedMapEulerBound
open ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E)

abbrev carrier := SourceConstruction.sourceMap R
abbrev Form := NativeFacialNormalization.Form (rotationPrimalGraph R) (carrier R) R.vertOf

theorem label_constant (x : R.D) : R.vertOf ((carrier R).node x) = R.vertOf x := by
  change R.vertOf (R.rho.symm x) = R.vertOf x
  have same := R.vert_rho (R.rho.symm x)
  rw [R.rho.apply_symm_apply] at same
  exact same.symm

theorem faithful (cyclic : VertexRotationCyclic R) (x y : R.D) :
    (carrier R).CNode x y ↔ R.vertOf x = R.vertOf y := by
  constructor
  · exact congr_of_sameCycle (F := R.vertOf) (label_constant R)
  · intro same
    change R.rho⁻¹.SameCycle x y
    rw [sameCycle_inv]
    exact cyclic x y same

theorem loopless : (carrier R).Loopless := by
  intro x same
  exact R.no_self_loops x
    (congr_of_sameCycle (F := R.vertOf) (label_constant R) same)

theorem connected (connected : (rotationPrimalGraph R).Connected)
    (cyclic : VertexRotationCyclic R) : (carrier R).Connected := by
  change (carrier R).compCount = 1
  rw [carrier,SourceConstruction.sourceMap,
    Mettapedia.GraphTheory.Hypermap.Reference.compCount_preserved]
  exact hypermap_compCount_eq_one_of_primalConnected R connected cyclic

theorem normalize (covered : Function.Surjective R.vertOf)
    (connected : (rotationPrimalGraph R).Connected)
    (cyclic : VertexRotationCyclic R)
    (euler : (Fintype.card V : ℤ) - Fintype.card E + Fintype.card (OrbitFace R) = 2)
    (short : ∀ x : R.D, R.phi (R.phi x) = x ∨ R.phi (R.phi (R.phi x)) = x) :
    (rotationPrimalGraph R).Colorable 4 ∨ Nonempty (Form R) := by
  have plain : (carrier R).Plain := ⟨R.alpha_involutive,R.alpha_fixfree⟩
  rcases NativeFacialNormalization.normalize (rotationPrimalGraph R) (carrier R) R.vertOf
      (label_constant R) covered (faithful R cyclic) (fun _ _ => Iff.rfl)
      plain (loopless R) (NativeRotationFacialNormalization.connected R connected cyclic)
      (SourceConstruction.sourceMap_planar_of_vertexCovered covered cyclic connected euler)
      short with solved | normalized
  · obtain ⟨colour⟩ := solved
    let palette : Color ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
    exact Or.inl ⟨(rotationPrimalGraph R).recolorOfEmbedding palette.toEmbedding colour⟩
  · exact Or.inr normalized

variable (F : Form R) (cyclic : VertexRotationCyclic R)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

def labels : Orbit F.map.node ≃ V := NativeNormalizedLabels.vertices F.toForm (faithful R cyclic)

theorem adjacency (outer : F.Dart) (u v : Orbit F.map.node) :
    (rotationPrimalGraph (NativeTriangularRealization.rotation F.toForm outer)).Adj u v ↔
      (rotationPrimalGraph R).Adj (labels R F cyclic u) (labels R F cyclic v) :=
  NativeNormalizedLabels.adjacency F.toForm (faithful R cyclic) outer u v

theorem degree_count (outer point : F.Dart) :
    EulerianSphere.degree (NativeTriangularRealization.rotation F.toForm outer)
      ((NativeTriangularRealization.rotation F.toForm outer).vertOf point) =
      Nat.card {x : R.D // R.phi (R.phi (R.phi x)) = x ∧
        R.vertOf x = labels R F cyclic
          ((NativeTriangularRealization.rotation F.toForm outer).vertOf point)} :=
  NativeFacialDegree.degree_count F (faithful R cyclic) outer point

theorem reconstruct (outer : F.Dart)
    (colour : (rotationPrimalGraph (NativeTriangularRealization.rotation F.toForm outer)).Coloring
      (Fin 4)) :
    ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
      ∀ v, full (labels R F cyclic v) = colour v := by
  let iso := NativeNormalizedLabels.graphIso F.toForm (faithful R cyclic) outer
  let full := SimpleGraph.Coloring.mk (fun v => colour (iso.symm v))
    (fun adjacent => colour.valid (iso.symm.map_rel_iff.mpr adjacent))
  exact ⟨full,fun v => congrArg colour (iso.symm_apply_apply v)⟩

end
end FourColor.NativeRotationFacialNormalization
