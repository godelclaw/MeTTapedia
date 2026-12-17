import MettapediaFourColor.LayerExamples
import MettapediaFourColor.LayerTower
import MettapediaFourColor.HingeEars

/-! # The saved profiles, triangular ear and one midpoint descent -/
namespace FourColor.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence MidpointSubdivision Examples
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (r : Data G) (s : SphericalSixStarSupply.Sphere G r)

abbrev Saved (b : Profile) := b = turn19 ∨ b = centre19 ∨ b = left20_22222222 ∨
  b = left20_33333333 ∨ b = oneEar ∨ b = refine42

include s in
theorem saved {b : Profile} (mem : Saved b) (e : V ≃ Fin b.n) (a : b.Reads G e) :
    Nonempty (G.Coloring Mettapedia.GraphTheory.FourColor.Color) := by
  apply Profile.reconstruct r s a
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact turn19_checked
  · exact centre19_checked
  · exact left20_22222222_checked
  · exact left20_33333333_checked
  · exact oneEar_checked
  · exact refine42_checked

include s in
/-- The extra face can be chosen anywhere. All old colours are retained. -/
theorem parent (e : V ≃ Fin oneEar.n) (a : oneEar.Reads G e)
    (face : OrbitFace r.toRotationSystem) :
    ∃ C : G.Coloring FourColor.Color, HingeCylinder.Expansion G r {face} C := by
  obtain ⟨C⟩ := Profile.reconstruct r s a oneEar_checked
  let i : Mettapedia.GraphTheory.FourColor.Color ↪ FourColor.Color :=
    (Fintype.equivOfCardEq (by decide +kernel)).toEmbedding
  have large : 4 ≤ Fintype.card V := by
    rw [Fintype.card_congr e,Fintype.card_fin]
    decide +kernel
  exact ⟨_,HingeCylinder.expand G r s {face} large (G.recolorOfEmbedding i C)⟩

include s in
/-- On a recognized midpoint subdivision the profile is read on the
actual coarse sphere. No vertex numbering is required on the fine map. -/
theorem refined {m : V → Prop} (pat : Pattern r m)
    (root : MidpointSubdivision.Dart (G := G) m)
    (e : Vertex m ≃ Fin refine42.n)
    (a : refine42.Reads (coarseGraph r pat s root) e) :
    Nat.card (coarseGraph r pat s root).Dart < Nat.card G.Dart ∧
    Nonempty (G.Coloring Palette) := by
  have base : Tower (coarseGraph r pat s root) 0 :=
    .base _ (coarseSphere r pat s root) _ (Profile.sound a refine42_checked)
  exact ⟨strictDarts r pat s root,(Tower.next r s pat root base).reconstruct.1⟩

end
end FourColor.Layer
