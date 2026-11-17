import MettapediaFourColor.NativeTwoSeamShores

/-!
# Geometry supplies the two actual shore problems and shared reconstruction

No separator or child colouring is assumed by the supplier. Every repeated
core four-star supplies two connected, strictly smaller native shore maps.
Their complete colourings reconstruct jointly. These are capped raw shores:
the triangular normalization and its odd-budget proof are not asserted here.
-/
namespace FourColor.NativeTwoSeamReduction

open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianFourStar CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)

theorem supplied (four : degree R (R.vertOf d) = 4)
    (repeated : neighbour R d 0 = neighbour R d 2) :
    ∃ (side : OrbitFace R → Prop) (separates : NativeRepeatedCoreSplit.Cut R d side),
      let s := NativeFaceShores.left R (NativeRepeatedCoreSplit.boundary R d) side
      let t := NativeFaceShores.right R (NativeRepeatedCoreSplit.boundary R d) side
      ∃ _split : Split (rotationPrimalGraph R) Finset.univ s t,
        let shared := NativeFaceShores.intersection R geometry
          (NativeRepeatedCoreSplit.boundary R d) (NativeRepeatedCoreSplit.cut R d) side
          (NativeRepeatedCoreSplit.endpoints R d repeated) separates
        let shared' := (Finset.inter_comm t s).trans shared
        let left := NativeTwoSeamShores.rotation R d s t shared
        let right := NativeTwoSeamShores.rotation R d t s shared'
        (rotationPrimalGraph left).Connected ∧
        (rotationPrimalGraph right).Connected ∧
        Fintype.card left.D < Fintype.card R.D ∧
        Fintype.card right.D < Fintype.card R.D ∧
        ((Fintype.card (NativeInducedShore.Vertex R s) : ℤ) -
          Fintype.card (EulerianDartDeletion.Edge R (NativeInducedShore.keep R s)) +
            Fintype.card (OrbitFace left) = 2) ∧
        ((Fintype.card (NativeInducedShore.Vertex R t) : ℤ) -
          Fintype.card (EulerianDartDeletion.Edge R (NativeInducedShore.keep R t)) +
            Fintype.card (OrbitFace right) = 2) ∧
        ∀ (a : (rotationPrimalGraph left).Coloring (Fin 4))
          (b : (rotationPrimalGraph right).Coloring (Fin 4)),
          ∃ p : Equiv.Perm (Fin 4), ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
            (∀ v : NativeInducedShore.Vertex R s, full v.val = a v) ∧
            (∀ v : NativeInducedShore.Vertex R t, full v.val = p (b v)) := by
  obtain ⟨side,separates,split⟩ := NativeRepeatedCoreSplit.supplied R d geometry four repeated
  let s := NativeFaceShores.left R (NativeRepeatedCoreSplit.boundary R d) side
  let t := NativeFaceShores.right R (NativeRepeatedCoreSplit.boundary R d) side
  have shared : s ∩ t = NativeRepeatedCoreSplit.boundary R d :=
    NativeFaceShores.intersection R geometry (NativeRepeatedCoreSplit.boundary R d)
      (NativeRepeatedCoreSplit.cut R d) side (NativeRepeatedCoreSplit.endpoints R d repeated)
      separates
  have shared' : t ∩ s = NativeRepeatedCoreSplit.boundary R d :=
    (Finset.inter_comm t s).trans shared
  let reverse := CliqueShoreGeometry.reverse_split _ split
  refine ⟨side,separates,split,?_,?_,?_,?_,?_,?_,?_⟩
  · exact NativeTwoSeamShores.connected R d geometry s t split shared
  · exact NativeTwoSeamShores.connected R d geometry t s reverse shared'
  · exact NativeTwoSeamShores.strict_darts R d geometry s t split shared
  · exact NativeTwoSeamShores.strict_darts R d geometry t s reverse shared'
  · exact NativeTwoSeamShores.euler R d geometry s t split shared
  · exact NativeTwoSeamShores.euler R d geometry t s reverse shared'
  · exact NativeTwoSeamShores.reconstruct R d geometry s t split shared

end
end FourColor.NativeTwoSeamReduction
