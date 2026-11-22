import MettapediaFourColor.NativeSecondaryRemoteEar
import MettapediaFourColor.NativeTwoNormalization

/-!
# The paid remote-ear operation supplies the existing native reduction record

The output retains actual vertices and darts, preserves every retained edge
and its endpoints, and reconstructs complete colourings. All geometric and
resource premises are explicit; no recursive colouring assumption is used.
-/

namespace FourColor.NativeSecondaryRemoteEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3) (core : V)
  (different : core ≠ R.vertOf d)
  (far : ¬ (rotationPrimalGraph R).Adj (R.vertOf d) core)
  (profile : ∀ i : Fin 3, degree R (neighbour R d i) = if i = 0 then 7 else 6)
def form
    (oldMinimum : ∀ v, 3 ≤ degree R v)
    (oldUpper : ∀ v, v ≠ core → v ≠ neighbour R d 0 → degree R v ≤ 6)
    (oldRemote : ∀ v, v ≠ core → v ≠ R.vertOf d →
      ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (oldOdd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (oldLow : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4) :
    NativeTwoNormalization.Form R := by
  let fields := supplied R d geometry three core different far profile
    oldMinimum oldUpper oldRemote oldLow
  refine {
    Vertex := EulerianDartDeletion.Vertex R (keep R d)
    Edge := EulerianDartDeletion.Edge R (keep R d)
    map := reduced R d geometry three
    core := project R d geometry three core
    geometry := fields.1
    minimum := fields.2.1
    upper := fields.2.2.1
    remote := fields.2.2.2.1
    odd := fields.2.2.2.2.1.trans oldOdd
    low := fields.2.2.2.2.2.1
    vertexMap := Subtype.val
    vertexInjective := Subtype.val_injective
    projection := Subtype.val
    injective := Subtype.val_injective
    edge_preserved := fun _ => rfl
    source_preserved := fun _ => rfl
    steps := 1
    dart_count := ?_
    reconstruct := fields.2.2.2.2.2.2.2 }
  simpa only [Nat.mul_one,Nat.card_eq_fintype_card] using fields.2.2.2.2.2.2.1

theorem form_strict
    (oldMinimum : ∀ v, 3 ≤ degree R v)
    (oldUpper : ∀ v, v ≠ core → v ≠ neighbour R d 0 → degree R v ≤ 6)
    (oldRemote : ∀ v, v ≠ core → v ≠ R.vertOf d →
      ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (oldOdd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (oldLow : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4) :
    Nat.card (form R d geometry three core different far profile
      oldMinimum oldUpper oldRemote oldOdd oldLow).map.D < Nat.card R.D := by
  change Nat.card (reduced R d geometry three).D < Nat.card R.D
  have count := dart_count R d geometry three
  simp only [Fintype.card_eq_nat_card] at count
  omega

end
end FourColor.NativeSecondaryRemoteEar
