import MettapediaFourColor.NativeSourceFoldFibres
import MettapediaFourColor.SourceBoundaryColouring

/-!
# Absorbing an actual ear preserves the original source fibres

Orient the three-star projection toward the marked core. Its only
nonsingleton fibre is the deleted ear together with that core. Connected
original fibres therefore remain connected, all exterior fibres remain
singletons, and every source edge has the same exact graph image.

The resulting degree-seven source quotient either already colours the
original source or has at least six odd core neighbours. The occurrence
and smaller-map obligations for a fan repair are separate.
-/
namespace FourColor.SourceEarAbsorption

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance]
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3)

local notation "P" => project R d geometry three
local notation "S" => reduced R d geometry three

theorem hub_image : P (R.vertOf d) = P (neighbour R d 0) := by
  apply Subtype.ext
  rw [project_hub_value,project_value R d geometry three _ (neighbour_away R d 0)]

variable {X : Type}
  (G : SimpleGraph X) (q : X → V) (core : V)
  (atCore : neighbour R d 0 = core)

include atCore in
theorem original_single (old : SourceConnectedFibres.SingleCore q core) :
    SourceConnectedFibres.SingleCore (P ∘ q) (P core) := by
  apply SourceConnectedFibres.single_comp q core old P (P core)
  · have same : P (R.vertOf d) = P core := by rw [← atCore]; exact hub_image R d geometry three
    rw [← same]
    exact NativeSourceThreeFibres.single_core R d geometry three
  · rfl

theorem original_fibres (observed : G.map q = rotationPrimalGraph R)
    (old : SourceConnectedFibres.Connected G q) :
    SourceConnectedFibres.Connected G (P ∘ q) := by
  apply SourceConnectedFibres.comp G q old P
  rw [observed]
  exact NativeSourceThreeFibres.connected_fibres R d geometry three

theorem original_graph (observed : G.map q = rotationPrimalGraph R) :
    G.map (P ∘ q) = rotationPrimalGraph S :=
  NativeSourceThree.source_graph R d geometry three G q observed

theorem original_onto (old : Function.Surjective q) : Function.Surjective (P ∘ q) :=
  (project_surjective R d geometry three).comp old

theorem core_grows [Finite X] :
    Nat.card {v // q v = core} ≤ Nat.card {v // (P ∘ q) v = P core} := by
  let embed : {v // q v = core} → {v // (P ∘ q) v = P core} :=
    fun v => ⟨v.val,congrArg P v.property⟩
  have injective : Function.Injective embed := by
    intro a b same
    apply Subtype.ext
    exact congrArg (fun v : {v // (P ∘ q) v = P core} => v.val) same
  exact Nat.card_le_card_of_injective embed injective

end
end FourColor.SourceEarAbsorption
