import MettapediaFourColor.MatchedWheelClusterLeaves
import MettapediaFourColor.MatchedWheelSourceContinuation
import MettapediaFourColor.SourceLowOddHingeFrontier

/-!
# Leafless matched wheels close their actual saturated source branch

The normalized wheel supplies its complete original-source interpretation.
Its hub and rim supply seven distinct core vertices. Two supported petals
at every retained hat rule out source-core leaves. The independently proved
source frontier therefore colours the original five/six sphere whenever
the immediate normalized wheel lies in the saturated residual domain.

No recursive colouring is assumed. Four-valent intermediate continuations,
and saturated cores produced by later folds, remain separate cases.
-/
namespace FourColor.MatchedWheelSaturatedSourceColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere ReferenceRotationRealization ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [Fintype X] [DecidableEq X]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (rotation : Data G) (tri : Triangular rotation) (P : MatchedWheelOccurrence.Data G)
  (F : MatchedWheelFacialNormalization.Form rotation tri P)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

variable (outer : F.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (boundary : (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)

local notation "S" => NativeTriangularRealization.rotation F.toForm outer
local notation "p" => MatchedWheelSourceContinuation.project rotation tri P F sphere boundary
local notation "c" => MatchedWheelSourceContinuation.marker rotation tri P F sphere boundary

include sphere boundary in
theorem core_large (long : 6 ≤ P.n + 2) :
    7 ≤ Nat.card {x //
      MatchedWheelSourceContinuation.project rotation tri P F sphere boundary x =
        MatchedWheelSourceContinuation.marker rotation tri P F sphere boundary} := by
  let embed : Option (Fin (P.n + 2)) → {x // p x = c}
    | none => ⟨P.hub,rfl⟩
    | some i => ⟨P.petal i,
      (MatchedWheelSourceContinuation.cluster rotation tri P F sphere boundary _).mpr
        (P.petal_mem_cluster i)⟩
  have injective : Function.Injective embed := by
    intro u v same
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some j => exact (P.hub_ne_petal j (congrArg Subtype.val same)).elim
    | some i =>
      cases v with
      | none => exact (P.hub_ne_petal i (congrArg Subtype.val same).symm).elim
      | some j => exact congrArg some (P.petal_injective (congrArg Subtype.val same))
  have size := Nat.card_le_card_of_injective embed injective
  simp only [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin] at size
  rw [Nat.card_eq_fintype_card]
  omega

include sphere boundary in
theorem colourable (long : 6 ≤ P.n + 2)
    (hats : ∀ x ∈ P.hats, ∃ i j, i ≠ j ∧ G.Adj x (P.petal i) ∧ G.Adj x (P.petal j))
    (originalDegrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph S).Adj c v → 5 ≤ degree S v)
    (odd : (NativeCoreParity.oddOutside S c).card ≤ 12)
    (remaining : NativeSimpleSaturatedFrontier.Residual S c) : G.Colorable 4 := by
  have oldOdd (x : X) (_outside : x ∉ P.cluster) (odd : Odd (G.degree x)) :
      G.degree (id x) = 5 ∨ G.degree x ≤ 3 := by
    rcases originalDegrees x with five | six
    · exact Or.inl five
    · rw [six] at odd
      exact (by decide : ¬ Odd 6) odd |>.elim
  have upper (x : X) (_outside : x ∉ P.cluster) : G.degree x ≤ 6 := by
    rcases originalDegrees x <;> omega
  obtain ⟨A,readback,graph,single,fibres,onto,_,_⟩ :=
    MatchedWheelSourceContinuation.supplied rotation tri P F outer sphere boundary G id
      Function.injective_id oldOdd upper id (fun _ _ => rfl) (by simp)
      Function.surjective_id (fun _ _ same => Or.inl same)
      (SourceConnectedFibres.of_injective G id Function.injective_id)
  have geometry := NativeTriangularRealization.geometry F.toForm outer
  have noLeaf := MatchedWheelClusterLeaves.no_leaf P (by omega) hats
  apply SourceLowOddHingeFrontier.colourable_of_no_core_leaf rotation sphere originalDegrees
    S c geometry remote odd remaining p A readback onto graph single fibres
    (core_large rotation tri P F sphere boundary long)
  intro x within unique
  have atCluster := (MatchedWheelSourceContinuation.cluster rotation tri P F sphere boundary x).mp
    within
  apply noLeaf x atCluster
  obtain ⟨t,member,only⟩ := unique
  refine ⟨t,⟨(MatchedWheelSourceContinuation.cluster rotation tri P F sphere boundary t).mp
    member.1,member.2⟩,?_⟩
  intro y h
  exact only y ⟨(MatchedWheelSourceContinuation.cluster rotation tri P F sphere boundary y).mpr
    h.1,h.2⟩

end
end FourColor.MatchedWheelSaturatedSourceColouring
