import MettapediaFourColor.NativeParallelConnectedFibres
import MettapediaFourColor.NativeSubmapReductionLift

/-!
# A parallel contact supplies at most one unresolved native child

At least one actual cap belongs to the closed seven-odd class. Colour
that cap independently and align its complete field with any complete
colouring of the retained cap. Cleanup and source projection give one
strict smaller native form, preserving off-core simplicity and every
retained colouring value. The exact source graph quotient survives both
the cut and cleanup. No balance or favourable palette is assumed.
-/
namespace FourColor.NativeOneSidedParallel
open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeParallelCutSides NativeParallelCapGeometry
open NativeParallelCapTriangles ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (a b : R.D)
  (source : R.vertOf a = R.vertOf b)
  (target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b))
  (geometry : Geometry R) (side : OrbitFace R → Prop)
  (separates : NativeFaceSideRotation.Cut R side (cut R a b))
  (different : R.edgeOf a ≠ R.edgeOf b)
  (F : NativeParallelCapGeometry.Form R a b side separates)

local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
variable (outer : F.Dart)
local notation "S" => NativeTriangularRealization.rotation F.toForm outer
local notation "L" => labels R a b geometry side separates F
local notation "c" => core R a b geometry side separates F

include source target geometry different in
theorem to_source
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (away : NativeSimpleCore.Away R (R.vertOf a))
    (restore : ∀ colour : (rotationPrimalGraph S).Coloring (Fin 4),
      ∃ full : (rotationPrimalGraph R).Coloring (Fin 4), ∀ v, full (L v) = colour v) :
    (rotationPrimalGraph R).Colorable 4 ∨
      ∃ B : NativeSourceNormalization.Form R,
        NativeSimpleCore.Away B.map B.core ∧ 0 < B.steps ∧ B.quotient (R.vertOf a) = B.core := by
  have frame := NativeParallelCapResource.frame R a b source target geometry side separates
    different F outer upper remote odd
  rcases NativeSourceNormalization.normalize S c
      (NativeTriangularRealization.geometry F.toForm outer) frame.1 frame.2.1 frame.2.2.1
      frame.2.2.2
      (NativeParallelJointOdd.normalized_away R a b geometry side separates F outer away)
      with solved | pending
  · obtain ⟨full, _⟩ := restore solved.some
    exact Or.inl ⟨full⟩
  · obtain ⟨B, faithful, coreImage⟩ := pending
    have first : Nat.card (S).D < Nat.card R.D := F.size_le.trans_lt
      (NativeParallelCapGeometry.strict_darts R a b source target geometry side separates)
    have rest : Nat.card B.map.D ≤ Nat.card (S).D := by
      simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S B.toNative
    let projection (d : (S).D) : R.D := (F.projection d).val
    have injective : Function.Injective projection := Subtype.val_injective.comp F.injective
    have edge (d : (S).D) : projection ((S).alpha d) = R.alpha (projection d) :=
      congrArg Subtype.val (NativeTriangularRealization.edge_projection F.toForm outer d)
    have based (d : (S).D) : L ((S).vertOf d) = R.vertOf (projection d) := rfl
    let lifted := NativeSubmapReductionLift.source_lift R S geometry L
      (labels_injective R a b geometry side separates F) projection injective edge based restore
      (NativeParallelCapQuotient.collapse R a b geometry side separates F)
      (NativeParallelCapQuotient.retained R a b geometry side separates F)
      (NativeParallelCapQuotient.graph R a b source target geometry side separates F outer) c
      (NativeParallelConnectedFibres.single_core R a b geometry side separates F)
      (NativeParallelConnectedFibres.connected_fibres R a b source target geometry side separates
        different F) B coreImage
    refine Or.inr ⟨lifted, faithful, ?_, ?_⟩
    · exact NativeSubmapReductionLift.positive R S geometry L
        (labels_injective R a b geometry side separates F) projection injective edge based restore
        B.toNative (rest.trans_lt first)
    · change B.quotient (NativeParallelCapQuotient.collapse R a b geometry side separates F
        (R.vertOf a)) = B.core
      rw [← label_core R a b geometry side separates F,
        NativeParallelCapQuotient.retained, coreImage]

section Join
variable (N : NativeParallelCapGeometry.Form R a b (fun f => ¬ side f)
  (NativeParallelCapFrame.complement_cut R a b side separates))
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq
variable (other : N.Dart)
local notation "reverseCut" => NativeParallelCapFrame.complement_cut R a b side separates
local notation "T" => NativeTriangularRealization.rotation N.toForm other
local notation "M" => labels R a b geometry (fun f => ¬ side f) reverseCut N

include source target geometry in
theorem reconstruct (left : (rotationPrimalGraph S).Coloring (Fin 4))
    (right : (rotationPrimalGraph T).Coloring (Fin 4)) :
    ∃ p : Equiv.Perm (Fin 4), ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
      (∀ v, full (L v) = left v) ∧ (∀ v, full (M v) = p (right v)) := by
  let raw := NativeParallelCapGeometry.raw R a b side separates
  let opposite := NativeParallelCapGeometry.raw R a b (fun f => ¬ side f) reverseCut
  obtain ⟨first, keptFirst⟩ := NativeRotationFacialNormalization.reconstruct raw F
    (NativeParallelCapGeometry.cyclic R a b geometry side separates) outer left
  obtain ⟨second, keptSecond⟩ := NativeRotationFacialNormalization.reconstruct opposite N
    (NativeParallelCapGeometry.cyclic R a b geometry (fun f => ¬ side f) reverseCut) other right
  have same : NativeFaceShores.left R (boundary R a) (fun f => ¬ side f) =
      NativeFaceShores.right R (boundary R a) side := by
    ext v
    simp only [NativeFaceShores.left, NativeFaceShores.right]
  obtain ⟨p, full, keptLeft, keptRight⟩ := CliqueShoreColouring.reconstruct
    (rotationPrimalGraph R) (rotationPrimalGraph raw) (rotationPrimalGraph opposite) _ _ _
    (shore_split R a b source target geometry side separates) same
    (NativeParallelCapGeometry.graphIso R a b source target geometry side separates)
    (NativeParallelCapGeometry.graphIso R a b source target geometry (fun f => ¬ side f) reverseCut)
    first second
  refine ⟨p, full, ?_, ?_⟩
  · intro v
    exact (keptLeft (rawLabels R a b geometry side separates F v)).trans (keptFirst v)
  · intro v
    exact (keptRight (rawLabels R a b geometry (fun f => ¬ side f) reverseCut N v)).trans
      (congrArg p (keptSecond v))

end Join

omit F outer in
include source target geometry side separates different in
theorem supplied
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (away : NativeSimpleCore.Away R (R.vertOf a)) :
    (rotationPrimalGraph R).Colorable 4 ∨
      ∃ B : NativeSourceNormalization.Form R,
        NativeSimpleCore.Away B.map B.core ∧ 0 < B.steps ∧ B.quotient (R.vertOf a) = B.core := by
  obtain ⟨F⟩ := NativeParallelCapGeometry.form R a b source target geometry side separates different
  let : Finite F.Dart := F.finite
  let : Fintype F.Dart := Fintype.ofFinite _
  let : DecidableEq F.Dart := F.decEq
  let raw := NativeParallelCapGeometry.raw R a b side separates
  obtain ⟨outer, _⟩ := F.onto (raw.vertOf (NativeParallelCapGeometry.outer R a b side separates))
  let opposite : OrbitFace R → Prop := fun f => ¬ side f
  have reverse := NativeParallelCapFrame.complement_cut R a b side separates
  obtain ⟨N⟩ := NativeParallelCapGeometry.form R a b source target geometry opposite reverse
    different
  let : Finite N.Dart := N.finite
  let : Fintype N.Dart := Fintype.ofFinite _
  let : DecidableEq N.Dart := N.decEq
  let otherRaw := NativeParallelCapGeometry.raw R a b opposite reverse
  obtain ⟨other, _⟩ := N.onto
    (otherRaw.vertOf (NativeParallelCapGeometry.outer R a b opposite reverse))
  rcases NativeParallelCapResource.one_colourable R a b source target geometry side separates
      different F outer N other upper remote odd with left | right
  · apply to_source R a b source target geometry opposite reverse different N other
      upper remote odd away
    intro colour
    obtain ⟨p, full, _, kept⟩ := reconstruct R a b source target geometry side separates F outer
      N other left.some colour
    let recoloured := (rotationPrimalGraph R).recolorOfEmbedding p.symm.toEmbedding full
    refine ⟨recoloured, ?_⟩
    intro v
    change p.symm (full (labels R a b geometry opposite reverse N v)) = colour v
    rw [kept, p.symm_apply_apply]
  · apply to_source R a b source target geometry side separates different F outer
      upper remote odd away
    intro colour
    obtain ⟨_, full, kept, _⟩ := reconstruct R a b source target geometry side separates F outer
      N other colour right.some
    exact ⟨full, kept⟩

omit F outer in
include source target geometry side separates different in
theorem colourable_of_smaller
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (away : NativeSimpleCore.Away R (R.vertOf a))
    (smaller : NativeTwoSeamContinuation.Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  rcases supplied R a b source target geometry side separates different upper remote odd away with
    solved | pending
  · exact solved
  · obtain ⟨B, _, positive, _⟩ := pending
    have strict : Nat.card B.map.D < Nat.card R.D := by
      simpa only [Nat.card_eq_fintype_card] using
        NativeTwoNormalization.strict_of_steps R B.toNative positive
    have colour := smaller B.map B.core B.geometry B.minimum B.upper B.remote B.odd B.low strict
    obtain ⟨full, _⟩ := B.reconstruct colour.some
    exact ⟨full⟩


omit F outer in
include source target geometry side separates different in
/-- Exact source adjacency survives the selected cap and all cleanup. -/
theorem from_source {W : Type} (G : SimpleGraph W) (original : W → V)
    (observed : G.map original = rotationPrimalGraph R)
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (away : NativeSimpleCore.Away R (R.vertOf a)) :
    (rotationPrimalGraph R).Colorable 4 ∨
      ∃ B : NativeSourceNormalization.Form R,
        NativeSimpleCore.Away B.map B.core ∧ 0 < B.steps ∧
        B.quotient (R.vertOf a) = B.core ∧
        G.map (B.quotient ∘ original) = rotationPrimalGraph B.map := by
  rcases supplied R a b source target geometry side separates different upper remote odd away with
    solved | pending
  · exact Or.inl solved
  · obtain ⟨B,faithful,positive,atCore⟩ := pending
    refine Or.inr ⟨B,faithful,positive,atCore,?_⟩
    rw [← SimpleGraph.map_map,observed,B.graph_image]


omit F outer in
include source target geometry side separates different in
/-- Supplied source fibres remain connected, with singleton exterior fibres. -/
theorem from_connected_source {W : Type} (G : SimpleGraph W) (original : W → V)
    (observed : G.map original = rotationPrimalGraph R)
    (fibres : SourceConnectedFibres.Connected G original)
    (unique : SourceConnectedFibres.SingleCore original (R.vertOf a))
    (upper : ∀ v, v ≠ R.vertOf a → degree R v ≤ 6)
    (remote : ∀ v, v ≠ R.vertOf a →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf a) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf a)).card ≤ 12)
    (away : NativeSimpleCore.Away R (R.vertOf a)) :
    (rotationPrimalGraph R).Colorable 4 ∨
      ∃ B : NativeSourceNormalization.Form R,
        NativeSimpleCore.Away B.map B.core ∧ 0 < B.steps ∧
        G.map (B.quotient ∘ original) = rotationPrimalGraph B.map ∧
        SourceConnectedFibres.Connected G (B.quotient ∘ original) ∧
        SourceConnectedFibres.SingleCore (B.quotient ∘ original) B.core := by
  rcases from_source R a b source target geometry side separates different G original observed
      upper remote odd away with solved | pending
  · exact Or.inl solved
  · obtain ⟨B,faithful,positive,marked,graph⟩ := pending
    refine Or.inr ⟨B,faithful,positive,graph,?_,?_⟩
    · apply SourceConnectedFibres.comp G original fibres B.quotient
      rw [observed]
      exact B.connected_fibres
    · exact SourceConnectedFibres.single_comp original (R.vertOf a) unique B.quotient B.core
        B.single_core marked

omit a b source target side separates different F outer in
include geometry in
theorem simple_or_colourable (core : V)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (away : NativeSimpleCore.Away R core)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    NativeSimpleCore.Simple R ∨ (rotationPrimalGraph R).Colorable 4 := by
  by_cases simple : NativeSimpleCore.Simple R
  · exact Or.inl simple
  change ¬ ∀ a b : R.D, R.vertOf a = R.vertOf b →
    R.vertOf (R.alpha a) = R.vertOf (R.alpha b) → a = b at simple
  push Not at simple
  obtain ⟨a, b, source, target, different⟩ := simple
  have atCore : R.vertOf a = core ∨ R.vertOf (R.alpha a) = core := by
    by_cases first : R.vertOf a = core
    · exact Or.inl first
    · apply Or.inr
      by_contra second
      exact different (away a b first second source target)
  obtain ⟨a, b, atCore, source, target, different⟩ : ∃ a b : R.D,
      R.vertOf a = core ∧ R.vertOf a = R.vertOf b ∧
        R.vertOf (R.alpha a) = R.vertOf (R.alpha b) ∧ a ≠ b := by
    rcases atCore with first | second
    · exact ⟨a, b, first, source, target, different⟩
    · exact ⟨R.alpha a, R.alpha b, second, target,
        by simpa only [R.alpha_involutive] using source,
        fun same => different (R.alpha.injective same)⟩
  have edges : R.edgeOf a ≠ R.edgeOf b := by
    intro same
    rcases R.edge_fiber_two_cases rfl same with equal | reverse
    · exact different equal
    · rw [reverse] at source
      exact R.no_self_loops b source.symm
  obtain ⟨side, separates⟩ := NativeParallelFaceCut.exists_cut R geometry a b source target edges
  apply Or.inr
  apply colourable_of_smaller R a b source target geometry side separates edges
  · simpa only [atCore] using upper
  · simpa only [atCore] using remote
  · simpa only [atCore] using odd
  · simpa only [atCore] using away
  · exact smaller

end
end FourColor.NativeOneSidedParallel
