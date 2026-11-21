import MettapediaFourColor.SourcePentagonCoreColouring
import MettapediaFourColor.SourceEarBoundaryNormal
import MettapediaFourColor.SourceEarWheelContinuation

/-!
# A six-ear wheel absorbs six original pentagons permanently

Exact source boundary accounting supplies six pentagons in the old core
and the six ears together. The actual next wheel contains that entire
region. Every subsequent quotient retaining its marker retains these
same original vertices. The final colouring consumer is independent of
native and original-source recursive colouring hypotheses.
-/
namespace FourColor.SourceSixEarWheelPentagons

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open ReferenceRotationRealization ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (originalRotation : Data G)
  (sourceSphere : SphericalSixStarSupply.Sphere G originalRotation)
  (originalDegrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (simple : NativeSimpleCore.Simple R)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v)
  (independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
    ¬ (rotationPrimalGraph R).Adj u v)
  (full : (NativeCoreParity.oddOutside R core).card = 12)
  (balance : degree R core = 2 * (threes R core).card + 6)
  (six : (threes R core).card = 6)
  (F : NativeEarBatch.Form R (threes R core))

local notation "kept" => SourceJointEarColouring.core_kept R core
local notation "q₁" => SourceJointEarAbsorption.project R (threes R core) F core kept
local notation "c₁" => SourceJointEarAbsorption.marker R (threes R core) F core kept

include sourceSphere originalDegrees geometry degrees readback simple onto observed single fibres
  near independent full balance six in
theorem after_ears :
    6 ≤ (SourceCollapsedRegionAccount.pentagons (G := G) (q₁ ∘ q) c₁).card := by
  have count := (SourceEarBoundaryNormal.exact_boundary originalRotation sourceSphere
    originalDegrees R core degrees q A readback F geometry simple onto observed single fibres
    near independent full balance).1
  rw [six] at count
  exact count.ge

omit [DecidableEq X] in
include readback onto six in
theorem large_after_ears : 7 ≤ Nat.card {x // (q₁ ∘ q) x = c₁} := by
  obtain ⟨x,atCore⟩ := onto core
  have notEar (v : ↥(threes R core)) : x ≠ A.vertex v.val := by
    intro same
    have equal := congrArg q same
    rw [atCore,readback v.val (Finset.mem_filter.mp v.property).2.1] at equal
    exact (Finset.mem_filter.mp v.property).2.1 equal.symm
  let embed : Option ↥(threes R core) → {x // (q₁ ∘ q) x = c₁}
    | none => ⟨x,by
        rw [Function.comp_apply,atCore]
        exact SourceJointEarAbsorption.core_image R (threes R core) F core kept⟩
    | some v => ⟨A.vertex v.val,by
        rw [Function.comp_apply,readback v.val (Finset.mem_filter.mp v.property).2.1]
        exact SourceJointEarAbsorption.removed R (threes R core) F core kept v.val v.property⟩
  have injective : Function.Injective embed := by
    intro u v same
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some v => exact (notEar v (congrArg Subtype.val same)).elim
    | some u =>
      cases v with
      | none => exact (notEar u (congrArg Subtype.val same).symm).elim
      | some v =>
        exact congrArg some (Subtype.ext (A.injective (congrArg Subtype.val same)))
  have count := Nat.card_le_card_of_injective embed injective
  simp only [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe,six] at count
  simpa only [Nat.card_eq_fintype_card] using count

variable (P : MatchedWheelOccurrence.Data (rotationPrimalGraph F.map))
  (atHub : P.hub = SourceJointEarAbsorption.marker R (threes R core) F core
    (SourceJointEarColouring.core_kept R core))
  (rotation : Data (rotationPrimalGraph F.map)) (tri : Triangular rotation)
  (sphere : SphericalSixStarSupply.Sphere (rotationPrimalGraph F.map) rotation)
  (boundary : ((rotationPrimalGraph F.map).induce
    (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)
  (N : MatchedWheelFacialNormalization.Form rotation tri P) (outer : N.Dart)
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

local notation "T" => NativeTriangularRealization.rotation N.toForm outer
local notation "p" => MatchedWheelSourceContinuation.project rotation tri P N sphere boundary
local notation "c" => MatchedWheelSourceContinuation.marker rotation tri P N sphere boundary

include sourceSphere originalDegrees geometry degrees readback simple onto observed single fibres
  near independent full balance six atHub in
theorem after_wheel :
    6 ≤ (SourceCollapsedRegionAccount.pentagons (G := G) (p ∘ q₁ ∘ q) c).card := by
  have marked : p c₁ = c := congrArg p atHub.symm
  have retained := SourcePentagonCore.count_le G (q₁ ∘ q) c₁ p c marked
  have count := after_ears originalRotation sourceSphere originalDegrees R core geometry degrees q
    A readback simple onto observed single fibres near independent full balance six F
  exact count.trans retained

omit [DecidableEq X] in
include readback onto six atHub in
theorem large_after_wheel : 7 ≤ Nat.card {x // (p ∘ q₁ ∘ q) x = c} := by
  have marked : p c₁ = c := congrArg p atHub.symm
  let embed : {x // (q₁ ∘ q) x = c₁} → {x // (p ∘ q₁ ∘ q) x = c} := fun x =>
    ⟨x.val,by change p ((q₁ ∘ q) x.val) = c; rw [x.property,marked]⟩
  have injective : Function.Injective embed := by
    intro u v same
    exact Subtype.ext (congrArg (fun z : {x // (p ∘ q₁ ∘ q) x = c} => z.val) same)
  exact (large_after_ears R core q A readback onto six F).trans
    (Nat.card_le_card_of_injective embed injective)

include sourceSphere originalDegrees geometry degrees readback simple onto observed single fibres
  near independent full balance six atHub in
theorem colourable
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph T).Adj c v → 5 ≤ degree T v)
    (odd : (NativeCoreParity.oddOutside T c).card ≤ 12)
    (remaining : NativeSimpleSaturatedFrontier.Residual T c) : G.Colorable 4 := by
  have upper (v : V) (away : v ≠ core) : degree R v ≤ 6 := by
    rcases degrees v away with h | h | h <;> omega
  obtain ⟨B,read,graph,singleNext,fibresNext,ontoNext,_,_⟩ :=
    SourceEarWheelContinuation.supplied R core (threes R core) F kept P atHub geometry simple
      (fun _ member => (Finset.mem_filter.mp member).2.2) near upper rotation tri sphere
      boundary N outer G A q readback observed onto single fibres
  exact SourcePentagonCoreColouring.colourable_of_six originalRotation sourceSphere
    originalDegrees T c (NativeTriangularRealization.geometry N.toForm outer) remote odd remaining
    (p ∘ q₁ ∘ q) B read ontoNext graph singleNext fibresNext
    (large_after_wheel R core q A readback onto six F P atHub rotation tri sphere boundary N)
    (after_wheel originalRotation sourceSphere originalDegrees R core geometry degrees q A
      readback simple onto observed single fibres near independent full balance six F P atHub
      rotation tri sphere boundary N)

include sourceSphere originalDegrees geometry degrees readback simple onto observed single fibres
  near independent full balance six atHub in
theorem colourable_after {W D : Type} [Fintype W] [DecidableEq W]
    [Fintype D] [DecidableEq D] (S : RotationSystem.{0, 0, 0} W D) (next : W)
    (r : Orbit N.map.node → W) (marked : r c = next) (nextGeometry : Geometry S)
    (remote : ∀ v, v ≠ next → ¬ (rotationPrimalGraph S).Adj next v → 5 ≤ degree S v)
    (odd : (NativeCoreParity.oddOutside S next).card ≤ 12)
    (remaining : NativeSimpleSaturatedFrontier.Residual S next)
    (B : OriginalLowOddAncestry.Data G S next)
    (read : ∀ v, v ≠ next → (r ∘ p ∘ q₁ ∘ q) (B.vertex v) = v)
    (ontoNext : Function.Surjective (r ∘ p ∘ q₁ ∘ q))
    (graphNext : G.map (r ∘ p ∘ q₁ ∘ q) = rotationPrimalGraph S)
    (singleNext : SourceConnectedFibres.SingleCore (r ∘ p ∘ q₁ ∘ q) next)
    (fibresNext : SourceConnectedFibres.Connected G (r ∘ p ∘ q₁ ∘ q)) : G.Colorable 4 := by
  let embed : {x // (p ∘ q₁ ∘ q) x = c} → {x // (r ∘ p ∘ q₁ ∘ q) x = next} := fun x =>
    ⟨x.val,by change r ((p ∘ q₁ ∘ q) x.val) = next; rw [x.property,marked]⟩
  have injective : Function.Injective embed := by
    intro u v same
    exact Subtype.ext
      (congrArg (fun z : {x // (r ∘ p ∘ q₁ ∘ q) x = next} => z.val) same)
  have large := (large_after_wheel R core q A readback onto six F P atHub rotation tri sphere
    boundary N).trans (Nat.card_le_card_of_injective embed injective)
  exact SourcePentagonCoreColouring.colourable_of_retained_six originalRotation sourceSphere
    originalDegrees S next nextGeometry remote odd remaining (r ∘ p ∘ q₁ ∘ q) B read ontoNext
    graphNext singleNext fibresNext large (p ∘ q₁ ∘ q) c r marked rfl
    (after_wheel originalRotation sourceSphere originalDegrees R core geometry degrees q A
      readback simple onto observed single fibres near independent full balance six F P atHub
      rotation tri sphere boundary N)

end
end FourColor.SourceSixEarWheelPentagons
