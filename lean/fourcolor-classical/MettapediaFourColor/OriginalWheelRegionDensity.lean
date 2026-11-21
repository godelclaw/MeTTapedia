import MettapediaFourColor.OriginalWheelConnectedFibres
import MettapediaFourColor.SourceRegionDensity

/-!
# Source density on a continued geometric wheel

The initial even wheel already contributes at least seven vertices to the
marked contracted fibre. The supplied native link contributes at least
seven exterior vertices when the core degree is at least seven. Both
connected source shores are therefore large enough for the geometric
density alternative, without a source-minimality or colouring premise.
-/
namespace FourColor.OriginalWheelRegionDensity

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness ReferenceRotationRealization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))
  (F : CoreWheelNormalization.Form rotation geometry d degree profile even)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

variable (outer : F.Dart) (sphere : SphericalSixStarSupply.Sphere G rotation)
local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "L" => NativeWheelCurvature.labels rotation geometry d degree profile even F sphere
local notation "R" => NativeTriangularRealization.rotation F outer
local notation "q" =>
  OriginalWheelSourceImage.quotient rotation geometry d degree profile even F sphere
local notation "c" =>
  OriginalWheelConnectedFibres.coreVertex rotation geometry d degree profile even F sphere

theorem core_large (B : NativeSourceNormalization.Form R) (marked : B.quotient c = B.core) :
    7 ≤ Nat.card {v // (B.quotient ∘ q) v = B.core} := by
  have contains (v : V) (member : v ∈ (P).cluster) : (B.quotient ∘ q) v = B.core := by
    have atCore := (OriginalWheelSourceImage.core_fibre rotation geometry d degree profile even
      F sphere c ((L).apply_symm_apply _) v).mpr member
    exact (congrArg B.quotient atCore).trans marked
  let f : Option (G.neighborSet d.fst) → {v // (B.quotient ∘ q) v = B.core}
    | none => ⟨d.fst,contains d.fst (P).hub_mem_cluster⟩
    | some v => ⟨v.val,contains v.val (by
        obtain ⟨i,equal⟩ := ((P).hub_adj v.val).mp v.property
        exact equal ▸ (P).petal_mem_cluster i)⟩
  have injective : Function.Injective f := by
    intro a b same
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact (b.property.ne (congrArg Subtype.val same)).elim
    | some a =>
      cases b with
      | none => exact (a.property.ne (congrArg Subtype.val same).symm).elim
      | some b =>
        have value : a.val = b.val :=
          congrArg (fun v : {v // (B.quotient ∘ q) v = B.core} => v.val) same
        exact congrArg some (Subtype.ext value)
  have bound := Nat.card_le_card_of_injective f injective
  have count : Nat.card (Option (G.neighborSet d.fst)) = G.degree d.fst + 1 := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_option,card_neighborSet_eq_degree]
  have lower : 6 ≤ G.degree d.fst := by
    obtain ⟨k,hk⟩ := even
    omega
  omega

theorem exterior_large (B : NativeSourceNormalization.Form R)
    (marked : B.quotient c = B.core) (simple : NativeSimpleCore.Simple B.map)
    (large : 7 ≤ EulerianSphere.degree B.map B.core) :
    7 ≤ Nat.card {v // (B.quotient ∘ q) v ≠ B.core} := by
  obtain ⟨k,count,h,injective,boundary⟩ :=
    OriginalWheelConnectedFibres.continued_boundary rotation geometry d degree profile even
      F outer sphere B marked simple
  let f : Fin (k + 3) → {v // (B.quotient ∘ q) v ≠ B.core} :=
    fun i => ⟨h i,((boundary (h i)).mpr ⟨i,rfl⟩).1⟩
  have one : Function.Injective f := fun a b same => injective (congrArg Subtype.val same)
  have bound := Nat.card_le_card_of_injective f one
  simp only [Nat.card_fin] at bound
  omega

theorem supplied (B : NativeSourceNormalization.Form R)
    (marked : B.quotient c = B.core) (simple : NativeSimpleCore.Simple B.map)
    (large : 7 ≤ EulerianSphere.degree B.map B.core)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    G.Colorable 4 ∨
      Nat.card (G.induce {v | (B.quotient ∘ q) v = B.core}).edgeSet + 9 ≤
        3*Nat.card {v // (B.quotient ∘ q) v = B.core} := by
  have connected := OriginalWheelConnectedFibres.continued_shores rotation geometry d degree
    profile even F outer sphere B
  have actualDegrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6 := degrees
  apply SourceRegionDensity.colourable_or_bound rotation sphere
    (fun v => by
      rcases actualDegrees v with five | six
      · exact Or.inl ((SimpleGraph.degree_instance_independent v _ _).trans five)
      · exact Or.inr ((SimpleGraph.degree_instance_independent v _ _).trans six))
    (fun v => (B.quotient ∘ q) v = B.core) connected.1 connected.2
    (core_large rotation geometry d degree profile even F outer sphere B marked)
    (exterior_large rotation geometry d degree profile even F outer sphere B marked simple large)

end
end FourColor.OriginalWheelRegionDensity

#check FourColor.OriginalWheelRegionDensity.supplied
