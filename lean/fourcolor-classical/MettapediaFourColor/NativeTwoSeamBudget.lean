import MettapediaFourColor.NativeTwoSeamNormalization
import MettapediaFourColor.NativeTwoNormalization

/-!
# Both normalized native shores retain the continuation budget

The hub has degree two after cap normalization, so it creates no odd
vertex. Every other noncore shore vertex retains its original degree.
Exact graph observation preserves adjacency to the marked core. Thus the
upper-six, remote-five, odd-twelve and low-fringe conditions transport.
-/
namespace FourColor.NativeTwoSeamBudget

open SimpleGraph Equiv Equiv.Perm Hypermap Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open EulerianSphere EulerianFourStar ReferenceRotationRealization NativeTwoSeamNormalization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4)
  (repeated : neighbour R d 0 = neighbour R d 2)
  (side : OrbitFace R → Prop) (separates : NativeRepeatedCoreSplit.Cut R d side)
  (F : Form R d repeated side)

local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq

local notation "L" => labels R d geometry repeated side F
local notation "c" => core R d geometry repeated side F
local notation "h" => hub R d geometry repeated side F

theorem original_away (v : Orbit F.map.node) (away : v ≠ c) : L v ≠ neighbour R d 0 := by
  intro same
  apply away
  exact labels_injective R d geometry repeated side F
    (same.trans (label_core R d geometry repeated side F).symm)

theorem off_seam (v : Orbit F.map.node) (away : v ≠ c) (notHub : v ≠ h) :
    L v ∉ NativeRepeatedCoreSplit.boundary R d := by
  simp only [NativeRepeatedCoreSplit.boundary,Finset.mem_insert,Finset.mem_singleton,not_or]
  refine ⟨?_,original_away R d geometry repeated side F v away⟩
  intro same
  exact notHub (labels_injective R d geometry repeated side F
    (same.trans (label_hub R d geometry repeated side F).symm))

variable (outer : F.Dart)
local notation "S" => normalized R d repeated side F outer

theorem hub_edge : (rotationPrimalGraph S).Adj c h := by
  apply (adjacency R d geometry repeated side F outer c h).mpr
  rw [label_core,NativeTwoSeamNormalization.label_hub]
  exact ⟨R.alpha d,rfl,by rw [R.alpha_involutive]⟩

include four separates in
theorem upper (old : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6) :
    ∀ v, v ≠ c → degree S v ≤ 6 := by
  intro v away
  by_cases same : v = h
  · rw [same,hub_two R d geometry four repeated side separates F outer]
    decide
  · rw [degree_unchanged R d geometry four repeated side separates F outer v
      (off_seam R d geometry repeated side F v away same)]
    exact old _ (original_away R d geometry repeated side F v away)

include four separates in
theorem remote_minimum
    (old : ∀ v, v ≠ neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v) :
    ∀ v, v ≠ c → ¬ (rotationPrimalGraph S).Adj c v → 5 ≤ degree S v := by
  intro v away remote
  have notHub : v ≠ h := fun same =>
    remote (same.symm ▸ hub_edge R d geometry repeated side F outer)
  have far : ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) (L v) := by
    intro edge
    apply remote
    apply (adjacency R d geometry repeated side F outer c v).mpr
    rw [label_core]
    exact edge
  rw [degree_unchanged R d geometry four repeated side separates F outer v
    (off_seam R d geometry repeated side F v away notHub)]
  exact old _ (original_away R d geometry repeated side F v away) far

include four separates in
theorem odd_budget : (NativeCoreParity.oddOutside S c).card ≤
    (NativeCoreParity.oddOutside R (neighbour R d 0)).card := by
  apply Finset.card_le_card_of_injOn L
  · intro v member
    obtain ⟨away,odd⟩ := (Finset.mem_filter.mp member).2
    have notHub : v ≠ h := by
      intro same
      rw [same,hub_two R d geometry four repeated side separates F outer] at odd
      exact (by decide : ¬ Odd 2) odd
    have equal := degree_unchanged R d geometry four repeated side separates F outer v
      (off_seam R d geometry repeated side F v away notHub)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      original_away R d geometry repeated side F v away,equal ▸ odd⟩
  · intro v _ w _ same
    exact labels_injective R d geometry repeated side F same

include four separates in
theorem low : ∃ v, (rotationPrimalGraph S).Adj c v ∧ degree S v ≤ 4 := by
  refine ⟨h,hub_edge R d geometry repeated side F outer,?_⟩
  rw [hub_two R d geometry four repeated side separates F outer]
  decide

include four separates in
theorem frame
    (oldUpper : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6)
    (oldRemote : ∀ v, v ≠ neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v)
    (oldOdd : (NativeCoreParity.oddOutside R (neighbour R d 0)).card ≤ 12) :
    (∀ v, v ≠ c → degree S v ≤ 6) ∧
    (∀ v, v ≠ c → ¬ (rotationPrimalGraph S).Adj c v → 5 ≤ degree S v) ∧
    (NativeCoreParity.oddOutside S c).card ≤ 12 ∧
    ∃ v, (rotationPrimalGraph S).Adj c v ∧ degree S v ≤ 4 := by
  exact ⟨upper R d geometry four repeated side separates F outer oldUpper,
    remote_minimum R d geometry four repeated side separates F outer oldRemote,
    (odd_budget R d geometry four repeated side separates F outer).trans oldOdd,
    low R d geometry four repeated side separates F outer⟩

include geometry four separates in
theorem normalized_continuation
    (oldUpper : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6)
    (oldRemote : ∀ v, v ≠ neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v)
    (oldOdd : (NativeCoreParity.oddOutside R (neighbour R d 0)).card ≤ 12) :
    (rotationPrimalGraph S).Colorable 4 ∨ Nonempty (NativeTwoNormalization.Form S) := by
  obtain ⟨higher,remote,odd,low⟩ := frame R d geometry four repeated side separates F outer
    oldUpper oldRemote oldOdd
  exact NativeTwoNormalization.normalize S c (NativeTriangularRealization.geometry F.toForm outer)
    higher remote odd low

end
end FourColor.NativeTwoSeamBudget
