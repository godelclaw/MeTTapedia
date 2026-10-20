import MettapediaFourColor.EvenWheelAttachmentReading
import MettapediaFourColor.EvenWheelAmbientModel
import MettapediaFourColor.GeometricWheelIndependentHats
import MettapediaFourColor.MatchedWheelTransport

/-!
# Complete matched-wheel occurrences from explicit geometric hypotheses

The actual cyclic stars, degree profile and short-cycle conditions supply
all incidence, noncollision, independent-hat and free-attachment fields.
Recognition uses no noncolourability or minimal-counterexample premise.
The complete exterior and its ordered rim are transported faithfully.
-/
namespace FourColor.GeometricMatchedWheel

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EvenWheelBoundaryReading (Index)

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Finite V]
  {G : SimpleGraph V} [G.LocallyFinite]
  (R₀ : SimpleGraphDartRotation.Data G) (geometry : WheelGeometricDomain.Data R₀)
  {n : ℕ} (d : G.Dart)
  (degree : G.degree d.fst = n + 5)
  (pairs : Finset (Index n))
  (profile : ∀ i : Index n, G.degree
    (GeometricWheelIndependentHats.petal R₀ d i) =
      if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

abbrev Exterior := EvenWheelAmbientModel.Exterior R₀ d (n := n)
abbrev exterior := EvenWheelAmbientModel.exterior R₀ d (n := n)
abbrev attach := EvenWheelAmbientModel.attach R₀ d (n := n)

abbrev modelIso := EvenWheelAmbientModel.iso R₀ d
  (geometry.cyclic) degree
  (geometry.triangular)
  geometry.triangle_facial

def hats : Set (Exterior R₀ d (n := n)) :=
  {v | v.val ∈ GeometricWheelIndependentHats.retained R₀ geometry d degree pairs profile}

def free (i : Index n) : Exterior R₀ d (n := n) :=
  ⟨EvenWheelAttachmentReading.free R₀ d
      (geometry.cyclic) degree
      (geometry.triangular) pairs i,
    EvenWheelAttachmentReading.free_ne_hub _ _ _ _ _ _ profile i,
    fun j => EvenWheelAttachmentReading.free_ne_petal _ _ _ _ _ _ profile
      geometry.triangle_facial i j⟩

theorem independent : ∀ u ∈ hats R₀ geometry d degree pairs profile,
    ∀ v ∈ hats R₀ geometry d degree pairs profile,
      ¬ (exterior R₀ d).Adj u v := by
  intro u hu v hv
  exact GeometricWheelIndependentHats.retained_independent R₀ geometry d degree pairs profile
    u.val hu v.val hv

theorem free_attached (i : Index n) : free R₀ geometry d degree pairs profile i ∈
    attach R₀ d i := by
  change G.Adj (GeometricWheelIndependentHats.petal R₀ d i)
    (EvenWheelAttachmentReading.free R₀ d
      (geometry.cyclic) degree
      (geometry.triangular) pairs i)
  exact EvenWheelAttachmentReading.free_adj _ _ _ _ _ _ i

theorem free_outside (i : Index n) : free R₀ geometry d degree pairs profile i ∉
    hats R₀ geometry d degree pairs profile := by
  exact EvenWheelAttachmentReading.free_not_retained _ _ _ _ _ _ profile
    geometry.triangle_facial
    geometry.four_cycle_chord i

theorem attachments (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs)
    (i : Index n) (v : Exterior R₀ d (n := n))
    (adj : v ∈ attach R₀ d i) :
    v ∈ hats R₀ geometry d degree pairs profile ∨
      v = free R₀ geometry d degree pairs profile i := by
  rcases EvenWheelAttachmentReading.attachments _ _ _ _ _ _ profile disjoint i adj
      v.property.1 v.property.2 with h | h
  · exact Or.inl h
  · exact Or.inr (Subtype.ext h)

theorem paired_free (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs)
    (i : Index n) (marked : i ∈ pairs) :
    free R₀ geometry d degree pairs profile i =
      free R₀ geometry d degree pairs profile (i + 1) := by
  apply Subtype.ext
  exact EvenWheelAttachmentReading.paired_free _ _ _ _ _ _ profile disjoint i marked

theorem hat_incident (v : Exterior R₀ d (n := n))
    (kept : v ∈ hats R₀ geometry d degree pairs profile) :
    ∃ i : Index n, v ∈ attach R₀ d i := by
  rcases kept with ⟨i, _hi, eq⟩
  refine ⟨i, ?_⟩
  change G.Adj (GeometricWheelIndependentHats.petal R₀ d i) v.val
  rw [← eq]
  exact (GeometricWheelIndependentHats.petal_hat_iff R₀ geometry d degree pairs profile i i).mpr
    (Or.inl rfl)

def quotient : V → Option {v : Exterior R₀ d (n := n) //
    v ∉ hats R₀ geometry d degree pairs profile} :=
  EvenWheelJointRepair.quotient (n := n + 3) (hats R₀ geometry d degree pairs profile) ∘
    (modelIso R₀ geometry d degree).symm

theorem quotient_hub : quotient R₀ geometry d degree pairs profile d.fst = none := by
  let E := modelIso R₀ geometry d degree
  have back : E.symm d.fst = .inr none := E.symm_apply_apply (.inr none)
  change EvenWheelJointRepair.quotient (hats R₀ geometry d degree pairs profile)
    (E.symm d.fst) = none
  rw [back]
  rfl

theorem quotient_petal (i : Index n) :
    quotient R₀ geometry d degree pairs profile
      (GeometricWheelIndependentHats.petal R₀ d i) = none := by
  let E := modelIso R₀ geometry d degree
  have back : E.symm (GeometricWheelIndependentHats.petal R₀ d i) = .inr (some i) :=
    E.symm_apply_apply (.inr (some i))
  change EvenWheelJointRepair.quotient (hats R₀ geometry d degree pairs profile)
    (E.symm (GeometricWheelIndependentHats.petal R₀ d i)) = none
  rw [back]
  rfl

/-- The pure geometric recognizer supplies all fields of the actual
operation, including the independent hats and shared free attachments. -/
def occurrence (even : Even (n + 5)) (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) :
    MatchedWheelOccurrence.Data G :=
  MatchedWheelTransport.transport (modelIso R₀ geometry d degree)
    (MatchedWheelOccurrence.ofModel (exterior R₀ d) (attach R₀ d)
      (hats R₀ geometry d degree pairs profile) (free R₀ geometry d degree pairs profile)
      even (independent R₀ geometry d degree pairs profile)
      (attachments R₀ geometry d degree pairs profile disjoint)
      (free_attached R₀ geometry d degree pairs profile)
      (free_outside R₀ geometry d degree pairs profile)
      (hat_incident R₀ geometry d degree pairs profile))

theorem occurrence_cluster_iff (even : Even (n + 5))
    (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) (x : V) :
    x ∈ (occurrence R₀ geometry d degree pairs profile even disjoint).cluster ↔
      quotient R₀ geometry d degree pairs profile x = none := by
  classical
  let E := modelIso R₀ geometry d degree
  let P := MatchedWheelOccurrence.ofModel (exterior R₀ d) (attach R₀ d)
    (hats R₀ geometry d degree pairs profile) (free R₀ geometry d degree pairs profile)
    even (independent R₀ geometry d degree pairs profile)
    (attachments R₀ geometry d degree pairs profile disjoint)
    (free_attached R₀ geometry d degree pairs profile)
    (free_outside R₀ geometry d degree pairs profile)
    (hat_incident R₀ geometry d degree pairs profile)
  obtain ⟨y, rfl⟩ := E.surjective x
  change E y ∈ (MatchedWheelTransport.transport E P).cluster ↔
    EvenWheelJointRepair.quotient (hats R₀ geometry d degree pairs profile)
      (E.symm (E y)) = none
  rw [MatchedWheelTransport.cluster_image, E.symm_apply_apply]
  rcases y with y | (_ | i)
  · constructor
    · rintro ((impossible | ⟨i, impossible⟩) | ⟨w, hat, same⟩)
      · cases impossible
      · cases impossible
      · have member : y ∈ hats R₀ geometry d degree pairs profile := by
          rw [Sum.inl.inj same]
          exact hat
        exact EvenWheelJointRepair.quotient_hat _ _ member
    · intro same
      by_cases hat : y ∈ hats R₀ geometry d degree pairs profile
      · exact Or.inr ⟨y, hat, rfl⟩
      · rw [EvenWheelJointRepair.quotient_outside _ _ hat] at same
        exact (Option.some_ne_none _ same).elim
  · exact iff_of_true (Or.inl (Or.inl rfl)) rfl
  · exact iff_of_true (Or.inl (Or.inr ⟨i, rfl⟩)) rfl

@[simp] theorem occurrence_hub (even : Even (n + 5))
    (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) :
    (occurrence R₀ geometry d degree pairs profile even disjoint).hub = d.fst := rfl

@[simp] theorem occurrence_petal (even : Even (n + 5))
    (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) (i : Index n) :
    (occurrence R₀ geometry d degree pairs profile even disjoint).petal i =
      GeometricWheelIndependentHats.petal R₀ d i := rfl

end
end FourColor.GeometricMatchedWheel
