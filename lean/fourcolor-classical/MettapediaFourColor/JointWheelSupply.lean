import MettapediaFourColor.GeometricWheelOpenBoundary
import MettapediaFourColor.JointWheelPacking

/-!
# Geometric supply of valid separated simultaneous wheel occurrences

Euler supplies linearly many complete six-stars. The explicit short-cycle
geometry recognizes each as an actual matched wheel, including independent
hats and connected open boundary. Bounded-degree packing supplies the
same separation used by the simultaneous planar quotient and shared
reconstruction theorem. None of these suppliers uses noncolourability.
-/

namespace FourColor.JointWheelSupply

open SimpleGraph MatchedWheelOccurrence
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] [G.LocallyFinite] (R : SimpleGraphDartRotation.Data G)
  (geometry : WheelGeometricDomain.Data R)

def centreDart (v : (SeparatedStarPacking.centres G : Set V)) : G.Dart := by
  classical
  have degree : G.degree v.val = 6 := (Finset.mem_filter.mp v.property).2.1
  have neighbor : ∃ w, G.Adj v.val w :=
    (G.degree_pos_iff_exists_adj v.val).mp (by omega)
  exact ⟨(v.val, neighbor.choose), neighbor.choose_spec⟩

theorem centre_degree (v : (SeparatedStarPacking.centres G : Set V)) :
    G.degree (centreDart v).fst = 1 + 5 := (Finset.mem_filter.mp v.property).2.1

theorem centre_profile (v : (SeparatedStarPacking.centres G : Set V))
    (i : EvenWheelBoundaryReading.Index 1) :
    G.degree (GeometricWheelIndependentHats.petal R (centreDart v) i) =
      if i ∈ (∅ : Finset (EvenWheelBoundaryReading.Index 1)) ∨
        i - 1 ∈ (∅ : Finset (EvenWheelBoundaryReading.Index 1)) then 5 else 6 := by
  simp only [Finset.notMem_empty, or_self, ite_false]
  exact (Finset.mem_filter.mp v.property).2.2 _
    (EvenWheelBoundaryReading.petal_adjacent R (centreDart v) i)

def recognize (v : (SeparatedStarPacking.centres G : Set V)) : MatchedWheelOccurrence.Data G :=
  GeometricMatchedWheel.occurrence R geometry (centreDart v) (centre_degree v) ∅
    (centre_profile R v) (by decide) (by simp)

@[simp] theorem recognize_hub (v : (SeparatedStarPacking.centres G : Set V)) :
    (recognize R geometry v).hub = v.val := rfl

theorem recognize_boundary (v : (SeparatedStarPacking.centres G : Set V)) :
    (G.induce {x | x ∉ (recognize R geometry v).cluster ∧
      ∃ y ∈ (recognize R geometry v).cluster, G.Adj y x}).Connected :=
  GeometricWheelOpenBoundary.occurrence_boundary R geometry (centreDart v)
    (centre_degree v) ∅ (centre_profile R v) (by decide) (by simp)

include geometry in
/-- Quantitative supply includes the actual recognized patches and their
geometric guards, rather than only a packing of candidate centres. -/
theorem supplied (sphere : SphericalSixStarSupply.Sphere G R)
    (degrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6) :
    ∃ selected : Finset V, ∃ P : {x // x ∈ selected} → MatchedWheelOccurrence.Data G,
      (∀ i, (P i).hub = i.val) ∧ JointWheelQuotient.Separated P ∧
      JointWheelExterior.NoCross P ∧
      (∀ i, (G.induce (JointWheelExterior.boundary P i)).Connected) ∧
      Fintype.card V - 72 ≤ 16807 * selected.card := by
  classical
  obtain ⟨selected, contained, apart, budget⟩ :=
    SeparatedStarPacking.supplied_packing G R sphere degrees
  let P : {x // x ∈ selected} → MatchedWheelOccurrence.Data G :=
    fun i => recognize R geometry ⟨i.val, contained i.property⟩
  have hubs (i : {x // x ∈ selected}) : (P i).hub = i.val := rfl
  have separation : ∀ i j : {x // x ∈ selected}, i ≠ j →
      (P j).hub ∉ SeparatedStarPacking.ball G (P i).hub 5 := by
    intro i j different
    rw [hubs, hubs]
    exact apart i.val i.property j.val j.property (fun same => different (Subtype.ext same))
  have guards := JointWheelPacking.separated_guards P separation
  refine ⟨selected, P, hubs, guards.1, guards.2, ?_, budget⟩
  intro i
  exact recognize_boundary R geometry ⟨i.val, contained i.property⟩

end
end FourColor.JointWheelSupply
