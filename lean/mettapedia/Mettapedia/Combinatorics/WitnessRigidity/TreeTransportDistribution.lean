import Mettapedia.Combinatorics.WitnessRigidity.TreeTransportStretch

/-!
# Precommitment to a coupling under a law of tree prices

On a finite support, testing pairwise sums detects exactness of the
average. Testing the whole average alone need not suffice.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
open Finset JointTest
open scoped Classical


variable {X I : Type*} [Fintype X] {μ : PMF I} {d : I → X → X → ℝ}

theorem exact_average (h : μ.support.Finite) (hd : ∀ i ∈ μ.support, Four (d i)) :
    (∀ p q, Law p → Law q →
      expect μ (fun i => value p q (d i)) = value p q (average μ d)) ↔
      ∀ i ∈ μ.support, ∀ j ∈ μ.support, Four (d i + d j) := by
  let f := fun i : μ.support => d i
  have he : Universal f ↔ ∀ i ∈ μ.support, ∀ j ∈ μ.support, Four (d i + d j) := by
    rw [universal_four (fun i => hd _ i.property)]
    exact ⟨fun h i hi j hj => h ⟨i,hi⟩ ⟨j,hj⟩,fun h i j => h i i.property j j.property⟩
  rw [← he]
  constructor
  · intro h' p q hp hq
    obtain ⟨π,hπ,hh⟩ := (adaptive_eq hp hq h d).mp (h' p q hp hq)
    exact ⟨π,hπ,fun i => hh _ i.property⟩
  intro h' p q hp hq
  obtain ⟨π,hπ,hh⟩ := h' p q hp hq
  exact (adaptive_eq hp hq h d).mpr ⟨π,hπ,fun i hi => hh ⟨i,hi⟩⟩

theorem Embeds.exact {V : Type} [MetricSpace V] {ν : PMF (Tree V)}
    [Fintype V] {k : ℝ} (h : Embeds ν k) :
    (∀ p q, Law p → Law q →
      expect ν (fun T => value p q T.distance) = value p q (average ν Tree.distance)) ↔
      ∀ T ∈ ν.support, ∀ S ∈ ν.support, Four (T.distance + S.distance) :=
  exact_average h.1 (fun T ht => (h.2.1 T ht).2.1.four)


end Mettapedia.Combinatorics.WitnessRigidity.TreeTransport
