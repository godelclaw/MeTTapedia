import Mettapedia.Combinatorics.WitnessRigidity.ThreePointLower

/-!
# Uniqueness for any observations recovering separating upper sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

variable [Fintype X] {p q : X → ℝ}
variable {A : I → X → ℝ}

theorem recovered (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hs : Sorted p) (ht : Sorted q) (h : Observes p q)
    (he : mean p 1 = mean q 1) : p = q := by
  have hh : Observes q p := by
    intro x y hn
    obtain ⟨B,hb,hx,hy,hB⟩ := h x y hn
    exact ⟨B,hb,hx,hy,hB.symm⟩
  apply pointwise
  intro x
  have hw : tail p x = tail q x :=
    le_antisymm (tail_le hp hq hs h x) (tail_le hq hp ht hh x)
  have hc : (bit fun y => ¬ y ≤ x) = 1 - (bit fun y => y ≤ x) := by
    funext y
    by_cases h : y ≤ x <;> simp [bit,h]
  rw [tail,tail,hc,mean_sub,mean_sub,he] at hw
  exact sub_right_inj.mp hw

/-- Distinguishing all ordered laws with the same observations. -/
def Determines (A : I → X → ℝ) :=
  ∀ ⦃p q⦄, (∀ a, 0 ≤ p a) → (∀ a, 0 ≤ q a) → Sorted p → Sorted q →
    Recorded A p q → p = q

theorem Test.preserves (h : Test f) (hm : ∀ i, Modular (A i)) (hu : Determines A) :
    Preserved A f := by
  intro p q hp hq ht he hh
  obtain ⟨v,hv,ha,hf,hs⟩ := h.sort hp hh
  have hw : v = q := hu hv hq hs ht (fun i => (ha _ (hm i)).trans (he i))
  rwa [← hw]

theorem iff_test (hm : ∀ i, Modular (A i)) (hu : Determines A) :
    Preserved A f ↔ Test f :=
  ⟨fun h => h.test hm,fun h => h.preserves hm hu⟩

theorem simultaneous {J : Type*} (hm : ∀ i, Modular (A i)) (hu : Determines A)
    {F : J → X → ℝ} (hf : ∀ j, Test (F j)) (hp : ∀ x, 0 ≤ p x) :
    (∀ j, ∃ q, (∀ x, 0 ≤ q x) ∧ Recorded A p q ∧ mean q (F j) ≤ 0) ↔
      ∃ q, (∀ x, 0 ≤ q x) ∧ Recorded A p q ∧ Sorted q ∧ ∀ j, mean q (F j) ≤ 0 := by
  constructor
  · intro h
    obtain ⟨q,hq,hs,ht⟩ := exists_sort hp
    have he : Recorded A p q := fun i => (hs _ (hm i)).symm
    refine ⟨q,hq,he,ht,fun j => ?_⟩
    obtain ⟨r,hr,h₀,h₁⟩ := h j
    exact (hf j).preserves hm hu hr hq ht (fun i => (h₀ i).symm.trans (he i)) h₁
  · exact fun ⟨q,hq,he,_,h⟩ j => ⟨q,hq,he,h j⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
