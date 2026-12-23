import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftSmall

/-!
# Recovering every binary pattern law from the positive intersections
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open LocalCertificate
variable {W : Type*} [DecidableEq W] {k : ℕ}
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {f : X → W → Bool} {g : Y → W → Bool}
def pattern (s t : Finset W) :=
  JointTest.bit (fun z : W → Bool => (∀ a ∈ s, z a = true) ∧ (∀ b ∈ t, z b = false))

def Intersections (k : ℕ) (p : X → ℝ) (q : Y → ℝ) (f : X → W → Bool) (g : Y → W → Bool) :=
  ∀ s : Finset W, s.card ≤ k → mean p (pattern s ∅ ∘ f) = mean q (pattern s ∅ ∘ g)

omit [Fintype X] in
theorem split (s t : Finset W) (a : W) (f : X → W → Bool) :
    pattern s (insert a t) ∘ f = pattern s t ∘ f - pattern (insert a s) t ∘ f := by
  ext x
  cases ha : f x a <;> simp [pattern,JointTest.bit,ha]
  split_ifs <;> simp_all

theorem patterns (h : Intersections k p q f g) (s t : Finset W) (hs : (s ∪ t).card ≤ k) :
    mean p (pattern s t ∘ f) = mean q (pattern s t ∘ g) := by
  induction t using Finset.induction_on generalizing s with
  | empty => exact h s (by simpa using hs)
  | @insert a t _ ih =>
    rw [split,split,mean_sub,mean_sub]
    rw [union_insert] at hs
    rw [ih s (le_trans (card_le_card (subset_insert _ _)) hs),ih (insert a s)
      (by rwa [insert_union])]

theorem event (s : Finset W) (b : s → Bool) :
    ∃ t ⊆ s, JointTest.bit (fun z : W → Bool => read s z = b) = pattern t (s \ t) := by
  let t := s.filter (fun a => ∃ h : a ∈ s, b ⟨a,h⟩ = true)
  refine ⟨t,filter_subset _ _,?_⟩
  have he (z : W → Bool) : read s z = b ↔
      (∀ a ∈ t, z a = true) ∧ (∀ a ∈ s \ t, z a = false) := by
    constructor
    · intro h
      constructor
      · intro a ha
        obtain ⟨_,h',hh⟩ := mem_filter.mp ha
        exact (congrFun h ⟨a,h'⟩).trans hh
      intro a ha
      obtain ⟨ha,ht⟩ := mem_sdiff.mp ha
      exact (congrFun h ⟨a,ha⟩).trans (Bool.eq_false_iff.mpr
        (fun hb => ht (mem_filter.mpr ⟨ha,ha,hb⟩)))
    rintro ⟨ht,hn⟩
    funext a
    cases hb : b a
    · apply hn
      refine mem_sdiff.mpr ⟨a.property,?_⟩
      intro hm
      obtain ⟨_,_,hh⟩ := mem_filter.mp hm
      exact Bool.false_ne_true (hb.symm.trans hh)
    exact ht _ (mem_filter.mpr ⟨a.property,a.property,hb⟩)
  exact congrArg JointTest.bit (funext fun z => propext (he z))

theorem sufficient (h : Intersections k p q f g) : Small k p q f g := by
  intro s hs b
  obtain ⟨t,ht,he⟩ := event s b
  have hh := patterns h t (s \ t) (by rwa [union_sdiff_of_subset ht])
  rw [← he] at hh
  rw [mass_event,mass_event]
  exact hh

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
