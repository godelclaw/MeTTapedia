import Mettapedia.Combinatorics.WitnessRigidity.JointTestPotential

/-!
# Cost certificates for all observers at once

A certificate is a finite nonnegative combination of the losses plus
two signed prices. The coefficients, prices and strict pointwise
inequality suffice to check it, even for an infinite test family.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}
variable {loss : I → X × Y → ℝ}

theorem joint_of_priced (hπ : Law π) (h : ∀ f ∈ priced p q loss, mean π f ≤ 0) :
    Joint p q π ∧ ∀ i, mean π (loss i) ≤ 0 := by
  classical
  have he (a : X → ℝ) (b : Y → ℝ) :
      mean π (fun z => a z.1) + mean π (fun z => b z.2) = mean p a + mean q b := by
    have hs (c : X → ℝ) (d : Y → ℝ) :
        mean p c + mean q d ≤ mean π (fun z => c z.1) + mean π (fun z => d z.2) := by
      have hh := h _ ⟨0,c,d,Mix.zero loss,rfl⟩
      rw [expected_price hπ, show mean π 0 = 0 by simp [mean]] at hh
      linarith
    have hm := hs (-a) (-b)
    simp only [mean, Pi.neg_apply, mul_neg,sum_neg_distrib] at hm
    exact le_antisymm (by unfold mean; linarith) (hs a b)
  refine ⟨⟨hπ.nn,?_,?_⟩,?_⟩
  · intro x
    have hh := he (fun i => if x = i then 1 else 0) 0
    simp [mean,Fintype.sum_prod_type,mul_ite] at hh
    rw [sum_comm] at hh
    simpa using hh
  · intro y
    have hh := he 0 (fun j => if y = j then 1 else 0)
    simpa [mean,Fintype.sum_prod_type,mul_ite] using hh
  · intro i
    have hh := h _ ⟨_,0,0,Mix.single loss i,rfl⟩
    rw [expected_price hπ] at hh
    simpa [mean] using hh

/-- Finite transport duality with simultaneous side constraints. -/
theorem joint_iff (hp : Law p) :
    (∃ π, Joint p q π ∧ ∀ i, mean π (loss i) ≤ 0) ↔
      ∀ g, Mix loss g → ∀ a b, ∃ z, price p q g a b z ≤ 0 := by
  constructor
  · rintro ⟨π,hπ,hi⟩ g hg a b
    apply (hπ.law hp).exists_le
    change mean π _ ≤ 0
    rw [hπ.price_cancel hp]
    exact hg.mean_nonpos π hi
  · intro h
    obtain ⟨π,hπ,ht,he⟩ := law_of_separation (priced p q loss) priced_zero priced_convex
      (fun _ hf _ ha => priced_scale hf ha) (by
        rintro _ ⟨g,a,b,hg,rfl⟩
        exact h g hg a b)
    exact ⟨π, joint_of_priced ⟨hπ,ht⟩ he⟩

theorem certificate_iff (hp : Law p) :
    (¬ ∃ π, Joint p q π ∧ ∀ i, mean π (loss i) ≤ 0) ↔
      ∃ g, Mix loss g ∧ ∃ a b, ∀ x y, a x + b y - (mean p a + mean q b) < g (x,y) := by
  rw [joint_iff hp]
  simp only [not_forall, not_exists, not_le,exists_prop,Prod.forall,price]
  refine exists_congr fun g => and_congr_right fun _ => exists_congr fun a =>
    exists_congr fun b => forall_congr' fun x => forall_congr' fun y => ?_
  constructor <;> intro h <;> linarith

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
