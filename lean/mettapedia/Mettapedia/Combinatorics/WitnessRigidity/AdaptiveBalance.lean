import Mettapedia.Combinatorics.WitnessRigidity.AdaptiveMass

/-!
# A simultaneous bound for all three children
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Adaptive

open Observation

variable {Y : Type*} {D : Submodule F (Y → F)} {A : Finset Y}

def part (A : Finset Y) (f : Y → F) (a : F) := A.filter (fun y => f y = a)

theorem split_sum (f : Y → F) (a : F) (g : Y → ℕ) :
    ∑ y ∈ A, g y = (∑ y ∈ part A f a, g y) + (∑ y ∈ part A f (a+1), g y) +
      (∑ y ∈ part A f (a-1), g y) := by
  simp only [part,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have law : ∀ a b : F, (b = a ∧ b ≠ a+1 ∧ b ≠ a-1) ∨
    (b ≠ a ∧ b = a+1 ∧ b ≠ a-1) ∨ (b ≠ a ∧ b ≠ a+1 ∧ b = a-1) := by decide
  rcases law a (f y) with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩ <;>
    simp_all

theorem measure (f : Y → F) (a : F) :
    mass A f = #(part A f a)^2 + #(part A f (a+1))^2 + #(part A f (a-1))^2 := by
  let g x := ∑ y ∈ A, if f x = f y then 1 else 0
  have t (b) : ∑ x ∈ part A f b, g x = #(part A f b)^2 := by
    have e (x) (hx : x ∈ part A f b) : g x = #(part A f b) := by
      unfold g
      rw [(mem_filter.mp hx).2]
      simp [part,eq_comm]
    rw [sum_const_nat e,pow_two]
  exact (split_sum f a g).trans (by rw [t,t,t])

def Balanced (A : Finset Y) (f : Y → F) :=
  ∀ a, (3 * (#(part A f a) : ℤ) - #A)^2 < 4 * (#A : ℤ)

theorem balance [Fintype D] (h : Separates D) (many : 1 < #A) :
    ∃ f : D, Balanced A f.val := by
  obtain ⟨f,t⟩ := improve h many
  refine ⟨f,fun a => ?_⟩
  have sum : #A = #(part A f.val a) + #(part A f.val (a+1)) + #(part A f.val (a-1)) :=
    by simpa using split_sum (A := A) f.val a (fun _ => 1)
  rw [measure f.val a,sum] at t
  rw [sum]
  zify at t
  push_cast
  nlinarith [sq_nonneg ((#(part A f.val (a+1)) : ℤ) - #(part A f.val (a-1)))]

end Adaptive
end Mettapedia.Combinatorics.WitnessRigidity
