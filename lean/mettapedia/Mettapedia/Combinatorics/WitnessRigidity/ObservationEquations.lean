import Mettapedia.Combinatorics.WitnessRigidity.ObservationTensor

/-!
# Equation lower bounds by the number of observable values

To force a field value to zero on a finite range, multiply one
linear factor for each nonzero value. This accounts only for values
that can arise, including when the field itself is infinite.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {X Y K : Type*} [Field K] {V : Set (X → K)} {W : Set (Y → K)}
  {f g : X → K} {d e k : ℕ}

theorem power_law (V : Set (X → K)) (d : ℕ) :
    LinearLaw (fun f => f ∈ power V d) :=
  ⟨Submodule.zero_mem _,fun a b => Submodule.add_mem _ a b,
    fun c {_} a => Submodule.smul_mem _ c a⟩

theorem sum {J : Type*} (S : Finset J) (u : J → X → K) (h : ∀ j ∈ S, u j ∈ power V d) :
    (fun x => ∑ j ∈ S, u j x) ∈ power V d := (power_law _ _).sum h

def exclude (B : Finset K) (u : K) := ∏ b ∈ B, (1 - b⁻¹*u)

theorem exclude_zero (B : Finset K) : exclude B 0 = 1 := by simp [exclude]

theorem exclude_mem {B : Finset K} {u : K} (hu : u ≠ 0) (mem : u ∈ B) :
    exclude B u = 0 := prod_eq_zero mem (by simp [hu])

theorem exclude_mem_power (B : Finset K) (hf : f ∈ power V d) :
    (fun x => exclude B (f x)) ∈ power V (B.card*d) := by
  have h := product B (fun b x => 1 - b⁻¹ * f x) (fun _ => d)
    (fun b _ => (power V d).sub_mem (constant 1) ((power V d).smul_mem b⁻¹ hf))
  rwa [sum_const_nat (fun _ _ => rfl)] at h

variable {I : Type*} [Fintype I]

theorem equations (q : I → X → K) (B : I → Finset K) (cost : I → ℕ)
    (observed : ∀ i, q i ∈ power V (cost i))
    (range : ∀ i x, q i x ≠ 0 → q i x ∈ B i)
    (binary : ∀ x, f x = 0 ∨ f x = 1)
    (eq : ∀ x, f x ≠ 0 ↔ ∀ i, q i x = 0) :
    f ∈ power V (∑ i, (B i).card * cost i) := by
  have he : f = (fun x => ∏ i, exclude (B i) (q i x)) := by
    funext x
    by_cases ok : f x ≠ 0
    · simp [(eq x).mp ok,(binary x).resolve_left ok,exclude_zero]
    have hn := mt (eq x).mpr ok
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    rw [not_ne_iff.mp ok]
    exact (prod_eq_zero (mem_univ i) (exclude_mem hi (range i x hi))).symm
  rw [he]
  exact product univ _ _ fun i _ => exclude_mem_power _ (observed i)

variable [Fintype X]

theorem Detects.equations (h : Detects V f d)
    (q : I → X → K) (B : I → Finset K) (cost : I → ℕ)
    (observed : ∀ i, q i ∈ power V (cost i))
    (range : ∀ i x, q i x ≠ 0 → q i x ∈ B i)
    (binary : ∀ x, f x = 0 ∨ f x = 1)
    (eq : ∀ x, f x ≠ 0 ↔ ∀ i, q i x = 0) :
    d ≤ ∑ i, (B i).card * cost i :=
  h.lower (Observation.equations q B cost observed range binary eq)

theorem Detects.finite_field [Fintype K] (h : Detects V f d)
    (q : I → X → K) (observed : ∀ i, q i ∈ power V e)
    (binary : ∀ x, f x = 0 ∨ f x = 1)
    (eq : ∀ x, f x ≠ 0 ↔ ∀ i, q i x = 0) :
    d ≤ Fintype.card I * ((Fintype.card K - 1) * e) := by
  classical
  have b := h.equations q (fun _ => univ.erase 0) (fun _ => e)
    observed (fun i x ne => mem_erase.mpr ⟨ne,mem_univ _⟩) binary eq
  rwa [sum_const_nat (fun _ _ => rfl),card_erase_of_mem (mem_univ _),card_univ,card_univ] at b

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
