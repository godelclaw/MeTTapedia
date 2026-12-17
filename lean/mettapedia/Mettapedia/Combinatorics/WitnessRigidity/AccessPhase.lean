import Mettapedia.Combinatorics.WitnessRigidity.AccessDrops

/-!
# Multiplicative observations on arbitrary overlapping sets of bits

A phase is a product of two-valued factors. A nontrivial invertible
factor and its inverse each have degree one. Removing a bit from a
phase therefore costs at most one. Every phase cheaper than its length
forces a strict drop of its top monomial.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Access

open Observation

variable {I X K : Type*} [Field K] [DecidableEq I]
  {p : X → Finset I} {S T A : Finset I} {d : ℕ} {r : I → K}

def phase (r : I → K) (A z : Finset I) := ∏ i ∈ A, if i ∈ z then r i else 1

theorem phase_degree (p : X → Finset I) (r : I → K) (A : Finset I) :
    (fun x => phase r A (p x)) ∈ power (bits K p) #A := by
  let v i x := if i ∈ p x then r i else 1
  have one (i : I) : v i ∈ power (bits K p) 1 := by
    have m := (power (bits K p) 1).add_mem (constant 1)
      (Submodule.smul_mem _ (r i-1) (read_bit K p i))
    convert m using 1
    ext x
    by_cases h : i ∈ p x <;> simp [v,bit,h]
  simpa [phase,v] using product A v (fun _ => 1) (fun i _ => one i)

theorem phase_drop (nontrivial : ∀ i ∈ T, r i ≠ 1)
    (low : (fun x => phase r T (p x)) ∈ power (bits K p) d)
    (lt : d < #T) : Drops K p T := by
  let a (U : Finset I) := ∏ i ∈ U, (r i-1)
  let v (U : Finset I) x := a U * monomial K U (p x)
  have expand (x : X) : phase r T (p x) = ∑ U ∈ T.powerset, v U x := by
    calc
      _ = ∏ i ∈ T, (1+(r i-1)*bit K i (p x)) := by
        refine prod_congr rfl fun i _ => ?_
        by_cases h : i ∈ p x <;> simp [bit,h]
      _ = _ := by simp only [prod_one_add,prod_mul_distrib,v,a,monomial_eq]
  let W := power (bits K p) (#T-1)
  have sub : (fun x => ∑ U ∈ T.powerset.erase T, v U x) ∈ W := by
    apply Observation.sum
    intro U hu
    obtain ⟨ne,m⟩ := mem_erase.mp hu
    have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp m,ne⟩)
    exact W.smul_mem (a U) (power_mono (by omega) (read_monomial K p U))
  have top : a T ≠ 0 := prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (nontrivial i hi)
  refine ⟨#T-1,by omega,(W.smul_mem_iff top).mp ?_⟩
  convert W.sub_mem (power_mono (by omega) low) sub using 1
  funext x
  change v T x = phase r T (p x) - _
  rw [expand,← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl T))]
  simp

theorem phase_remove (unit : ∀ i ∈ A, r i ≠ 0) (sub : T ⊆ A)
    (low : (fun x => phase r A (p x)) ∈ power (bits K p) d) :
    (fun x => phase r T (p x)) ∈ power (bits K p) (d+#(A \ T)) := by
  convert multiply low (phase_degree p (fun i => (r i)⁻¹) (A \ T)) using 1
  funext x
  unfold phase
  rw [← prod_sdiff sub,mul_right_comm,← prod_mul_distrib]
  have z : (∏ i ∈ A \ T, ((if i ∈ p x then r i else 1) *
      (if i ∈ p x then (r i)⁻¹ else 1))) = 1 := by
    refine prod_eq_one fun i hi => ?_
    have e := unit i (mem_sdiff.mp hi).1
    by_cases m : i ∈ p x <;> simp [m,e]
  rw [z,one_mul]

theorem phase_excess (ok : ∀ i ∈ A, r i ≠ 0 ∧ r i ≠ 1)
    (low : (fun x => phase r A (p x)) ∈ power (bits K p) d)
    (excess : #A+d < 2*#(S ∩ A)) : Drops K p S := by
  have le : S ∩ A ⊆ A := inter_subset_right
  have sub := phase_remove (fun i hi => (ok i hi).1) le low
  have sz := card_sdiff_add_card_eq_card le
  exact (phase_drop (fun i hi => (ok i (le hi)).2) sub (by omega)).superset inter_subset_left

end Mettapedia.Combinatorics.WitnessRigidity.Access
