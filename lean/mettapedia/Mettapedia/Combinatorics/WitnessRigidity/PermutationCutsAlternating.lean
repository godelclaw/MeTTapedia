import Mettapedia.Combinatorics.WitnessRigidity.PermutationCutsModulus

/-!
# The determinant lower bound over arbitrary fields
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
open Finset CutChain
open scoped Classical

variable {K I T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype T]

noncomputable section

open IntegralPermanent

def alternating (K : Type*) [Field K] (x : I → I) : K :=
  if h : Function.Bijective x then
    (((Equiv.Perm.sign (Equiv.ofBijective x h)) : ℤˣ) : ℤ)
  else 0

omit [Fintype I] [DecidableEq I] in
theorem compose_perm (x : I → I) (p : Equiv.Perm I) :
    Function.Bijective (x ∘ p) ↔ Function.Bijective x := by
  refine ⟨fun h => ?_,fun h => h.comp p.bijective⟩
  have b := h.comp p.symm.bijective
  simpa [Function.comp_assoc] using b

theorem alternating_supported (K I : Type*) [Field K] [Fintype I] [DecidableEq I] :
    Supported (alternating K : (I → I) → K) := by
  intro x
  by_cases e : Function.Bijective x
  · rw [alternating,dite_eq_left e]
    refine iff_of_true ?_ e
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective x e)) with h|h <;>
      rw [h] <;> simp
  rw [alternating,dite_eq_right e]
  exact iff_of_false (fun h => h rfl) e

theorem alternating_exchange (K : Type*) [Field K] {i j : I} (d : i ≠ j) (x : I → I) :
    alternating K x = -1 * alternating K (x ∘ Equiv.swap i j) := by
  let p := Equiv.swap i j
  by_cases e : Function.Bijective x
  · have g := (compose_perm x p).mpr e
    have u : Equiv.ofBijective (x ∘ p) g = Equiv.ofBijective x e * p := Equiv.ext fun _ => rfl
    change alternating K x = -1 * alternating K (x ∘ p)
    rw [alternating,dite_eq_left e,alternating,dite_eq_left g,u,map_mul,show Equiv.Perm.sign p = -1 from
      Equiv.Perm.sign_swap d]
    simp
  rw [alternating,dite_eq_right e,alternating,dite_eq_right (mt (compose_perm x _).mp e),mul_zero]

theorem determinant {n : ℕ} (pos : n ≠ 0) {c : T → K} {a : T → Fin n → Fin n → K}
    (h : Represents (alternating K) c a) : 2^(n-1) ≤ Fintype.card T :=
  exchange_bound (alternating_supported K _) h pos (fun _ _ d => ⟨-1,alternating_exchange K d⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
