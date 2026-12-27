import Mettapedia.Combinatorics.WitnessRigidity.PermutationCutsGlynn

/-!
# Pairing opposite sign vectors clears exactly one factor of two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
open Finset CutChain
open scoped Classical

variable {K I T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype T]

noncomputable section

open IntegralPermanent

def side (j : I) : Finset (Finset I) := univ.filter (fun s => j ∈ s)

theorem twice (j : I) {R : Type*} [AddCommMonoid R] (f : Finset I → R)
    (e : ∀ s, f sᶜ = f s) :
    (∑ s ∈ side j, f s) + (∑ s ∈ side j, f s) = ∑ s, f s := by
  have a : ∑ s ∈ side j, f s = ∑ s ∈ (side j)ᶜ, f s := by
    refine sum_bij' (fun s _ => sᶜ) (fun s _ => sᶜ) ?_ ?_ ?_ ?_ ?_
    · intro s h
      simpa [side] using h
    · intro s h
      simpa [side] using h
    · exact fun _ _ => compl_compl _
    · exact fun _ _ => compl_compl _
    exact fun _ _ => (e _).symm
  exact (congrArg (· + ∑ s ∈ side j, f s) a).trans (sum_compl_add_sum _ _)

variable {n : ℕ}

theorem side_card (j : Fin (n+1)) : (side j).card = 2^n := by
  have h := twice j (fun _ => (1:ℕ)) (fun _ => rfl)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_finset,
    Fintype.card_fin,pow_succ,Nat.cast_id] at h
  omega

theorem glynn (n : ℕ) : Decomposition ((2:ℤ)^n) (n+1) (2^n) := by
  let j : Fin (n+1) := 0
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe (side j)).trans (side_card j))).symm
  refine ⟨fun i => weight (e i).val,fun i _ => sign (e i).val,?_⟩
  intro x
  change ∑ i, value x (e i).val = _
  rw [Fintype.sum_equiv e _ (fun S => value x S.val) (fun _ => rfl),sum_coe_sort]
  have h := twice j (value x) (value_compl x)
  rw [glynn_full,pow_succ] at h
  split at h <;> simp only [*,ite_true,ite_false] <;> omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
