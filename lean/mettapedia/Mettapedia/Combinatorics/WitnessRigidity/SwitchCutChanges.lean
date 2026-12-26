import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutGluing

/-!
# Counting switches along a chain

A subset of the steps is determined by the colour of the first step
and the boundaries where the colour changes. Summing over subsets gives
a product, including for nonconstant widths and for a single step.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
open Matrix Finset
open scoped Classical

namespace Chain

variable {n : ℕ}

noncomputable def changes (s : Finset (Fin (n+1))) : Finset (Fin n) :=
  univ.filter (fun i => ¬ (i.castSucc ∈ s ↔ i.succ ∈ s))

noncomputable def code (s : Finset (Fin (n+1))) : Bool × Finset (Fin n) :=
  (decide (0 ∈ s),changes s)

theorem code_injective : Function.Injective (code (n := n)) := by
  intro s t e
  have base : 0 ∈ s ↔ 0 ∈ t := by simpa [code] using congrArg Prod.fst e
  have step : changes s = changes t := congrArg Prod.snd e
  ext i
  induction i using Fin.induction with
  | zero => exact base
  | succ i ih =>
    have same : i ∈ changes s ↔ i ∈ changes t := by rw [step]
    simp only [changes,mem_filter,mem_univ,true_and] at same
    tauto

noncomputable def encoding (n : ℕ) : Finset (Fin (n+1)) ≃ Bool × Finset (Fin n) :=
  Equiv.ofBijective code ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨code_injective,by simp [pow_succ,mul_comm]⟩)

theorem partition (w : Fin n → ℕ) :
    (∑ s : Finset (Fin (n+1)), ∏ i ∈ changes s, w i) = 2 * ∏ i, (1+w i) := by
  calc
    _ = ∑ y : Bool × Finset (Fin n), ∏ i ∈ y.2, w i :=
      Fintype.sum_equiv (encoding n) _ _ (fun _ => rfl)
    _ = _ := by
      have ex : (∏ i, (1+w i)) = ∑ s : Finset (Fin n), ∏ i ∈ s, w i := by
        simpa [add_comm] using Fintype.prod_add w (fun _ => (1 : ℕ))
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ex, two_mul]

end Chain

end Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
