import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductLoss

/-!
# Two independent samples in one message class
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
open Finset Real Concentration
open scoped Classical BigOperators

noncomputable section

variable {I J X Z : Type*} {S : Finset J} {w : J → ℝ}

variable {L : Type*}

theorem cell [Fintype L] [Fintype X] [Nonempty X] (g : X → L) :
    ∃ E : Finset X, E.Nonempty ∧ (∀ x ∈ E, ∀ z ∈ E, g x = g z) ∧
      Fintype.card X ≤ Fintype.card L * E.card := by
  let T (l : L) := univ.filter (fun x => g x = l)
  have : Nonempty L := Nonempty.map g inferInstance
  obtain ⟨l,_,hl⟩ := exists_max_image univ (fun j => (T j).card) univ_nonempty
  have he := sum_le_sum hl
  have hh : ∑ j, (T j).card = Fintype.card X :=
    (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := g)
      (fun _ _ => mem_univ _)).symm.trans card_univ
  rw [hh,sum_const,card_univ,smul_eq_mul] at he
  refine ⟨T l,card_pos.mp ?_,fun x hx z hz =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm,he⟩
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz,mul_zero] at he
  exact Fintype.card_pos.not_ge he

theorem pair_expect [Fintype X] [Fintype Z] (g : X × Z → ℝ) :
    (𝔼 x, g x) = 𝔼 x, 𝔼 z, g (x,z) := by
  simpa only [univ_product_univ] using expect_product univ univ g

variable [Fintype I] [Fintype X]

def twin (x z : I → X) : I → X × X := fun i => (x i,z i)

theorem twin_expect (f : (I → X × X) → ℝ) :
    (𝔼 a, f a) = 𝔼 x, 𝔼 z, f (twin x z) := by
  rw [← pair_expect (fun p : (I → X) × (I → X) => f (twin p.1 p.2))]
  exact Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => X) (fun _ => X))
    _ _ (fun _ => rfl)

theorem twin_cell {E : Finset (I → X)} (hE : E.Nonempty) {l : ℕ}
    (hc : Fintype.card (I → X) ≤ l * E.card) :
    Restricted (fun p : ↥E × ↥E => twin p.1.val p.2.val) ((l:ℝ)^2) := by
  have : Nonempty ↥E := nonempty_coe_sort.mpr hE
  apply injective_restriction
  · intro p q he
    exact Prod.ext (Subtype.ext (funext fun i => congrArg Prod.fst (congrFun he i)))
      (Subtype.ext (funext fun i => congrArg Prod.snd (congrFun he i)))
  rw [Fintype.card_congr (Equiv.arrowProdEquivProdArrow I (fun _ => X) (fun _ => X)),
    Fintype.card_prod,Fintype.card_prod,Fintype.card_coe]
  exact_mod_cast (show Fintype.card (I → X) * Fintype.card (I → X) ≤ l^2*(E.card*E.card) by
    simpa only [mul_pow,← sq] using Nat.pow_le_pow_left hc 2)

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
