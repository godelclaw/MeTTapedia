import Mettapedia.Combinatorics.WitnessRigidity.MaskUniqueCharacteristic

/-!
# Sharp cost of signed copies when each mask has unit price
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MaskUnique
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {T : Type*} [Fintype T] {c : T → ℤ} {p : T → Parts I}

omit [Fintype I] [DecidableEq I] in
theorem abs_sign (b : Parts I) : |weight b| = (b.card.factorial : ℤ) := by
  simp [weight,abs_mul,abs_prod,signBlock,abs_pow]

theorem mass (h : expansion p c) :
    (∑ b ∈ families I, (b.card.factorial : ℤ)) ≤ ∑ t, |c t| := by
  rw [← sum_fiberwise_of_maps_to (fun t (_ : t ∈ univ) => h.1 t)]
  apply sum_le_sum
  intro b hb
  have g : (∑ t with p t = b, c t) = weight b := by
    simpa only [Int.cast_id] using forced (grouped h) b hb
  rw [← abs_sign,← g]
  exact abs_sum_le_sum_abs _ _

theorem copies (h : expansion p c) (a : ∀ t, |c t| ≤ 1) :
    (∑ b ∈ families I, b.card.factorial) ≤ Fintype.card T := by
  have e := (mass h).trans (sum_le_sum (s := univ) fun t _ => a t)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  exact_mod_cast e

omit [Fintype I] [DecidableEq I] in
theorem fee (b : Parts I) : |∏ v ∈ b, signBlock ℤ v| = 1 := by
  simp [abs_prod,signBlock,abs_pow]

abbrev Tokens (I : Type*) [Fintype I] [DecidableEq I] :=
  Σ b : families I, Fin b.val.card.factorial

theorem realize (I : Type*) [Fintype I] [DecidableEq I] :
    Fintype.card (Tokens I) = ∑ b ∈ families I, b.card.factorial ∧
    ∃ (p : Tokens I → Parts I) (c : Tokens I → ℤ), expansion p c ∧ ∀ t, |c t| = 1 := by
  constructor
  · rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact sum_coe_sort (families I) (fun b => b.card.factorial)
  refine ⟨fun t => t.1.val,fun t => ∏ v ∈ t.1.val, signBlock ℤ v,
    ⟨fun t => t.1.property,fun σ => ?_⟩,fun _ => fee _⟩
  have g : (∑ b : families I, weight b.val * entry b.val σ) = (σ.sign : ℤ) :=
    (sum_coe_sort (families I) (fun b => weight b * entry b σ)).trans (coefficient σ)
  rw [Fintype.sum_sigma,g.symm]
  refine sum_congr rfl fun b _ => ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,weight,Int.cast_id,mul_assoc]

end

end Mettapedia.Combinatorics.WitnessRigidity.MaskUnique
