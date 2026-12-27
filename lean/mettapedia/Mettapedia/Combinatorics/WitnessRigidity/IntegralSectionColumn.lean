import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionTrace

/-!
# A sharp bound on each diagonal entry from a signed test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

variable {P Q : Operator V A} {D E : ℤ}

theorem split_variation (D : ℤ) (w : Law V A) (a : V → A) :
    variation (D • atom a - w) + |w a| = variation w + |D - w a| := by
  unfold variation
  rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add _ (fun b => |w b|) (mem_univ a)]
  have he : ∑ b ∈ univ.erase a, |(D • atom a - w) b| =
      ∑ b ∈ univ.erase a, |w b| := by
    refine sum_congr rfl fun b hb => ?_
    simp [atom,(mem_erase.mp hb).1]
  rw [he]
  simp [atom,add_right_comm]

theorem column (D : ℤ) (w : Law V A) (a : V → A)
    (h : ∀ s, s ⊂ (univ : Finset V) → observe w s a = D * observe (atom a) s a) :
    D + (2 ^ Fintype.card V - 2) * (D - w a) ≤ variation w := by
  have he (s : Finset V) (hs : s ⊂ univ) : observe (D • atom a - w) s a = 0 := by
    have hh := observe_smul D (atom a) s a
    rw [observe,observe] at hh
    simp only [observe,Pi.sub_apply,sum_sub_distrib,hh]
    exact sub_eq_zero.mpr (h s hs).symm
  have hl := trade he
  rw [observe_univ,card_univ] at hl
  have hs : (D • atom a - w) a = D - w a := by simp [atom]
  rw [hs] at hl
  have hm := split_variation D w a
  have hn : 1 ≤ (2 : ℤ) ^ Fintype.card V := one_le_pow₀ (by decide)
  have ht := mul_le_mul_of_nonneg_left (le_abs_self (D - w a)) (sub_nonneg.mpr hn)
  simp only [sub_mul,one_mul] at ht
  rw [sub_mul,two_mul]
  have hw := le_abs_self (w a)
  omega

theorem Scaled.column (hp : Scaled (boundary univ) D P) (a : V → A) :
    D + (2 ^ Fintype.card V - 2) * deficit D P a ≤ variation (P (atom a)) :=
  IntegralSection.column D _ a (fun s hs => hp.recover _ s hs a)

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
