import Mettapedia.Combinatorics.WitnessRigidity.SkipMaskSurplus

/-!
# A common exponential price for two different kinds of evidence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipMask
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {p q : I × I} {O : Bits I → Finset I}
variable [Fintype I]
variable [Fintype B] {h r e : ℕ}
variable {ℓ : ℕ} {f : Mask (I × I)}

theorem factor_ge (I : Type*) [Fintype I] : 1 ≤ factorCount I := by
  have hh : (1:ℝ) ≤ Fintype.card (Index I × Index I) := by
    exact_mod_cast Fintype.card_pos
  unfold factorCount
  linarith

theorem good_decay [Nonempty I] (hg : Correct G d) (hi : Induced G H)
    (hs : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i) (hn : a ≠ c)
    (hP : ∀ x, P x → Good G H d a c r ℓ x) :
    (bulk (base G) P)^48 * growth^ℓ ≤ (factorCount I)^48 := by
  have hh := (base_pins hs hl).pos
  have hh' := bulk_pos hh P
  have hf := zero_le_one.trans (factor_ge I)
  rcases hh'.eq_or_lt with he|he
  · rw [← he,zero_pow (by decide : 48 ≠ 0),zero_mul]
    exact pow_nonneg hf _
  obtain ⟨K,hK,h,e,Q,hb,hc,hd⟩ := choose_profile hh hn hP he
  exact absorb hf hh' (bulk_pos hh Q) (direct_bulk hg (hi.sub hK) hs hl hn hd) hc hb

theorem stars_decay [Nonempty I] {side : I → Bool} {t : Bool} (hg : Correct G d)
    (hs : Across G side) (hl : ∀ i j, G i j → G j i) (hn : a ≠ c)
    (hP : ∀ x, P x → StarCase G d a c side t h r e x)
    (hu : loss r e + ℓ ≤ h) :
    (bulk (base G) P)^48 * growth^ℓ ≤ (factorCount I)^48 := by
  have hp := star_decay hg hs hl hn hP hu
  have hg' := growth_pos
  have hk := base_pins hl (fun i h => hs _ _ h rfl)
  have he : bulk (base G) P ≤ 1 :=
    (sum_le_sum (s := univ) (fun _ _ => keep_le hk.pos P _)).trans_eq hk.total
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (bulk_pos hk.pos P) he (by decide : 3 ≤ 48))
      (pow_nonneg hg'.le _)).trans (hp.trans (one_le_pow₀ (factor_ge I)))

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipMask
