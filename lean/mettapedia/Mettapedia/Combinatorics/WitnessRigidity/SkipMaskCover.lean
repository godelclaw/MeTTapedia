import Mettapedia.Combinatorics.WitnessRigidity.SkipMaskDecay

/-!
# Counting a cover by locally expensive observations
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
variable {Y : Type*} [Fintype Y]

def Small (G : I → I → Prop) (P : Bits I → Prop) (ℓ : ℕ) :=
  (bulk (base G) P)^48 * growth^ℓ ≤ (factorCount I)^48

omit [Fintype B] in
theorem empty_small (G : I → I → Prop) (ℓ : ℕ) : Small G (fun _ => False) ℓ := by
  have hh := zero_le_one.trans (factor_ge I)
  simp [Small,bulk,keep,pow_nonneg hh]

omit [Fintype B] in
theorem small_of_false (ℓ : ℕ) (G : I → I → Prop) (h : ∀ x, ¬ P x) : Small G P ℓ := by
  have he : P = (fun _ => False) := funext fun x => propext (iff_false_intro (h x))
  rw [he];exact empty_small _ _

omit [Fintype B] in
theorem capacity [Nonempty I] {f : Y → Bits I → Prop} (hs : ∀ i j, G i j → G j i)
    (hl : ∀ i, ¬ G i i) (hd : ∀ i, (nb G i).card ≤ 100)
    (he : 9998 * Fintype.card I ≤ 100 * (arcs G).card)
    (hu : ∀ y, Small G (f y) ℓ)
    (hc : ∀ x, Legal G x → Typical G x → ∃ y, f y x) :
    growth^ℓ ≤ (200 * Fintype.card Y * factorCount I)^48 := by
  have hp := base_pins hs hl
  have hh := (base_typical hs hl hd he Fintype.card_pos).trans
    (cover hp.pos (f := f) fun x hx => hc x (hp.support hx).1)
  have hy : (univ : Finset Y).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hh
    norm_num at hh
  obtain ⟨z,_,hz⟩ := exists_max_image univ (fun y => bulk (base G) (f y)) hy
  have hb : (1:ℝ) ≤ 200 * Fintype.card Y * bulk (base G) (f z) := by
    have hg := hh.trans (sum_le_sum hz)
    rw [sum_const,card_univ,nsmul_eq_mul] at hg
    linarith
  calc
    _ ≤ (200 * Fintype.card Y * bulk (base G) (f z))^48 * growth^ℓ :=
      le_mul_of_one_le_left (pow_nonneg growth_pos.le _) (one_le_pow₀ hb)
    _ ≤ _ := by
      rw [mul_pow,mul_assoc,mul_pow (200 * (Fintype.card Y : ℝ))]
      exact mul_le_mul_of_nonneg_left (hu z) (by positivity)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipMask
