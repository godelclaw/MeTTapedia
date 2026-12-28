import Mettapedia.Combinatorics.WitnessRigidity.SkipLawLive

/-!
# A constant fraction of the hard-core law carries reusable tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
open Finset CrossMass CrossRead
open scoped Classical

variable {I : Type*}

noncomputable section

variable {G : I → I → Prop} {x y : Bits I} {i j : I} {S : Finset I}
variable [Fintype I] {m : Bits I → ℝ}
variable {F : Finset I} {z : Bits I}

def Typical (G : I → I → Prop) (x : Bits I) :=
  50 * Fintype.card I + 200 * ones x ≤ (edges G x).card

theorem Pins.typical_upper (h : Pins G ∅ z m) (hd : ∀ i, (nb G i).card ≤ 100) :
    (∑ x, m x * (edges G x).card) ≤
      50 * (Fintype.card I : ℝ) + 200 * (∑ x, m x * (SkipLaw.ones x : ℝ)) +
        100 * Fintype.card I * bulk m (Typical G) := by
  have he : 50 * (Fintype.card I : ℝ) = ∑ x, 50 * Fintype.card I * m x := by rw [← mul_sum,h.total,mul_one]
  conv_rhs => lhs;lhs;rw [he]
  simp only [bulk,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hx := h.pos x
  by_cases ht : Typical G x
  · have hh : (edges G x).card ≤ 100 * Fintype.card I :=
      (card_filter_le _ _).trans (arc_limit hd)
    have hu : ((edges G x).card : ℝ) ≤ 100 * Fintype.card I := by exact_mod_cast hh
    simp only [keep,ht,ite_true]
    nlinarith [mul_le_mul_of_nonneg_left hu hx, mul_nonneg hx (Nat.cast_nonneg (SkipLaw.ones x) (α := ℝ)),
      mul_nonneg hx (Nat.cast_nonneg (Fintype.card I) (α := ℝ))]
  · have hh := le_of_not_ge ht
    have hu : ((edges G x).card : ℝ) ≤ 50 * Fintype.card I + 200 * (SkipLaw.ones x : ℝ) := by
      exact_mod_cast hh
    simp only [keep,ht,ite_false]
    nlinarith [mul_le_mul_of_nonneg_left hu hx]

theorem Pins.typical (h : Pins G ∅ z m) (hd : ∀ i, (nb G i).card ≤ 100)
    (he : 9998 * Fintype.card I ≤ 100 * (arcs G).card)
    (hn : 0 < Fintype.card I) : 1 / 200 ≤ bulk m (Typical G) := by
  have ha : 9998 * (Fintype.card I : ℝ) ≤ 100 * (arcs G).card := by exact_mod_cast he
  have hb : (0 : ℝ) < Fintype.card I := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hb
  linarith [h.live_mean hd,h.typical_upper hd,h.ones,ha]

theorem base_typical (hs : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i)
    (hd : ∀ i, (nb G i).card ≤ 100)
    (he : 9998 * Fintype.card I ≤ 100 * (arcs G).card)
    (hn : 0 < Fintype.card I) : 1 / 200 ≤ bulk (base G) (Typical G) :=
  (base_pins hs hl).typical hd he hn

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLaw
