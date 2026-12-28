import Mettapedia.Combinatorics.WitnessRigidity.SkipTraceAnchor

/-!
# An absolute bound on the mass of a prescribed star census
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
open Finset CrossMass CrossRead SkipLaw
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable [Fintype B]
variable [Fintype I]
variable {side : I → Bool} {t : Bool} {O : Bits I → Finset I}
variable {h r e : ℕ}
variable [Nonempty I]

def quietRate : ℝ := 1 - (1 - 1 / 16) * (1 / 300) * (1 / 300)

theorem Test.saving (T : Test G d a c side t h r e z m w)
    (hg : Correct G d) (hs : Across G side) (hn : a ≠ c) :
    (∑ x, w x)^3 * (1/16)^e ≤ (bill r e)^2 * quietRate^h := by
  have hh : ∀ x, w x ≠ 0 → ∃ u v k : Fin h → I, Pairs u v ∧ Function.Injective k ∧
      ∀ l, Star G d a c side t x (u l) (v l) (k l) :=
    fun x hx => (T.win x hx).stars
  choose! u v k hw using hh
  rw [← Fintype.card_fin h,quietRate]
  apply (T.cell hg).slice.bernoulli (u := u) (v := v) (c := k) T.pins.toDistribution
    T.lower (deterministic _ (T.cell hg).frozen) (deterministic _ (T.cell hg).frozen)
    (T.pins.independent (fun _ hi => fixed_unblocked hs hi))
  · unfold bill; positivity
  · intro x hx
    have hh := ((T.pos x).lt_of_ne (Ne.symm hx)).trans_le (T.lower x)
    rw [read_overlap (T.agree hx) (T.orig hx),← (T.win x hx).ones,← (T.win x hx).zeros]
    exact charge_sum T.pins hh.ne' _
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro x hx
    exact (double_off (T.agree hx) (T.orig hx)).trans_eq (T.win x hx).zeros
  · intro x hx
    exact ⟨(hw x hx).2.1,fun j => ((hw x hx).2.2 j).after hn (T.agree hx) (T.orig hx)⟩
  · intro x hx
    refine ⟨(hw x hx).1,fun j => ?_⟩
    have g := (hw x hx).2.2 j
    exact ⟨T.rate_eq hs hx (g.left.out _) g.colorL g.freeL,
      T.rate_eq hs hx (g.right.out' _) g.colorR g.freeR⟩

theorem star_bulk (hg : Correct G d) (hs : Across G side) (hl : ∀ i j, G i j → G j i)
    (hn : a ≠ c) (hP : ∀ x, P x → StarCase G d a c side t h r e x) :
    (bulk (base G) P)^3 * (1/16)^e ≤ (bill r e)^2 * quietRate^h := by
  have hu : ∀ i, ¬ G i i := fun i hh => hs i i hh rfl
  have hp := bulk_pos (base_pins hl hu).pos P
  rcases hp.eq_or_lt with he|he
  · rw [← he,zero_pow (by decide : 3 ≠ 0),zero_mul]
    have hq : 0 ≤ quietRate := by norm_num [quietRate]
    positivity
  obtain ⟨z,m,_,hm,hb⟩ := condition hl hu (fixed_stable hs t (stable_out d a c)) he
  have T : Test G d a c side t h r e z m (keep m P) :=
    ⟨hm,fun x hx => hP x (kept hx).2,keep_le hm.pos P,keep_pos hm.pos P⟩
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hb 3)
    (by positivity)) (T.saving hg hs hn)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipTrace
