import Mettapedia.Combinatorics.WitnessRigidity.SkipTraceCurrency
import Mettapedia.Combinatorics.WitnessRigidity.GapCells

/-!
# The cost of missed star tests under a bounded violation allowance
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass SkipLaw SkipTrace
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B]
variable {G : I → I → Prop} {x y z : Bits I} {U F : Finset I}
variable {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {side : I → Bool} {t : Bool}
variable {h r e ℓ k g D : ℕ}
variable [Nonempty I]

theorem saving (T : Test G d a c side t h r e z m w)
    (hg : Allows G g d) (hs : Across G side) (hn : a ≠ c) :
    (∑ x, w x)^3 * (1/16)^(e+2*g) ≤ (bill r e)^2 * quietRate^h := by
  have hh : ∀ x, w x ≠ 0 → ∃ u v k : Fin h → I, Pairs u v ∧ Function.Injective k ∧
      ∀ l, Star G d a c side t x (u l) (v l) (k l) :=
    fun x hx => (T.win x hx).stars
  choose! u v k hw using hh
  rw [← Fintype.card_fin h,quietRate]
  have H : Histories d a c (outside d a c z) z w :=
    ⟨no_edges d,T.pos,fun _ hx => (T.win _ hx).pass,fun _ hx => T.agree hx,
      fun _ hx => (T.orig hx).symm.subset⟩
  apply (hg.safe H).star_mass H.slice (u := u) (v := v) (c := k) T.pins.toDistribution
    T.lower (deterministic _ H.frozen) (deterministic _ H.frozen)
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

theorem star_bulk (hg : Allows G g d) (hs : Across G side) (hl : ∀ i j, G i j → G j i)
    (hn : a ≠ c) (hP : ∀ x, P x → StarCase G d a c side t h r e x) :
    (bulk (base G) P)^3 * (1/16)^(e+2*g) ≤ (bill r e)^2 * quietRate^h := by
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
    (by positivity)) (saving T hg hs hn)

theorem star_decay (hg : Allows G g d) (hs : Across G side)
    (hl : ∀ i j, G i j → G j i) (hn : a ≠ c)
    (hP : ∀ x, P x → StarCase G d a c side t h r e x)
    (hu : loss r e + 2*ℓ ≤ h) (hb : 1200000*g ≤ ℓ) :
    (bulk (base G) P)^3 * growth ^ ℓ ≤ 1 := by
  have hh := star_bulk hg hs hl hn hP
  apply convert_star (r := r) (e := e+2*g) (h := h)
  · refine hh.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg
      (by norm_num [quietRate] : 0 ≤ quietRate) _))
    apply pow_le_pow_left₀ (by unfold bill; positivity)
    unfold bill
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  · unfold loss at *
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
