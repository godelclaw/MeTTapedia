import Mettapedia.Combinatorics.WitnessRigidity.PercentMass

/-!
# Covers by computations with unrestricted use of nonprivate sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B] {G : I → I → Prop} {k : ℕ}
variable {A K T S : Finset I} {D : B → Finset I} {i j : I} {p : I × I}
variable {d : B → Block I} {x : Bits I} {side : I → Bool} {a c : B} {t : Bool}


variable {C : Type*} [Fintype C] {paint : I × I → C}
variable {z ε : ℝ}

variable [Nonempty I] {Y : Type*} [Fintype Y] [Nonempty Y]

theorem fit_capacity_on {S : Y → Bits I → Prop} (hg : Host G side paint k) (hk : 0 < k) (hr : Rich G)
    {blocks : Y → B → Block I} (hc : ∀ y, Corners G (blocks y) (S y))
    (hb : ∀ x, Legal G x → Plenty G x → ∃ y, S y x ∧ Fits G (blocks y) x k) :
    (Fintype.card I : ℝ) < amplitude (Fintype.card B) (Fintype.card C) *
      (200 + Real.log (Fintype.card Y) + fields (Fintype.card B) (Fintype.card C) *
        Real.log (Fintype.card I + 1)) := by
  have hu := plenty hg.toSparse hk hg.across hr Fintype.card_pos
  have hp := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 200) hu
  have ht := paid_capacity_on hg hp hc (fun x hx he => ⟨he,hb x hx he⟩)
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 200) hu
  rw [Real.log_div one_ne_zero (by norm_num), Real.log_one,
    show (200 : ℝ) = 2*100 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)] at hl
  have hA : (0:ℝ) < amplitude (Fintype.card B) (Fintype.card C) := by
    exact_mod_cast amplitude_pos _ _
  apply lt_of_le_of_lt ht (mul_lt_mul_of_pos_left _ hA)
  linarith only [hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]

theorem fit_capacity (hg : Host G side paint k) (hk : 0 < k) (hr : Rich G)
    {blocks : Y → B → Block I} (hc : ∀ y, Correct G (blocks y))
    (hb : ∀ x, Legal G x → Plenty G x → ∃ y, Fits G (blocks y) x k) :
    (Fintype.card I : ℝ) < amplitude (Fintype.card B) (Fintype.card C) *
      (200 + Real.log (Fintype.card Y) + fields (Fintype.card B) (Fintype.card C) *
        Real.log (Fintype.card I + 1)) :=
  fit_capacity_on (S := fun _ _ => True) hg hk hr (fun y => corners (hc y) _) (by
    intro x hx ht
    obtain ⟨y,hy⟩ := hb x hx ht
    exact ⟨y,trivial,hy⟩)

/-- Histories may be chosen separately on each input. A common deterministic
interpreter suffices for each block at any given pair of endpoints. -/
theorem fit_bound {b : ℕ} {Q : Type*} [Fintype Q] [Nonempty Q]
    (hg : Host G side paint k) (hk : 0 < k) (hr : Rich G)
    {blocks : (Fin (b+1) → Q) → Fin b → Block I}
    (hc : ∀ y, Correct G (blocks y))
    (hb : ∀ x, Legal G x → Plenty G x → ∃ y, Fits G (blocks y) x k)
    (hn : divisor b (Fintype.card C) ^ 2 ≤ Fintype.card I) :
    2 ^ (Fintype.card I / divisor b (Fintype.card C)) < Fintype.card Q := by
  have ht := fit_capacity hg hk hr hc hb
  rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at ht
  exact exponent hn Fintype.card_pos ht

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
