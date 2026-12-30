import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveCentral

/-!
# Lower examples for both the rank excess and the zero-hit deficit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open Filter
open scoped Real
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {a b : ℝ}


def majority (S : Finset I) := tailFamily S (S.card/2)

theorem majority_in (S : Finset I) : majority S ⊆ S.powerset := tail_in _ _

theorem majority_shape (hn : 2 ≤ S.card) :
    defect S (majority S) = excess S (majority S) ∧
    0 < excess S (majority S) ∧
    excess S (majority S) + 1 = S.card.choose (S.card/2) := by
  have hh : S.card/2 < S.card := by omega
  have := central_le S.card
  have := tail_defect hh
  have := tail_excess hh
  unfold majority
  omega

theorem majority_size (hn : 2 ≤ S.card) :
    2^S.card ≤ 2 * (majority S).card + S.card.choose (S.card/2) := by
  have hh := tail_size (show S.card/2 < S.card by omega)
  have := central_volume S.card
  unfold majority
  omega

theorem majority_distance (hn : 2 ≤ S.card) (hr : R ⊆ S) :
    2^S.card ≤ 2 * distance (majority S) R.powerset + S.card.choose (S.card/2) + 2 := by
  have hh := tail_lower (show S.card/2 < S.card by omega) hr
  have := central_volume S.card
  have := majority_size hn
  unfold majority at *
  omega

theorem scaled_lower (hc : 2 ≤ n) {d e : ℕ} (he : e + 1 = n.choose (n/2))
    (hd : 2^n ≤ 2*d + n.choose (n/2) + 2) :
    (leading * Real.sqrt n - 2) * e ≤ (d:ℝ) := by
  have hh : (2:ℝ)^n ≤ 2*d + (n.choose (n/2):ℝ) + 2 := by exact_mod_cast hd
  have h₀ : (e:ℝ)+1 = n.choose (n/2) := by exact_mod_cast he
  have h₁ : 1 ≤ (e:ℝ) := by
    have := central_le n
    exact_mod_cast (show 1 ≤ e by omega)
  have ha := central_lower n
  rw [← h₀] at ha hh
  linarith only [ha,hh,h₁,mul_nonneg leading_pos.le (Real.sqrt_nonneg (n:ℝ))]

theorem uniform_lower (ha : a < leading) :
    ∀ᶠ n : ℕ in atTop, ∀ {I : Type} (S : Finset I), S.card = n →
      ∃ F ⊆ S.powerset, defect S F = excess S F ∧ 0 < excess S F ∧
        ∀ R ⊆ S, a * Real.sqrt n * excess S F < (distance F R.powerset : ℝ) := by
  filter_upwards [enough (sub_pos.mpr ha) 2,eventually_ge_atTop 2] with n hn hc I S he
  subst n
  obtain ⟨hd,hp,he⟩ := majority_shape hc
  refine ⟨_,majority_in S,hd,hp,fun R hr => ?_⟩
  refine lt_of_lt_of_le ?_ (scaled_lower hc he (majority_distance hc hr))
  exact mul_lt_mul_of_pos_right (by linarith only [hn]) (Nat.cast_pos.mpr hp)

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
