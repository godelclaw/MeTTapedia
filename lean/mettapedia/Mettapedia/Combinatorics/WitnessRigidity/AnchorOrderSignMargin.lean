import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderBalancedEdges

/-!
# A sign criterion with one-sided rounding errors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Completion

variable {H L : ℕ} {t δ : ℝ} {f : X → ℝ}

namespace Concordance

variable {u : ℤ}

theorem compare {a b d : ℝ} {j : ℕ} (ht : 1 < 2*t) (hd : 0 < d) (hd' : 2*d < 1)
    (hi : ∃ k : ℤ, a = k) (hk : ∃ k : ℤ, b = k)
    (hl : t*a + d - j ≤ b) (hu : b ≤ t*a + d)
    (hs : 0 < j → a < 0 ∨ 2*(j:ℝ) ≤ a) : 0 < a*b := by
  rcases lt_trichotomy a 0 with hn|hz|hp
  · have hm : a ≤ -1 := by
      obtain ⟨k,rfl⟩ := hi
      have : k < 0 := by exact_mod_cast hn
      exact_mod_cast (show k ≤ -1 by omega)
    apply mul_pos_of_neg_of_neg hn
    linarith [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ t)]
  · have hj : j = 0 := by
      by_contra! h
      have hh := hs (by omega)
      have : (0:ℝ) < j := by positivity
      rcases hh with hh|hh <;> linarith
    obtain ⟨k,rfl⟩ := hk
    rw [hj,Nat.cast_zero] at hl
    have hh : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by simp [hz] at hl; linarith)
    have : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [hz,mul_zero] at hu
    linarith
  apply mul_pos hp
  have he : 2*(j:ℝ) ≤ a := by
    by_cases h : 0 < j
    · exact (hs h).resolve_left hp.not_gt
    simp [show j = 0 by omega,hp.le]
  linarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ t),
    mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α := ℝ) j)]

theorem estimate {S : Finset (X × X)} (h : Ready R c p H L t δ f) (hs : Closed S) (u : ℤ) :
    let a := total S (fill R c u)
    let b := total S (close R c p u t δ f)
    t*a + S.card*δ - added R S ≤ b ∧ b ≤ t*a + S.card*δ := by
  have h₁ := sum_le_sum (s := S) (fun e he =>
    (interval (u := u) h e.1 e.2 (hs.moves e he)).1)
  have h₂ := sum_le_sum (s := S) (fun e he =>
    (interval (u := u) h e.1 e.2 (hs.moves e he)).2)
  have he : (∑ e ∈ S, if R e.1 e.2 then (0:ℝ) else 1) = added R S := by
    have hh := sum_filter (fun e : X × X => ¬ R e.1 e.2) (fun _ => (1:ℝ)) (s := S)
    simpa only [ite_not,sum_const,nsmul_eq_mul,mul_one,added] using hh.symm
  rw [sum_sub_distrib,he,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← total,hs.adjusted] at h₁
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← total,← total,hs.adjusted] at h₂
  exact ⟨h₁,h₂⟩

end Concordance

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
