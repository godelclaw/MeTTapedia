import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderReversal

/-!
# Choosing the orientation with multiplier strictly above one half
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

variable {G : Paths} {u w V Z : ℕ} {v q : G.Values H}

theorem Line.off_middle (h : Line L u w V Z a b t δ) (ha : 0 < a) (hm : 2*a < L) :
    1 ≤ 2*t-δ ∨ 1 ≤ 2*(1-t)-δ := by
  obtain ⟨k,hk⟩ := h.grid
  have hd := h.step
  have hn : 2*k ≠ L := by
    intro he
    have hh : 2*t = 1 := by
      rw [hk,← mul_assoc,show 2*(k:ℝ) = L by exact_mod_cast he,h.length]
    have hh' : 2*(a:ℝ)*δ < 1 := by
      rw [← h.length]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) hd
    have hh'' : 0 < (a:ℝ)*δ := by positivity
    have hp : (2:ℝ)*V < u := by linarith [h.left,congrArg (fun x : ℝ => x*u) hh]
    have hq : (u:ℝ) < 2*V+1 := by linarith [h.left,congrArg (fun x : ℝ => x*u) hh]
    have h₁ : 2*V < u := by exact_mod_cast hp
    have h₂ : u < 2*V+1 := by exact_mod_cast hq
    omega
  by_cases hh : L < 2*k
  · have hl : (L:ℝ)+1 ≤ 2*k := by exact_mod_cast hh
    have ht : 1 ≤ 2*t-δ := by
      linarith [mul_le_mul_of_nonneg_right hl hd.le,h.length]
    exact Or.inl ht
  have hl : 2*(k:ℝ)+1 ≤ L := by exact_mod_cast (show 2*k+1 ≤ L by omega)
  right
  linarith [mul_le_mul_of_nonneg_right hl hd.le,h.length]

theorem rev_integral (h : integral R c H) : integral R (reverse c) H := by
  intro i j hg
  obtain ⟨⟨z,hz⟩,hh⟩ := h i j hg
  exact ⟨⟨-z,by simp [reverse,hz]⟩,by simpa only [reverse,abs_neg] using hh⟩

theorem Exact.reverse (h : Exact R c p t δ f) :
    Exact R (Completion.reverse c) (remainder p c) (1-t) δ f := by
  intro i j hg hn
  have hh := h i j hg hn
  unfold adjust at hh
  unfold adjust Completion.reverse remainder
  linarith

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
