import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderStrict

/-!
# A nearly saturated path has just one possible exceptional step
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

def inc (H : ℕ) (s t : ℤ) (i : ℕ) := ramp H s t (i+1) - ramp H s t i

theorem clipped {s z : ℤ} {i k : ℕ} (hH : 0 < H) (hi : i < k)
    (ht : (k:ℤ)*H < |z-s|+H) :
    1 ≤ |inc H s z i| ∧ (|inc H s z i| = H ∨ (i+1 = k ∧ |z-s| < (k:ℤ)*H)) := by
  have hh : (i:ℤ)*H + H ≤ (k:ℤ)*H := by
    exact_mod_cast (show i*H+H ≤ k*H by simpa [add_mul] using Nat.mul_le_mul_right H hi)
  have he : i+1 = k ∨ (i:ℤ)*H + 2*H ≤ (k:ℤ)*H := by
    by_cases h : i+1 = k
    · exact .inl h
    right
    have := Nat.mul_le_mul_right H (show i+2 ≤ k by omega)
    rw [add_mul] at this
    exact_mod_cast this
  have h₀ : (0:ℤ) ≤ (i:ℤ)*H := by positivity
  unfold inc ramp
  push_cast
  rw [add_mul,one_mul]
  rw [abs_eq_max_neg] at ht
  simp only [abs_eq_max_neg]
  omega

structure Ends (v : G.Values H) : Prop where
  positive : 0 < H
  short : |v.snd-v.shared| = ((G.b-G.l:ℕ):ℤ)*H
  long : (G.x:ℤ)*H < |v.fst-v.shared|+H
  tail : (G.l:ℤ)*H < |v.shared|+H
  choice : |v.fst-v.shared| = (G.x:ℤ)*H ∨ |v.shared| = (G.l:ℤ)*H

theorem Ends.left (h : Ends v) (i : ℕ) (hi : i < G.x) :
    1 ≤ |inc H v.shared v.fst i| ∧
    (|inc H v.shared v.fst i| = H ∨ (i+1 = G.x ∧ |v.fst-v.shared| < (G.x:ℤ)*H)) :=
  clipped h.positive hi h.long

theorem Ends.right (h : Ends v) (i : ℕ) (hi : i < G.b-G.l) :
    |inc H v.shared v.snd i| = H := by
  have ht := h.positive
  exact (clipped (s := v.shared) (z := v.snd) ht hi (by rw [h.short]; omega)).2.resolve_right
    (fun h' => h'.2.ne h.short)

theorem Ends.shared (h : Ends v) (i : ℕ) (hi : i < G.l) :
    1 ≤ |inc H 0 v.shared i| ∧
    (|inc H 0 v.shared i| = H ∨ (i+1 = G.l ∧ |v.shared| < (G.l:ℤ)*H)) := by
  simpa only [sub_zero] using
    (clipped (s := 0) (z := v.shared) h.positive hi (by rw [sub_zero]; exact h.tail))

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
