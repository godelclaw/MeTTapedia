import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderBalancedCase

/-!
# A sharp upper horizon for odd alphabets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Arithmetic

open Completion

variable {H L t l z x y u w : ℕ}

theorem pair_bound (h : x+y ≤ 2*t) : x*y < t*t ∨ x = t ∧ y = t := by
  by_cases hh : x*y < t*t
  · exact .inl hh
  have hw : (t:ℤ)*t ≤ (x:ℤ)*y := by exact_mod_cast le_of_not_gt hh
  have hl : ((x:ℤ)+y)^2 ≤ (2*t:ℤ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) 2
  have he : (x:ℤ) = y := by nlinarith [sq_nonneg ((x:ℤ)-y)]
  have he' : x = y := by exact_mod_cast he
  subst y
  have : x = t := by nlinarith
  exact .inr ⟨this,this⟩

theorem ordered (ht : 2 ≤ t) (hh : 2 ≤ H) (h : Shape (2*t-1) H l x y u w) (hxy : y ≤ x) :
    span l x y u w + defect t H ≤ 2*t*t*H := by
  have hr := h.room
  rcases pair_bound (show x+(l+y) ≤ 2*t by omega) with hl|⟨he,hb⟩
  · have hs := Nat.mul_le_mul_right H (show x*(l+y)+1 ≤ t*t from hl)
    linarith [le_height ht hh,h.product hxy]
  subst x
  exact balanced_bound ht hh hb h

theorem odd_bound (ht : 2 ≤ t) (hh : 2 ≤ H) (h : Shape (2*t-1) H l x y u w) :
    span l x y u w ≤ horizonOdd t H := by
  have he : span l x y u w + defect t H ≤ 2*t*t*H := by
    rcases le_total y x with h'|h'
    · exact ordered ht hh h h'
    rw [span_swap]
    exact ordered ht hh h.swap h'
  unfold horizonOdd
  omega

theorem long_enough (ht : 2 ≤ t) (hh : 2 ≤ H) : 4*t < horizonOdd t H := by
  have ha : 4 ≤ t*H := Nat.mul_le_mul ht hh
  have he : 8*t ≤ 2*t*t*H := by linarith [Nat.mul_le_mul_left t ha]
  have := le_size t H
  unfold horizonOdd
  omega

theorem odd_sufficient (ht : 2 ≤ t) (hh : 2 ≤ H) :
    Sufficient (2*t-1) H (horizonOdd t H) := by
  intro X _ R T c p hx hr hc hp hi
  refine adequate hc hp hi hr ?_ ?_
  · rw [hx]
    have := long_enough ht hh
    omega
  rw [hx]
  exact fun _ _ _ _ _ h => odd_bound ht hh h

theorem odd_gap (ht : 2 ≤ t) (hh : 2 ≤ H) :
    horizonOdd t H < cutoff (2*t-1) H := by
  have hg := defect_pos (by omega : 0 < t) H
  have hl := long_enough ht hh
  rw [cutoff,Nat.sub_add_cancel (by omega : 1 ≤ 2*t),show (2*t)^2/2 = 2*t*t by ring_nf; omega]
  unfold horizonOdd at *
  omega

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
