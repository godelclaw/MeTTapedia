import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderBarrier

/-!
# A line of slope between zero and one with unit total gain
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

structure Line (L u w V Z a b : ℕ) (t δ : ℝ) : Prop where
  multiplier : 0 ≤ t
  step : 0 < δ
  length : (L:ℝ)*δ = 1
  left : -(V:ℝ) = t*(-(u:ℝ))+(a:ℝ)*δ
  right : (Z:ℝ) = t*w+(b:ℝ)*δ
  lower : δ ≤ t
  upper : t+δ ≤ 1
  grid : ∃ k : ℕ, t = (k:ℝ)*δ

variable {u w V Z : ℕ}

theorem line (ha : 0 < a) (hb : 0 < b)
    (hV : V < u) (hz : 0 < Z) (hZ : Z ≤ w) (h : u*Z = w*V+1)
    (hl : L = a*w+b*u) :
    ∃ t δ : ℝ, Line L u w V Z a b t δ := by
  let k := a*Z+b*V
  have hk : 1 ≤ k := by unfold k; exact Nat.add_pos_left (Nat.mul_pos ha hz) _
  have ht : k+1 ≤ L := by
    exact (show k < L from hl.symm ▸ Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hZ)
      (Nat.mul_lt_mul_of_pos_left hV hb))
  let δ := (L:ℝ)⁻¹
  have hL : 0 < L := by omega
  have hd : 0 < δ := by unfold δ; positivity
  have he : (L:ℝ)*δ = 1 := mul_inv_cancel₀ (by positivity)
  have he' : (a*w+b*u:ℕ)*δ = (1:ℝ) := by rwa [← hl]
  have hs : (u:ℝ)*Z = w*(V:ℝ)+1 := by exact_mod_cast h
  push_cast at he'
  refine ⟨k*δ,δ,⟨by positivity,hd,he,?_,?_,?_,?_,k,rfl⟩⟩
  · unfold k
    push_cast
    linarith [congrArg (fun x : ℝ => x*a*δ) hs,congrArg (fun x : ℝ => x*V) he']
  · unfold k
    push_cast
    linarith [congrArg (fun x : ℝ => x*b*δ) hs,congrArg (fun x : ℝ => x*Z) he']
  · exact le_mul_of_one_le_left hd.le (by exact_mod_cast hk)
  linarith [mul_le_mul_of_nonneg_right (show (k:ℝ)+1 ≤ L by exact_mod_cast ht) hd.le]

theorem height (hH : 0 < H) (h : t+δ ≤ 1) (hd : 0 ≤ δ) : t*H + δ ≤ H := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg H : (0:ℝ) ≤ H),
    mul_le_mul_of_nonneg_right hh hd]

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
