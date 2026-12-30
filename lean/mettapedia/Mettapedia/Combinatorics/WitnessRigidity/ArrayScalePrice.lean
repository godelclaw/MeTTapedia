import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleGroups

/-!
# Cost of all grids, internal pair covers and the empty row
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


def total (p l b : ℕ) (X x : ℝ) :=
  p*l * (side b (X/p) x)^2 + p*((chunks p x).choose 2) + 1

def price (p l : ℕ) (X : ℝ) := (l:ℝ)*X^2/p + 9/p

def upper (p l b : ℕ) (X x : ℝ) :=
  (p:ℝ)*l*((side b (X/p) x : ℝ)/x)^2 +
    p*((chunks p x : ℝ)/x)^2 + (1/x)^2

theorem overestimate (p l b : ℕ) (X x : ℝ) :
    (total p l b X x:ℝ)/x^2 ≤ upper p l b X x := by
  have hh : total p l b X x ≤ p*l * (side b (X/p) x)^2 + p*(chunks p x)^2 + 1 :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.choose_le_pow _ _)) _) _
  have he := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hh) (sq_nonneg x)
  refine he.trans_eq ?_
  unfold upper
  push_cast
  ring

theorem price_rate (b l : ℕ) (hp : 0 < p) (hX : 0 < X) :
    Tendsto (upper p l b X) atTop (𝓝 (price p l X)) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h₁ := (tendsto_const_nhds (x := (p:ℝ)*l)).mul
    ((side_rate b (show 0 < X/p by positivity)).pow 2)
  have h₂ := (tendsto_const_nhds (x := (p:ℝ))).mul
    ((side_rate 1 (show 0 < 3/(p:ℝ) by positivity)).pow 2)
  have h₃ : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (h₁.add h₂).add (h₃.pow 2)
  have he : price p l X =
      p*(l:ℝ)*(X/p)^2 + p*(3/(p:ℝ))^2 + (0:ℝ)^2 := by
    unfold price
    field_simp
    ring
  rw [he]
  exact h

theorem affordable (b : ℕ) (hp : 0 < p) (hX : 0 < X) (hc : price p l X < C) :
    ∀ᶠ x in atTop, (total p l b X x:ℝ)/x^2 < C := by
  filter_upwards [(price_rate b l hp hX).eventually (gt_mem_nhds hc)] with x hx
  exact (overestimate ..).trans_lt hx

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
