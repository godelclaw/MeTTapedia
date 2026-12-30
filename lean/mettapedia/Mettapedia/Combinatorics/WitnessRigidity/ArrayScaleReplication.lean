import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleSupply

/-!
# Simultaneous strict margins on row price and logarithmic capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


def gain (p l r : ℕ) (X ε : ℝ) :=
  ((r:ℝ)*l)*(1-ε)*(X/p)

theorem eventually_linear (a : ℝ) (hx : 0 < x) :
    ∀ᶠ l : ℕ in atTop, a < l*x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (a/x)] with l hl
  exact (div_lt_iff₀ hx).mp hl

theorem cheap (hc : 0 < C) (h : X^2 < C*d) :
    ∀ᶠ l : ℕ in atTop, ∀ p : ℕ, 0 < p → p = d*l+1 → price p l X < C := by
  filter_upwards [eventually_linear 9 (sub_pos.mpr h)] with l hl
  intro p hp he
  have he' : (p:ℝ) = d*(l:ℝ)+1 := by exact_mod_cast he
  rw [price,← add_div,div_lt_iff₀ (by positivity : 0 < (p:ℝ)),he']
  linarith

theorem productive (h : α*d < r*(1-ε)*X) :
    ∀ᶠ l : ℕ in atTop, ∀ p : ℕ, 0 < p → p = d*l+1 → α < gain p l r X ε := by
  filter_upwards [eventually_linear α (sub_pos.mpr h)] with l hl
  intro p hp he
  have he' : (p:ℝ) = d*(l:ℝ)+1 := by exact_mod_cast he
  rw [gain,← mul_div_assoc,lt_div_iff₀ (by positivity : 0 < (p:ℝ)),he']
  linarith

theorem replication (hb : 2 ≤ b) (hc : 0 < C) (h : X^2 < C*twice b r)
    (hy : α*twice b r < r*(1-ε)*X) :
    ∃ p l, 0 < p ∧ Available p l b r ∧ price p l X < C ∧ α < gain p l r X ε := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((cheap hc h).and (productive hy))
  obtain ⟨p,l,hp,hl,he,hH⟩ := supply hb r k
  exact ⟨p,l,hp,hH,(hk _ hl.le).1 p hp he,(hk _ hl.le).2 p hp he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
