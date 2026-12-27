import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawSplit
import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawBase

/-!
# Large gaps force the two extrema into one public class
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C : Type*} {u : X → C} {v : Y → C} {e : X × Y → Prop}
variable {r s l k m : ℝ} {a : X → ℝ} {b : Y → ℝ}

theorem Tests.high (h : Tests p q u v e r s) (hp : Law p) (hq : Law q)
    (hd : Dual u v e l k a b) (hl : 0 ≤ l) (hk : 0 ≤ k) (hm : l < m)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ m) (hb : ∀ y, 0 ≤ b y ∧ b y ≤ m)
    {i : X} {j : Y} (hi : a i = m) (hj : b j = 0) :
    mean p a - mean q b ≤ l*r + k*s := by
  have hc : u i = v j := by
    by_contra hn
    linarith [hd.outer hn]
  have hmk : m ≤ k := by linarith [hd.inner hk hc]
  have he (x y) (hv : u x = v y) (hn : ¬e (x,y)) := hd.free hv hn
  have hx (x) (hn : u x ≠ v j) : a x ≤ l := by linarith [hd.outer hn]
  have hy (y) (hn : v y ≠ v j) : m-l ≤ b y := by
    have hh := hd.outer (show u i ≠ v y from fun e => hn (e.symm.trans hc))
    linarith
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmk h.inner.nonneg))
  rcases le_total m (2*l) with hs|hs
  · have hw := sub_nonneg.mpr hs
    have h₀ : 2*(m-l)+(2*l-m) = m := by ring
    have h₁ : m-l+(2*l-m) = l := by ring
    have ht := h.split hp hq (v j) (sub_nonneg.mpr hm.le) hw
      (a := a) (b := b) (h₀.symm ▸ ha) (h₀.symm ▸ hb) (h₁.symm ▸ hx) hy he
    have hf := h.full hp hq hw (middle_gap hw (m-l) a b)
      (fun x y hv hn => middle_mono _ _ (he x y hv hn))
    linarith
  · have hw := sub_nonneg.mpr hs
    have h₀ : 2*l+(m-2*l) = m := by ring
    have h₁ : l+(m-2*l) = m-l := by ring
    have ht := h.split hp hq (v j) hl hw (a := a) (b := b) (h₀.symm ▸ ha) (h₀.symm ▸ hb)
      (fun x hn => by linarith [hx x hn]) (fun y hn => by linarith [hy y hn]) he
    have hf := h.inner_band hp hq (v j) hw hx (fun y hn => by rw [h₁]; exact hy y hn) he
    linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
