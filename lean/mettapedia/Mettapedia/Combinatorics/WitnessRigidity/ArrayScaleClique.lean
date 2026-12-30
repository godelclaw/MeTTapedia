import Mettapedia.Combinatorics.WitnessRigidity.ArrayScaleReplication

/-!
# A uniform pair-cover upper bound with an explicit row rounding parameter
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane ArrayAssembly ArraySpread Real Filter Topology
open TwoFamilies (arrayMinimum pairMinimum)

variable {b r l n p d s m w u k t v : ℕ}
variable {x y z a c h C X α β ε δ : ℝ} {M N W : ℕ → ℕ}


def pairPrice (n u : ℕ) := density n (pairMinimum (Fin n) u) u

theorem packed (hp : 0 < p) (hu : 0 < u) (hh : (u:ℝ) ≤ X*w) (b : ℕ) (n : ℕ) :
    group p n ≤ side b (X/p) (ratio n u)*w := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hx : 0 ≤ ratio n u := by unfold ratio; positivity
  have hg := side_ge b (X/p) (ratio n u)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp'] at hg
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul,div_le_iff₀ hp']
  linarith [mul_le_mul_of_nonneg_left hh hx,
    mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (w:ℝ)),ratio_eq n hu]

theorem pair_bound (ha : Available p l b 0) (hp : 0 < p) (hu : 2 ≤ u)
    (hx : (p:ℝ) < ratio n u) (hw : (u:ℝ) ≤ X*(u/b:ℕ)) :
    pairMinimum (Fin n) u ≤ total p l b X (ratio n u) := by
  obtain ⟨G,J,hG,hJ,hg,hj,⟨H⟩⟩ := ha
  have he := finite_pairs (v := n) H (by rw [hg]; exact group_ge hp n)
    (chunks_large hp hx) (slots hp hu)
    (good b (X/p) (ratio n u)) (packed hp (by omega) hw b n) (Nat.mul_div_le u b)
  rw [hg,hj] at he
  exact he.trans (Nat.le_succ _)

theorem eventual_pair (hb : 2 ≤ b) (hX : 0 < X) (hc : 0 < C)
    (h : X^2 < C*twice b 0) :
    ∃ B : ℝ, ∀ n u : ℕ, 2 ≤ u → B < ratio n u → (u:ℝ) ≤ X*(u/b:ℕ) →
      pairPrice n u < C := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (cheap hc h)
  obtain ⟨p,l,hp,hl,he,hH⟩ := supply hb 0 k
  obtain ⟨D,hD⟩ := eventually_atTop.1 (affordable b hp hX (hk _ hl.le _ hp he))
  refine ⟨max D p,fun n u hu hx hw => ?_⟩
  obtain ⟨hd,hp'⟩ := max_lt_iff.mp hx
  exact (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (pair_bound hH hp hu hp' hw)) (sq_nonneg _)).trans_lt (hD _ hd.le)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayScale
