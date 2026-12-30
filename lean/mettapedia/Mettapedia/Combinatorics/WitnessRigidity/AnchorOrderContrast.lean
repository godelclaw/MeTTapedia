import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderClique

/-!
# Two simultaneous rate gaps from one short covering bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {G : X → X → Prop} {t : ℕ}

variable [Fintype X] [Nonempty X]

theorem Penalty.separation {p : X → X → ℝ} {a r s u v : ℝ} {k : ℕ}
    (h : Penalty c G t) (ht : 2*Fintype.card X+1 ≤ t)
    (hc : Normal c) (hk : 0 < k) (hh : ∀ S : Finset X, Clique G S → S.card ≤ k)
    (hr : Rate (cost (full X) p) r) (hs : Envelope (alpha (full X) p) s)
    (hu : Rate (cost (full X) c) u) (hv : Envelope (alpha (full X) c) v)
    (ha : 0 ≤ a) (gap : a * r * (2*k) < Fintype.card X) :
    a * r < u ∧ a * v < s := by
  have he := h.twice ht hc hk hh hv
  have hl := product_rate hr hs
  have hg := product_rate hu hv
  constructor
  · have hh := hg.trans (mul_le_mul_of_nonneg_left he (zero_le_one.trans hu.1))
    exact lt_of_mul_lt_mul_right (gap.trans_le hh) (by positivity)
  have ht := (mul_le_mul_of_nonneg_left he ha)
  have hz : r * (a*v) < r * s := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hr.1)) ?_
    rw [← mul_assoc,mul_comm r a]
    exact gap.trans_le hl
  exact lt_of_mul_lt_mul_left hz (zero_le_one.trans hr.1)
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
