import Mettapedia.Combinatorics.WitnessRigidity.TreeBiasCone

/-!
# Weighted estimates for the two kinds of comparison
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TreeBias
open Finset DynamicCover Profile ColourBias ColourBias.Net
open scoped Classical

variable {V : Type*} {n k : ℕ}

noncomputable def fee (G : Net V) (q : V → V → ℝ) (u v : V) :=
  ∑ w ∈ children G u v, q v w

structure Contract (G : Net V) (q : V → V → ℝ) (γ : ℝ) : Prop where
  pos : 0 ≤ γ
  base : ∀ u v, u ∈ G.adj v → 1 ≤ q u v
  pay : ∀ u v, u ∈ G.adj v →
    fee G q u v ≤ γ * q u v ∨
      ∃ w, children G u v = {w} ∧ fee G q v w ≤ 3 * (γ * q u v)

variable {P : Family V} {G H : Net V} {u v w z : V}
variable {q : V → V → ℝ} {γ : ℝ}

theorem Contract.nonneg (h : Contract G q γ) (e : u ∈ G.adj v) : 0 ≤ q u v :=
  zero_le_one.trans (h.base u v e)

theorem Contract.fee_nonneg (h : Contract G q γ) (u v : V) : 0 ≤ fee G q u v :=
  sum_nonneg fun _ hw => h.nonneg (G.rev (mem_erase.mp hw).2)

theorem monotone {x : Colour → ℝ} {a b : ℝ} (h : Bias a x)
    (pos : ∀ i, 0 ≤ x i) (le : a ≤ b) : Bias b x :=
  fun i j => (h i j).weaken (pos i) (pos j) le

variable [Fintype V]

def Estimate (G : Net V) (q : V → V → ℝ) (γ : ℝ) (k : ℕ) :=
  ∀ {H : Net V} {P : Family V} {u v}, Cavity G H P (2*k) u v →
    Bias (γ^k * q u v) (avoid (H.good P) v)

theorem Estimate.pin_bound (ih : Estimate G q γ k)
    (cost : Contract G q γ) (g : Clear G (2*k+1))
    (h : Cavity G H P (2*k+1) u v) :
    Bias (γ^k * fee G q u v) (pin (H.good P) v) := by
  have pos := pow_nonneg cost.pos k
  have root := Net.root (w := fun w => γ^k * q v w) h.free
    (fun _ hw => mul_nonneg pos (cost.nonneg (G.rev (h.sub v hw))))
    (fun _ hw x => ih (h.side g hw x))
  rw [← mul_sum] at root
  exact monotone root (pin_pos _ _) (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg h.forward
      fun _ hw _ => cost.nonneg (G.rev (mem_erase.mp hw).2)) pos)

end Mettapedia.Combinatorics.WitnessRigidity.TreeBias
