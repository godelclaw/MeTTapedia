import Mettapedia.Combinatorics.WitnessRigidity.PathRepairStock

/-!
# Inventory bounds and feasibility for the whole integer box
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
open JointTest LayerTransport DiagonalRepair ObservationLaw
variable {n m k b h : ℕ} {u v : DiagonalRepair.State n} {x y : Clock}


def supply (k : ℕ) (a : Bool) (w : World n) : ℤ :=
  if w.1 = 0 then k else if w.2.1 = a then full k w.1.val else 0

theorem source_size (k : ℕ) (a : Bool) (w : World n) :
    (↑(entries n*k):ℝ)*source n a w = (supply k a w:ℝ) := by
  obtain ⟨l,c,t⟩ := w
  rw [Nat.cast_mul]
  by_cases hl : l = 0
  · subst l
    rw [low_source,mul_right_comm,clear]
    simp [supply]
  rw [top_source _ _ hl]
  by_cases hc : c = a
  · subst c
    simp only [supply,hl,↓reduceIte,full,finish]
    push_cast
    linear_combination ((k:ℝ)*2^l.val) * clear n
  simp [supply,hl,hc]

theorem Inside.stock_bounds (hx : Inside n k x) (a : Bool) (w : World n) :
    0 ≤ stock k x a w ∧ stock k x a w ≤ supply k a w := by
  have hh := hx 0 (Nat.zero_le _)
  have he := hx w.1.val (Nat.le_of_lt_succ w.1.isLt)
  have h₀ : full k 0 = (k:ℤ) := by simp [full,finish]
  unfold stock supply
  split_ifs <;> omega

theorem Inside.bounds (hx : Inside n k x) (hk : 0 < k) (a : Bool) (w : World n) :
    0 ≤ inventory k x a w ∧ inventory k x a w ≤ source n a w := by
  constructor
  · rw [← mul_le_mul_iff_right₀ (size n hk),mul_zero,exact_inventory hk]
    exact_mod_cast (hx.stock_bounds a w).1
  rw [← mul_le_mul_iff_right₀ (size n hk),exact_inventory hk,source_size]
  exact_mod_cast (hx.stock_bounds a w).2

theorem Inside.counts (hx : Inside n k x) (hk : 0 < k) (a : Bool) :
    Counts (entries n*k) (inventory (n := n) k x a) := by
  intro w
  refine ⟨(stock k x a w).toNat,?_⟩
  rw [exact_inventory hk,← Int.cast_natCast,Int.toNat_of_nonneg (hx.stock_bounds a w).1]

theorem Inside.valid (hx : Inside n k x) (hk : 0 < k) : Feasible k (realize n k x) :=
  ⟨hx.bounds hk _,hx.bounds hk _,hx.counts hk _,hx.counts hk _,
    (two_shifts.mpr (shifts n k x)).1,(two_shifts.mpr (shifts n k x)).2⟩

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
