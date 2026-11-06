import MettapediaFourColor.FanHoleBatchParity

/-!
# Repair capacity and geometric packing

Every odd vertex retained by a cancelling programme must receive a positive
parity contribution. Summing those requirements gives a lower bound on the
number of holes. A family of actual clique blocks gives an independent upper
bound. Their incompatibility excludes every programme of the stated kind,
without searching over colourings, paths or individual root choices.
-/
namespace FourColor.FanRepairCapacity
open Mettapedia.GraphTheory.FourColor EulerianSphere FanHoleSite FanHoleBatch
open GoertzelV24FaceDualConnectedness
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem demand_le_supply {V I : Type*} [Fintype I]
    (defects : Finset V) (cost : I → V → ℕ)
    (paid : ∀ v ∈ defects, 1 ≤ ∑ i, cost i v)
    (unit : ∀ i, ∑ v ∈ defects, cost i v ≤ 1) :
    defects.card ≤ Fintype.card I := by
  calc
    defects.card = ∑ _v ∈ defects, (1 : ℕ) := by simp
    _ ≤ ∑ v ∈ defects, ∑ i, cost i v := Finset.sum_le_sum paid
    _ = ∑ i, ∑ v ∈ defects, cost i v := Finset.sum_comm
    _ ≤ ∑ _i : I, (1 : ℕ) := Finset.sum_le_sum (fun i _ => unit i)
    _ = _ := by simp

/-- Count an indexed independent family against clique blocks. Each selected
centre lies in exactly `multiplicity` blocks; no block holds two centres. -/
theorem clique_packing {V I B : Type*} [Fintype I] [Fintype B]
    [DecidableEq V] (G : SimpleGraph V) (centre : I → V)
    (blocks : B → Finset V) (multiplicity : ℕ)
    (independent : Pairwise fun i j => centre i ≠ centre j ∧ ¬G.Adj (centre i) (centre j))
    (clique : ∀ b x, x ∈ blocks b → ∀ y, y ∈ blocks b → x ≠ y → G.Adj x y)
    (count : ∀ i, ∑ b : B, (if centre i ∈ blocks b then 1 else 0 : ℕ) = multiplicity) :
    multiplicity * Fintype.card I ≤ Fintype.card B := by
  classical
  have one (b : B) : ∑ i : I, (if centre i ∈ blocks b then 1 else 0 : ℕ) ≤ 1 := by
    rw [← Finset.card_filter]
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra different
    exact (independent different).2
      (clique b _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
        (independent different).1)
  calc
    multiplicity * Fintype.card I = ∑ i : I, multiplicity := by simp [Nat.mul_comm]
    _ = ∑ i : I, ∑ b : B, (if centre i ∈ blocks b then 1 else 0 : ℕ) := by
      simp_rw [count]
    _ = ∑ b : B, ∑ i : I, (if centre i ∈ blocks b then 1 else 0 : ℕ) := Finset.sum_comm
    _ ≤ ∑ _b : B, (1 : ℕ) := Finset.sum_le_sum (fun b _ => one b)
    _ = _ := by simp

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] (R : RotationSystem V E) (sites : I → Site R)

/-- The demand bound consumes the literal native cancellation equation. -/
theorem native_demand (defects : Finset V)
    (odd : ∀ v ∈ defects, degree R v % 2 = 1)
    (retained : ∀ v ∈ defects, v ∈ Kept sites)
    (unit : ∀ i, ∑ v ∈ defects, (sites i).contribution v ≤ 1)
    (cancel : Cancel sites) : defects.card ≤ Fintype.card I := by
  apply demand_le_supply defects (fun i v => (sites i).contribution v) _ unit
  intro v member
  have parity := cancel v (retained v member)
  have oddDegree := odd v member
  omega

/-- A universal obstruction for a specified native operation class, rather
than a failed search from one preselected path or colouring. -/
theorem native_obstruction {B : Type*} [Fintype B]
    (defects : Finset V) (blocks : B → Finset V) (multiplicity : ℕ)
    (independent : Independent R sites)
    (odd : ∀ v ∈ defects, degree R v % 2 = 1)
    (retained : ∀ v ∈ defects, v ∈ Kept sites)
    (unit : ∀ i, ∑ v ∈ defects, (sites i).contribution v ≤ 1)
    (clique : ∀ b x, x ∈ blocks b → ∀ y, y ∈ blocks b →
      x ≠ y → (rotationPrimalGraph R).Adj x y)
    (count : ∀ i, ∑ b : B, (if (sites i).hub ∈ blocks b then 1 else 0 : ℕ) = multiplicity)
    (gap : Fintype.card B < multiplicity * defects.card) : ¬Cancel sites := by
  intro cancel
  have demand := native_demand R sites defects odd retained unit cancel
  have packing := clique_packing (rotationPrimalGraph R) (fun i => (sites i).hub)
    blocks multiplicity independent clique count
  have contradiction := Nat.mul_le_mul_left multiplicity demand
  omega

end
end FourColor.FanRepairCapacity
