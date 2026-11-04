import MettapediaFourColor.FanHoleGeometry

/-!
# Exact parity transport through a native fan filling

Four erased darts project to the root; one projects to each adjacent rim
vertex. Merging the hub contributes its original degree at the root.
Thus a pentagonal filling flips the root and its two rim neighbours,
whereas a hexagonal filling flips just the two rim neighbours.
-/

namespace FourColor.FanHoleStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open EulerianSphere EulerianDartGeometry
open scoped BigOperators

noncomputable section

variable {n : ℕ} [NeZero n]

def SixPositions (m : ℕ) [NeZero m] : Prop :=
  erasedPositions (n := m) = {(0,0),(0,1),(0,-1),(1,0),(1,1),(1,-1)}

private theorem fivePositions : SixPositions 5 := by
  unfold SixPositions
  decide +kernel
private theorem sixPositions : SixPositions 6 := by
  unfold SixPositions
  decide +kernel

theorem erased_positions (allowed : n = 5 ∨ n = 6) : SixPositions n := by
  rcases allowed with rfl | rfl
  · exact fivePositions
  · exact sixPositions

theorem erased_weight (allowed : n = 5 ∨ n = 6) (w : Fin n → ℕ) :
    (∑ p ∈ erasedPositions, w (sourceIndex p)) = 4*w 0 + w 1 + w (-1) := by
  rw [erased_positions allowed]
  rcases allowed with rfl | rfl
  · have last : (-1 : Fin 5) = 4 := rfl
    simp [last,sourceIndex]
    omega
  · have last : (-1 : Fin 6) = 5 := rfl
    simp [last,sourceIndex]
    omega

attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
  (boundary : Function.Injective (neighbour (n := n) R d))

include geometry arity allowed boundary

theorem erased_degree (v : V) :
    ((removed (n := n) R d).filter fun x => label (n := n) R d (R.vertOf x) = v).card =
      4 * (if neighbour (n := n) R d 0 = v then 1 else 0) +
      (if neighbour (n := n) R d 1 = v then 1 else 0) +
      (if neighbour (n := n) R d (-1) = v then 1 else 0) := by
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,removed]
  rw [Finset.sum_image (fun a _ b _ h =>
    chart_injective R d geometry arity allowed boundary h)]
  simp only [chart_projected_source R d geometry arity allowed]
  exact erased_weight allowed (fun i => if neighbour R d i = v then 1 else 0)

omit geometry arity allowed boundary in
theorem label_preimage (u : V) (v : FillVertex R d) :
    label (n := n) R d u = v.val ↔
      u = v.val ∨ (u = R.vertOf d ∧ neighbour (n := n) R d 0 = v.val) := by
  by_cases hub : u = R.vertOf d
  · subst u
    simp [label_hub,v.property.symm]
  · rw [label_retained R d (⟨u,hub⟩ : FillVertex R d)]
    simp [hub]

theorem whole_fibre (v : FillVertex R d) :
    (Finset.univ.filter fun x : R.D => label (n := n) R d (R.vertOf x) = v.val).card =
      degree R v.val + if neighbour (n := n) R d 0 = v.val then n else 0 := by
  have sets : (Finset.univ.filter fun x : R.D => label (n := n) R d (R.vertOf x) = v.val) =
      R.dartsAt v.val ∪
        if neighbour (n := n) R d 0 = v.val then R.dartsAt (R.vertOf d) else ∅ := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,
      RotationSystem.dartsAt,label_preimage]
    split_ifs <;> simp_all
  have disjoint : Disjoint (R.dartsAt v.val) (R.dartsAt (R.vertOf d)) := by
    apply Finset.disjoint_left.mpr
    intro x left right
    have first := (Finset.mem_filter.mp left).2
    have second := (Finset.mem_filter.mp right).2
    exact v.property (first.symm.trans second)
  rw [sets]
  split_ifs
  · rw [Finset.card_union_of_disjoint disjoint]
    change degree R v.val + degree R (R.vertOf d) = _
    rw [arity]
  · simp [degree]

/-- Exact integer-free degree balance; subtraction never hides a negative count. -/
theorem degree_balance (v : FillVertex R d) :
    degree (filled R d geometry arity allowed boundary) v +
      4 * (if neighbour (n := n) R d 0 = v.val then 1 else 0) +
      (if neighbour (n := n) R d 1 = v.val then 1 else 0) +
      (if neighbour (n := n) R d (-1) = v.val then 1 else 0) =
    degree R v.val + if neighbour (n := n) R d 0 = v.val then n else 0 := by
  have eq := filled_degree_balance R d geometry arity allowed boundary v
  rw [erased_degree R d geometry arity allowed boundary,
    whole_fibre R d geometry arity allowed boundary] at eq
  omega

/-- The exact joint parity contribution of this chosen hole and root. -/
def parityContribution (v : V) : ℕ :=
  (if neighbour (n := n) R d 1 = v then 1 else 0) +
  (if neighbour (n := n) R d (-1) = v then 1 else 0) +
  (if neighbour (n := n) R d 0 = v then n % 2 else 0)

theorem degree_parity (v : FillVertex R d) :
    degree (filled R d geometry arity allowed boundary) v % 2 =
      (degree R v.val + parityContribution (n := n) R d v.val) % 2 := by
  have balance := degree_balance R d geometry arity allowed boundary v
  unfold parityContribution
  split_ifs at balance ⊢ <;> omega

end
end FourColor.FanHoleStar
