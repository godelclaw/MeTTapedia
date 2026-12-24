import MettapediaFourColor.LocalPortFanFrame

/-!
# An almost exact tiling of a long rim

A non-five covers itself and both its neighbours. A marked edge
covers its endpoints, both fives. Each such edge costs one unit
at each end. With at most 2m + 1 units available, a rim of length
at least 3m − 1 needs exactly m tiles. At most one position is
covered twice. A double cover needs m triples.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Tile
variable {n : ℕ} {p t w : Index n → ℕ}

def c (p : Index n → ℕ) (i : Index n) : ℕ := if p i = 5 then 0 else 1

def mult (p t : Index n → ℕ) (i : Index n) : ℕ :=
  c p (i-1) + c p i + c p (i+1) + t (i-1) + t i

def left (t w : Index n → ℕ) (i : Index n) : ℕ := w i - (t (i-1) + t i)

structure Tiling (p t w : Index n → ℕ) : Prop where
  low : ∀ i, 5 ≤ p i
  edge : ∀ i, t i ≠ 0 → p i = 5 ∧ p (i+1) = 5
  all : ∀ i, 1 ≤ mult p t i
  pays : ∀ i, t (i-1) + t i ≤ w i
  high : ∀ i, p i = 5 → (7 ≤ p (i-1) ∨ 7 ≤ p (i+1)) → 1 ≤ w i

structure Cover (p t w : Index n → ℕ) : Prop extends Tiling p t w where
  cost : 2 * (∑ i, c p i) + (∑ i, w i) ≤ 11

structure Tight (p w : Index n → ℕ) (m : ℕ) : Prop where
  long : 3 * m ≤ n + 6
  cost : 2 * (∑ i, c p i) + (∑ i, w i) ≤ 2 * m + 1

theorem shift (u : Index n → ℕ) : (∑ i, u (i-1)) = ∑ i, u i := by
  simp only [sub_eq_add_neg]
  exact Equiv.sum_comp (Equiv.addRight (-1 : Index n)) u

theorem length_sum (p t : Index n → ℕ) :
    (∑ i, mult p t i) = 3 * (∑ i, c p i) + 2 * (∑ i, t i) := by
  have h : (∑ i, c p (i+1)) = ∑ i, c p i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) (c p)
  simp only [mult,Finset.sum_add_distrib,shift,h]
  omega

variable {m : ℕ} (b : Tiling p t w) (big : Tight p w m)
include b big in
theorem cost_sum : 2 * (∑ i, c p i) + 2 * (∑ i, t i) + (∑ i, left t w i) ≤ 2 * m + 1 := by
  have h : (∑ i, (left t w i + (t (i-1) + t i))) = ∑ i, w i :=
    Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (b.pays i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,shift] at h
  have := big.cost
  omega

def excess (p t : Index n → ℕ) (i : Index n) := mult p t i - 1

include b big
theorem tight :
    (∑ i, c p i) + (∑ i, t i) = m ∧ (∑ i, left t w i) ≤ 1 ∧
    (∑ i, excess p t i) + (∑ i, t i) + (n + 5) = 3 * m := by
  have h : (∑ i, (excess p t i + 1)) = ∑ i, mult p t i :=
    Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (b.all i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
    length_sum] at h
  rw [show Fintype.card (Index n) = n + 5 from Fintype.card_fin _] at h
  have := cost_sum b big
  have := big.long
  omega

theorem unique (i j : Index n) (diff : i ≠ j) :
    mult p t i + mult p t j ≤ 3 := by
  have sub : (∑ k ∈ ({i,j} : Finset _), excess p t k) ≤ ∑ k, excess p t k :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair diff] at sub
  have := (tight b big).2.2
  have len := big.long
  unfold excess at sub this
  omega

theorem overlap (i : Index n) (twice : 2 ≤ mult p t i) :
    n + 6 = 3 * m ∧ ∀ j, t j = 0 := by
  have len := big.long
  have s := (tight b big).2.2
  have h : excess p t i ≤ ∑ k, excess p t k :=
    Finset.single_le_sum (f := excess p t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  unfold excess at h s
  refine ⟨by omega,fun j => ?_⟩
  have : t j ≤ ∑ k, t k :=
    Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  omega

end Tile
end
end FourColor.Augment.Local.Port.Wheel
