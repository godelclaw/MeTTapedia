import MettapediaFourColor.LocalPortTileService

/-!
# At most one high neighbour at the lowest score

A five which pays no fee must have a six beside it. Each six
offers two places. In the tight case every place must be used
on a distinct unpaid five.
-/
namespace FourColor.Augment.Local.Port.Wheel.Tile
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
set_option maxSynthPendingDepth 10

variable {n : ℕ} {p t w : Index n → ℕ}

def sixPlace (p : Index n → ℕ) (i : Index n) : ℕ := if p i = 6 then 1 else 0
def hot (p : Index n → ℕ) (i : Index n) : ℕ := if 7 ≤ p i then 1 else 0

def help (p w : Index n → ℕ) (i : Index n) : ℕ :=
  c p i + sixPlace p (i-1) + sixPlace p (i+1) + w i

variable (b : Cover p t w)
include b

theorem helped (i : Index n) : 1 ≤ help p w i := by
  by_cases f : p i = 5
  · have s := b.all i
    have d := b.pays i
    have cost := b.high i f
    have lo := b.low (i-1)
    have hi := b.low (i+1)
    unfold help sixPlace
    unfold mult at s
    simp only [c] at s
    unfold c
    split_ifs at * <;> omega
  simp [help,c,f]
  omega

theorem places_count :
    (∑ i, help p w i) + 2 * (∑ i, hot p i) = 3 * (∑ i, c p i) + ∑ i, w i := by
  have two : (∑ i, (sixPlace p i + hot p i)) = ∑ i, c p i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have := b.low i
    unfold c sixPlace hot
    split_ifs <;> omega
  have forward : (∑ i, sixPlace p (i+1)) = ∑ i, sixPlace p i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) (sixPlace p)
  rw [Finset.sum_add_distrib] at two
  simp only [help,Finset.sum_add_distrib,shift,forward]
  omega

theorem heat :
    n + 5 + 2 * (∑ i, hot p i) ≤ 3 * (∑ i, c p i) + ∑ i, w i := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => helped b i
  rw [← places_count b]
  simpa [Index] using Nat.add_le_add_right h (2 * ∑ i, hot p i)

theorem exact_help (tight : 3 * (∑ i, c p i) + (∑ i, w i) ≤ n + 5 + 2 * (∑ i, hot p i))
    (i : Index n) : help p w i = 1 := by
  have eq := places_count b
  have h (j : Index n) : 1 ≤ help p w j := helped b j
  by_contra ne
  have strict : (∑ _j : Index n, 1) < ∑ j, help p w j :=
    Finset.sum_lt_sum (fun j _ => h j) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (h i) (Ne.symm ne)⟩
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
    show Fintype.card (Index n) = n + 5 from Fintype.card_fin _] at strict
  omega

theorem sole_high (high : 7 ≤ p 0) (large : 7 ≤ n + 5)
    (cheap : 2 * (∑ i, c p i) + (∑ i, w i) ≤ 7) :
    (∑ i, hot p i) = 1 ∧ ∀ i, i ≠ 0 → p i = 5 ∨ p i = 6 := by
  have limit := heat b
  have pos : hot p 0 = 1 := ite_eq_left high
  have h : hot p 0 ≤ ∑ i, hot p i := Finset.single_le_sum (f := hot p)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  refine ⟨by omega,?_⟩
  intro i ne
  have l : hot p i + hot p 0 ≤ ∑ j, hot p j := by
    rw [← Finset.sum_pair (f := hot p) ne]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have := b.low i
  by_cases e : 7 ≤ p i
  · have eq : hot p i = 1 := ite_eq_left e
    omega
  omega

end
end FourColor.Augment.Local.Port.Wheel.Tile
