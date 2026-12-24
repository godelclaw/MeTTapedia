import MettapediaFourColor.LocalPortTileSeven
import MettapediaFourColor.LocalPortTileRim

/-!
# Equality at a hub touching two high neighbours

At score eight the two-neighbour case uses all the help available.
A six contributes to the rows on either side. Both must be unpaid
fives, so neither can touch another high vertex. This determines
the seven slots up to rotation.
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

theorem separated_heat (b : Cover p t w) (two : (∑ i, hot p i) = 2)
    (free : (∑ i, w i) = 0) : n + 5 + 6 ≤ 3 * (∑ i, c p i) := by
  have bound (i : Index n) : 1 + hot p i ≤ help p w i := by
    by_cases h : 7 ≤ p i
    · have low (j : Index n) (link : i = j-1 ∨ i = j+1) : 6 ≤ p j := by
        have zero : w j ≤ ∑ k, w k := Finset.single_le_sum (f := w)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        have := b.low j
        by_contra small
        have pay := b.high j (by omega) (by
          rcases link with rfl|rfl
          · exact .inl h
          · exact .inr h)
        omega
      have l := low (i-1) (.inr (sub_add_cancel _ _).symm)
      have r := low (i+1) (.inl (add_sub_cancel_right _ _).symm)
      have adj : p (i-1) = 6 ∨ p (i+1) = 6 := by
        by_contra! no
        have a : hot p (i-1) = 1 := ite_eq_left (by omega)
        have u : hot p i = 1 := ite_eq_left h
        have d : hot p (i+1) = 1 := ite_eq_left (by omega)
        have ne : i-1 ≠ i := fun e => step (i-1) (e.trans (sub_add_cancel _ _).symm)
        have le : (∑ j ∈ ({i-1,i,i+1} : Finset (Index n)), hot p j) ≤ ∑ j, hot p j :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_insert (by simp [ne,different i]),Finset.sum_pair (step i),a,u,d] at le
        omega
      have eq : c p i = 1 := ite_eq_right (by omega)
      unfold help
      rw [eq,show hot p i = 1 from ite_eq_left h]
      rcases adj with a|a <;> simp only [sixPlace,a,↓reduceIte] <;> omega
    simpa only [hot,h,↓reduceIte,add_zero] using helped b i
  have le := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
    show Fintype.card (Index n) = n + 5 from Fintype.card_fin _] at le
  have := places_count b
  omega

theorem two_hot (b : Cover p t w) (large : 7 ≤ n + 5)
    (hi : 2 ≤ ∑ i, hot p i) (cheap : 2 * (∑ i, c p i) + (∑ i, w i) ≤ 8) :
    n + 5 = 7 ∧ (∑ i, hot p i) = 2 ∧ (∑ i, c p i) = 3 ∧ (∑ i, w i) = 2 := by
  have := heat b
  have option := separated_heat b
  omega

theorem central_six {p t w : Index 2 → ℕ} (b : Cover p t w)
    (hi : 2 ≤ ∑ i, hot p i) (once : ∀ i, help p w i = 1)
    (six : p 0 = 6) :
    p 1 = 5 ∧ w 1 = 0 ∧ p 2 = 5 ∧ 7 ≤ p 3 ∧ 7 ≤ p 4 ∧
    p 5 = 5 ∧ p 6 = 5 ∧ w 6 = 0 ∧ (∑ i, hot p i) = 2 := by
  have f1 : p 1 = 5 ∧ w 1 = 0 := by
    have e : c p 1 + sixPlace p 0 + sixPlace p 2 + w 1 = 1 := once 1
    simp only [c,sixPlace,six,↓reduceIte] at e
    split_ifs at e <;> omega
  have f6 : p 6 = 5 ∧ w 6 = 0 := by
    have e : c p 6 + sixPlace p 5 + sixPlace p 0 + w 6 = 1 := once 6
    simp only [c,sixPlace,six,↓reduceIte] at e
    split_ifs at e <;> omega
  have f2 : p 2 = 5 := by
    have e : c p 1 + sixPlace p 0 + sixPlace p 2 + w 1 = 1 := once 1
    have pay : 7 ≤ p 2 → 1 ≤ w 1 := fun h => b.high 1 f1.1 (.inr h)
    have := b.low 2
    simp only [sixPlace,six,↓reduceIte] at e
    split_ifs at e <;> omega
  have f5 : p 5 = 5 := by
    have e : c p 6 + sixPlace p 5 + sixPlace p 0 + w 6 = 1 := once 6
    have pay : 7 ≤ p 5 → 1 ≤ w 6 := fun h => b.high 6 f6.1 (.inl h)
    have := b.low 5
    simp only [sixPlace,six,↓reduceIte] at e
    split_ifs at e <;> omega
  have two := hi
  rw [count_seven] at two
  simp only [hot,six,f1.1,f2,f5,f6.1] at two
  refine ⟨f1.1,f1.2,f2,by split_ifs at two <;> omega,by split_ifs at two <;> omega,
    f5,f6.1,f6.2,?_⟩
  rw [count_seven]
  simp only [hot,six,f1.1,f2,f5,f6.1]
  split_ifs at two ⊢ <;> omega

end
end FourColor.Augment.Local.Port.Wheel.Tile
