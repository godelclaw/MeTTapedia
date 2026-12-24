import MettapediaFourColor.LocalPortTileOrient

/-!
# A high petal cannot cover an unpaid five

Set aside one high petal. Any five next to it pays for a second
high neighbour. Every remaining unpaid five needs one of the
other non-fives beside it. When a flank of the high petal is a
non-five, one of the places it could have covered is wasted.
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

def places (p : Index n → ℕ) (i : Index n) : ℕ := if i = 0 then 0 else c p i

def space (p w : Index n → ℕ) (i : Index n) : ℕ :=
  c p i + places p (i - 1) + places p (i + 1) + w i

variable (b : Cover p t w)
include b

theorem service (high : 7 ≤ p 0) (i : Index n) : 1 ≤ space p w i := by
  by_cases f : p i = 5
  · have l : c p (i - 1) ≤ places p (i - 1) ∨ 1 ≤ w i := by
      by_cases e : i - 1 = 0
      · exact .inr (b.high _ f (.inl (e.symm ▸ high)))
      exact .inl (by simp [places,e])
    have r : c p (i + 1) ≤ places p (i + 1) ∨ 1 ≤ w i := by
      by_cases e : i + 1 = 0
      · exact .inr (b.high _ f (.inr (e.symm ▸ high)))
      exact .inl (by simp [places,e])
    have cover := b.all i
    have pay := b.pays i
    unfold mult at cover
    unfold space
    omega
  simp [space,c,f]
  omega

theorem contact (high : 7 ≤ p 0) :
    n + 5 + 2 + (2 - ∑ i, w i) ≤ 3 * (∑ i, c p i) + ∑ i, w i := by
  have ap : (0 : Index n) - 1 ≠ 0 := by
    intro e
    exact step (0 : Index n) (by simpa only [e] using (sub_add_cancel (0 : Index n) 1).symm)
  have an := (step (0 : Index n)).symm
  have l : 1 ≤ places p (0 - 1) + w (0 - 1) := by
    by_cases f : p (0 - 1) = 5
    · have h := b.high _ f (.inr (by rwa [sub_add_cancel]))
      omega
    rw [places,ite_eq_right ap,c,ite_eq_right f]
    omega
  have r : 1 ≤ places p (0 + 1) + w (0 + 1) := by
    by_cases f : p (0 + 1) = 5
    · have h := b.high _ f (.inl (by rwa [add_sub_cancel_right]))
      omega
    rw [places,ite_eq_right an,c,ite_eq_right f]
    omega
  have limit : w (0 - 1) + w (0 + 1) ≤ ∑ i, w i := by
    rw [← Finset.sum_pair (f := w) (different 0)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have center : c p 0 = 1 := by simp [c,show p 0 ≠ 5 by omega]
  have s (i : Index n) :
      1 + (if i = 0 then 2 - ∑ j, w j else 0) ≤ space p w i := by
    by_cases eq : i = 0
    · subst i
      rw [ite_eq_left rfl,space,center]
      omega
    rw [ite_eq_right eq,add_zero]
    exact service b high i
  have paid := Finset.sum_le_sum (s := Finset.univ) (fun i _ => s i)
  have forward : (∑ i, places p (i + 1)) = ∑ i, places p i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) (places p)
  have num : (∑ i, places p i) + 1 = ∑ i, c p i := by
    have h (i : Index n) : places p i + (if i = 0 then 1 else 0) = c p i := by
      by_cases eq : i = 0 <;> simp [places,eq,center]
    simpa [Finset.sum_add_distrib] using Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  simp only [space,Finset.sum_add_distrib,shift,forward] at paid
  simp [Index] at paid num ⊢
  omega

theorem no_middle (few : (∑ i, w i) ≤ 1) :
    (∀ i, t i = 0) ∧ (∀ i, p i = 5 → p (i - 1) ≠ 5 ∨ p (i + 1) ≠ 5) ∧
    n + 5 ≤ 3 * (∑ i, c p i) := by
  have t0 : (∑ i, t i) = 0 := by
    have h : (∑ i, (t (i - 1) + t i)) ≤ ∑ i, w i :=
      Finset.sum_le_sum fun i _ => b.pays i
    rw [Finset.sum_add_distrib,shift] at h
    omega
  have empty (i) : t i = 0 := by
    have h : t i ≤ ∑ j, t j := Finset.single_le_sum (f := t)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  refine ⟨empty,?_,?_⟩
  · intro i five
    by_contra! h
    have := b.all i
    simp [mult,c,five,h.1,h.2,empty] at this
  have h : (∑ _i : Index n, 1) ≤ ∑ i, mult p t i :=
    Finset.sum_le_sum fun i _ => b.all i
  rw [length_sum,t0] at h
  simpa [Index] using h

end
end FourColor.Augment.Local.Port.Wheel.Tile
