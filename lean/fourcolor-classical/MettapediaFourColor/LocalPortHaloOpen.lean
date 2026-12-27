import MettapediaFourColor.LocalPortHaloFamily

/-!
# Taking off the poles

Delete the two poles to obtain one cylindrical block. A virtual
pole has indicator zero. The first two charges alone bound the
number of chosen vertices. Equality still rules out every rim
position, even without any constraint from a pole.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {I : Type} {s : Equiv.Perm I} {i j : I}

open Place
variable [Fintype I] {w : Place I → ℕ}

theorem Picks.open_bound (h : Picks s w) (endZero : w pole = 0) :
    score false w ≤ 2 * Fintype.card I := by
  have a : ∑ i, faceCharge false s w i ≤ ∑ _ : I, 4 :=
    Finset.sum_le_sum (fun i _ => h.front i false)
  have b : ∑ i, backCharge false s w i ≤ ∑ _ : I, 4 :=
    Finset.sum_le_sum (fun i _ => h.back i false)
  have e := conservation s w false
  simp only [tip,Bool.false_eq_true,ite_false,endZero,mul_zero,
    Finset.sum_const,Finset.card_univ,smul_eq_mul] at a b e
  omega

theorem Picks.open_off (h : Picks s w) (endZero : w pole = 0)
    (top : 2 * Fintype.card I ≤ score false w) (i : I) : w (u i) = 0 := by
  have a : ∑ i, faceCharge false s w i ≤ ∑ _ : I, 4 :=
    Finset.sum_le_sum (fun i _ => h.front i false)
  have b : ∑ i, backCharge false s w i ≤ ∑ _ : I, 4 :=
    Finset.sum_le_sum (fun i _ => h.back i false)
  have cap : (∑ _ : I, 4) = Fintype.card I * 4 := by simp
  have e := conservation s w false
  rw [show tip false w = 0 by simp [tip,endZero]] at e
  have f (i) : faceCharge false s w i = 4 := by
    by_contra no
    have lt : ∑ i, faceCharge false s w i < ∑ _ : I, 4 :=
      Finset.sum_lt_sum (fun j _ => h.front j false)
        ⟨i,Finset.mem_univ _,lt_of_le_of_ne (h.front i false) no⟩
    omega
  have g (i) : backCharge false s w i = 4 := by
    by_contra no
    have lt : ∑ i, backCharge false s w i < ∑ _ : I, 4 :=
      Finset.sum_lt_sum (fun j _ => h.back j false)
        ⟨i,Finset.mem_univ _,lt_of_le_of_ne (h.back i false) no⟩
    omega
  have C (i) := h.tight_cycle i false (f i) g
  have R (i) : w (r i) = 1 := by
    obtain ⟨j,rfl⟩ := s.surjective i
    exact h.tight_back j false (g j) (C j) (C _)
  have X := h.tight_front i false (f i) (R i) (R _)
  have a := h (.ux i)
  omega
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
