import MettapediaFourColor.StraightPoleHalf

/-!
# Two disjoint positions for each direct pentagon and each last visit
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}


open Fin.NatCast

variable {n : ℕ} (f b : Index n → Prop) [DecidablePred f] [DecidablePred b]

def ClearsFive := ∀ i, b i →
  ¬f (i-2) ∧ ¬f (i-1) ∧ ¬f i ∧ ¬f (i+1) ∧ ¬f (i+2) ∧ ¬b (i+1)

theorem double_space (skip : SkipTwo f) (room : ClearsFive f b) :
    2 * (Finset.univ.filter f).card + 2 * (Finset.univ.filter b).card ≤ n+5 := by
  let c (i) := if f i then 1 else 0
  let d (i) := if b i then 1 else 0
  have one (i) : c i + c (i+2) + d i + d (i+1) ≤ 1 := by
    have k := skip i
    unfold c d
    by_cases h : b i
    · obtain ⟨_,_,u,_,v,w⟩ := room i h
      simp [h,u,v,w]
    by_cases j : b (i+1)
    · obtain ⟨_,u,_,v,_⟩ := room _ j
      rw [add_sub_cancel_right] at u
      rw [show i+1+1 = i+2 by abel] at v
      simp [h,j,u,v]
    simp only [h,j,ite_false,add_zero]
    split_ifs <;> first | omega | exact (k (by assumption) (by assumption)).elim
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => one i
  have shift (g : Index n → ℕ) (k) : (∑ i, g (i+k)) = ∑ i, g i :=
    Equiv.sum_comp (Equiv.addRight k) g
  simp only [Finset.sum_add_distrib,shift c,shift d,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Fintype.card_fin] at sum
  have cnt (e : Index n → Prop) [DecidablePred e] :
      (∑ i, if e i then 1 else 0 : ℕ) = (Finset.univ.filter e).card := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  unfold c d at sum
  rw [cnt f,cnt b] at sum
  omega

end
end FourColor.Augment.Local.Straight.Surround
