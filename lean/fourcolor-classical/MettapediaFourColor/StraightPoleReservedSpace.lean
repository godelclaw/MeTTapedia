import MettapediaFourColor.StraightPoleHalf

/-!
# Two places per direct pentagon and three per marked rim edge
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

/-- At a marked edge i the flanks, both endpoints and the second successor
are clear of direct pentagons. Neither of the next two edges is marked. -/
def Reserves := ∀ i, b i →
  ¬f (i-1) ∧ ¬f i ∧ ¬f (i+1) ∧ ¬f (i+2) ∧ ¬f (i+3) ∧ ¬b (i+1) ∧ ¬b (i+2)

theorem reserved_space (skip : SkipTwo f) (room : Reserves f b) :
    2 * (Finset.univ.filter f).card + 3 * (Finset.univ.filter b).card ≤ n+5 := by
  let c (i) := if f i then 1 else 0
  let d (i) := if b i then 1 else 0
  have one (i) : c (i+1) + c (i+3) + d i + d (i+1) + d (i+2) ≤ 1 := by
    have r := room i
    have s := room (i+1)
    have t := room (i+2)
    have k := skip (i+1)
    rw [show i+1+2 = i+3 by abel] at k
    rw [show i+1+1 = i+2 by abel,show i+1+2 = i+3 by abel] at s
    rw [show i+2-1 = i+1 by rw [show i+2 = i+1+1 by abel,add_sub_cancel_right],show i+2+1 = i+3 by abel] at t
    unfold c d
    by_cases h : b i
    · obtain ⟨_,_,u,_,v,w,x⟩ := r h
      simp [h,u,v,w,x]
    by_cases j : b (i+1)
    · obtain ⟨_,u,_,v,_,w,_⟩ := s j
      simp [h,j,u,v,w]
    by_cases l : b (i+2)
    · obtain ⟨u,_,v,_⟩ := t l
      simp [h,j,l,u,v]
    simp only [h,j,l,ite_false,add_zero]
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
