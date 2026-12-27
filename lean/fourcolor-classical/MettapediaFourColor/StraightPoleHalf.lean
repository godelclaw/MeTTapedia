import MettapediaFourColor.StraightPoleNoGap

/-!
# The only possible positive rim costs have lengths seven, eight or nine
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

/-- Pentagons two rim positions apart are excluded. -/
def SkipTwo {n : ℕ} (f : Index n → Prop) := ∀ i, f i → ¬f (i + 2)

def fee (d : ℕ) := if d = 8 then 2 else if d = 7 ∨ d = 9 then 1 else 0

theorem half_bound {n : ℕ} (f : Index n → Prop) [DecidablePred f]
    (skip : SkipTwo f) :
    2 * (Finset.univ.filter f).card ≤ n + 5 := by
  let c (i : Index n) := if f i then 1 else 0
  have two (i : Index n) : c i + c (i + 2) ≤ 1 := by
    unfold c
    split_ifs <;> first | omega | exact (skip i (by assumption) (by assumption)).elim
  have small := Finset.sum_le_sum (s := Finset.univ) fun i _ => two i
  have fwd : (∑ i, c (i + 2)) = ∑ i, c i :=
    Equiv.sum_comp (Equiv.addRight (2 : Index n)) c
  have cnt : (∑ i, c i) = (Finset.univ.filter f).card := by
    unfold c
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [Finset.sum_add_distrib,fwd,cnt,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin] at small
  omega

/-- Two circuits of length five under the shift by two. -/
theorem ten_bound (f : Index 5 → Prop) [DecidablePred f] (skip : SkipTwo f) :
    (Finset.univ.filter f).card ≤ 4 := by
  let c (i : Index 5) := if f i then 1 else 0
  have two (i : Index 5) : c i + c (i + 2) ≤ 1 := by
    unfold c
    split_ifs <;> first | omega | exact (skip i (by assumption) (by assumption)).elim
  have small (i : Index 5) : c i + c (i+2) + c (i+4) + c (i+6) + c (i+8) ≤ 2 := by
    have e : i + 8 + 2 = i := by
      rw [add_assoc, show (8 : Index 5) + 2 = 0 by decide,add_zero]
    have a := two i
    have b := two (i+2)
    have d := two (i+4)
    have g := two (i+6)
    have h := two (i+8)
    rw [show i+2+2 = i+4 by abel] at b
    rw [show i+4+2 = i+6 by abel] at d
    rw [show i+6+2 = i+8 by abel] at g
    rw [e] at h
    omega
  have tot := Finset.sum_le_sum (s := Finset.univ) fun i _ => small i
  have rot (a : Index 5) : (∑ i, c (i + a)) = ∑ i, c i :=
    Equiv.sum_comp (Equiv.addRight a) c
  have cnt : (∑ i, c i) = (Finset.univ.filter f).card := by
    unfold c
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  simp only [Finset.sum_add_distrib,rot,cnt,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Fintype.card_fin] at tot
  omega

theorem isolated_bound {n : ℕ} (f : Index n → Prop) [DecidablePred f] (skip : SkipTwo f)
    (miss : ∀ i, f i → ¬f (i+1)) : 3 * (Finset.univ.filter f).card ≤ n+5 := by
  let c (i : Index n) := if f i then 1 else 0
  have three (i : Index n) : c i + c (i + 1) + c (i + 2) ≤ 1 := by
    have a := miss i
    have b := miss (i+1)
    have d := skip i
    rw [show i+1+1 = i+2 by abel] at b
    unfold c
    split_ifs <;> first | omega | solve_by_elim
  have tot := Finset.sum_le_sum (s := Finset.univ) fun i _ => three i
  have rot (a : Index n) : (∑ i, c (i + a)) = ∑ i, c i :=
    Equiv.sum_comp (Equiv.addRight a) c
  have cnt : (∑ i, c i) = (Finset.univ.filter f).card := by
    unfold c
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,rot,rot,cnt,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin] at tot
  omega

theorem seven_bound (f : Index 2 → Prop) [DecidablePred f] (skip : SkipTwo f)
    (miss : ∀ i, f i → ¬f (i+1)) : (Finset.univ.filter f).card ≤ 2 := by
  have := isolated_bound f skip miss
  omega

theorem fee_bound {n : ℕ} (f : Index n → Prop) [DecidablePred f] (skip : SkipTwo f)
    (large : 2 ≤ n) (miss : n = 2 → ∀ i, f i → ¬f (i+1)) :
    (Finset.univ.filter f).card + 6 ≤ n+5 + fee (n+5) := by
  have bound := half_bound f skip
  unfold fee
  by_cases a : n = 2
  · subst n
    have t := seven_bound f skip (miss rfl)
    split_ifs <;> omega
  by_cases b : n = 5
  · subst n
    have t := ten_bound f skip
    omega
  split_ifs <;> omega

end
end FourColor.Augment.Local.Straight.Surround
