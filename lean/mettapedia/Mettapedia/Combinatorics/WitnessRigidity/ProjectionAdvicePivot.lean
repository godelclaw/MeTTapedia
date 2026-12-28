import Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdviceLayer

/-!
# One pivotal layer determines the worst-coordinate accuracy
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
open Finset
open scoped Classical

variable {I A : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {s t : Finset I} {i j : I} {δ : ℝ} {p : Response I}

def flip (i : I) (x : Cube I) (j : I) := if j = i then !(x j) else x j

def flipEquiv (i : I) : Equiv.Perm (Cube I) where
  toFun := flip i
  invFun := flip i
  left_inv x := by funext j; by_cases h : j = i <;> simp [flip,h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [flip,h]

omit [Fintype I] in
theorem rest (hi : i ∉ s) (x : Cube I) : tally s (flip i x) = tally s x := by
  refine sum_congr rfl fun j hj => ?_
  simp [flip,show j ≠ i by rintro rfl; exact hi hj]

theorem pivot (m r : ℕ) (b : Bool) :
    bit b * (if 0 ≤ bit b + (2*(r:ℝ)-m) then 1 else -1) +
      bit (!b) * (if 0 ≤ bit (!b) + (2*(r:ℝ)-m) then 1 else -1) =
      (if r = m/2 then 1 else 0) + (if r = m/2 then 1 else 0) := by
  have ha : 0 ≤ 1 + (2*(r:ℝ)-m) ↔ m ≤ 1 + 2*r := by
    rw [show 1 + (2*(r:ℝ)-m) = (1 + 2*r)-m by ring,sub_nonneg]
    exact_mod_cast Iff.rfl
  have hb : 0 ≤ -1 + (2*(r:ℝ)-m) ↔ m + 1 ≤ 2*r := by
    rw [show -1 + (2*(r:ℝ)-m) = 2*r-(m+1) by ring,sub_nonneg]
    exact_mod_cast Iff.rfl
  cases b <;> simp only [bit,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
    ite_false,ha,hb] <;> split_ifs <;> first | omega | ring

omit [Fintype I] in
theorem paired (hi : i ∉ s) (x : Cube I) :
    bit (x i) * (maj (insert i s)).value x +
    bit (flip i x i) * (maj (insert i s)).value (flip i x) =
    (if (ones s x).card = s.card/2 then 1 else 0) +
    (if (ones s x).card = s.card/2 then 1 else 0) := by
  have hh (y : Cube I) : tally (insert i s) y = bit (y i) + tally s y := sum_insert hi
  simp only [maj,hh,rest hi]
  simp only [tally_eq,show flip i x i = !(x i) by simp [flip]]
  exact pivot _ _ _

theorem correlation (hi : i ∉ s) :
    score (maj (insert i s)) i =
      (s.card.choose (s.card/2) : ℝ) * 2^(Fintype.card I - s.card) := by
  have he := sum_congr (s₁ := univ) rfl (fun x _ => paired hi x)
  simp only [sum_add_distrib] at he
  have hh : ∑ x, bit (flip i x i) * (maj (insert i s)).value (flip i x) =
      score (maj (insert i s)) i :=
    Equiv.sum_comp (flipEquiv i) (fun x => bit (x i) * (maj (insert i s)).value x)
  rw [hh,sum_boole,layer,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  unfold score at *
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
