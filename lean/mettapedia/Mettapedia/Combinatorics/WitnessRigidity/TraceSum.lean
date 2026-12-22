import Mettapedia.Combinatorics.WitnessRigidity.TraceBasis

/-!
# Degree of pushforward under a ternary polynomial map
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trace
open scoped Classical
open Finset Module Locus
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def push (P : Vec I → Vec J) (f : Vec I → F) (y : Vec J) :=
  ∑ x, f x * (if P x = y then 1 else 0)

def charge (P : Vec I → Vec J) (f : Vec I → F) (a : Index (Radix J)) :=
  ∑ x, f x * coefficient P a x

variable {P : Vec I → Vec J} {f : Vec I → F} {e d k : ℕ}

theorem expansion (P : Vec I → Vec J) (f : Vec I → F) :
    push P f = ∑ a : Index (Radix J), charge P f a • term id a := by
  funext y
  simp only [push,← entry P _ y,mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,charge,
    sum_mul,mul_assoc]
  exact sum_comm

omit [DecidableEq J] in
theorem no_charge (h : ∀ j, Degree (fun x => P x j) e) (u : Degree f d)
    (a : Index (Radix J))
    (small : d + 2 * Fintype.card J * e < 2 * Fintype.card I + weight a * e) :
    charge P f a = 0 := by
  have le : weight a ≤ 2 * Fintype.card J := by
    have t : weight a ≤ ∑ _j : J, 2 :=
      sum_le_sum fun j _ => Nat.le_of_lt_succ (a j).isLt
    simpa [mul_comm] using t
  apply vanish _ (mul grid u (coefficient_degree h a))
  have g := Nat.mul_le_mul_right e le
  rw [Nat.sub_mul]
  omega

theorem push_degree (h : ∀ j, Degree (fun x => P x j) e) (u : Degree f d)
    (small : d + 2 * Fintype.card J * e < 2 * Fintype.card I + (k+1) * e) :
    Degree (push P f) k := by
  rw [expansion]
  apply Submodule.sum_mem
  intro a _
  by_cases le : weight a ≤ k
  · exact Submodule.smul_mem _ _ (generate id le)
  have t := Nat.mul_le_mul_right e (Nat.succ_le_of_lt (lt_of_not_ge le))
  rw [no_charge h u a (lt_of_lt_of_le small (Nat.add_le_add_left t _)),zero_smul]
  exact Submodule.zero_mem _

theorem push_zero (h : ∀ j, Degree (fun x => P x j) e) (u : Degree f d)
    (small : d + 2 * Fintype.card J * e < 2 * Fintype.card I) :
    push P f = 0 := by
  rw [expansion]
  apply sum_eq_zero
  intro a _
  rw [no_charge h u a (by omega),zero_smul]

omit [Fintype I] [DecidableEq I] in
theorem degree_zero {u : Vec J → F} (h : Degree u 0) (y z : Vec J) : u y = u z := by
  let : DecidableEq (Vec J → F) := Classical.typeDecidableEq _
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨t,a,rfl⟩ := mem_image.mp hu
    have l := (mem_filter.mp a).2
    have eq (j) : (t j).val = 0 :=
      Nat.eq_zero_of_le_zero ((single_le_sum (f := fun i => (t i).val)
        (fun _ _ => Nat.zero_le _) (mem_univ j)).trans l)
    simp [term,eq]
  | zero => rfl
  | add u v _ _ a b => simp only [Pi.add_apply,a,b]
  | smul c u _ r => simp only [Pi.smul_apply,r]

end Mettapedia.Combinatorics.WitnessRigidity.Trace
