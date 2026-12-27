import Mettapedia.Combinatorics.WitnessRigidity.OrderedBlocksPacking
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Exposing the first block without materializing any of its orderings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderedBlocks
open Finset
open scoped Classical

variable {I R : Type*} [DecidableEq I] [CommSemiring R]

noncomputable section

variable {A : Finset I → Prop} {s b : Finset I}

def ordered (A : Finset I → Prop) (s : Finset I) (f : Parts I → R) :=
  ∑ p ∈ partials A s, (p.card.factorial : R) * f p

def mark (f : Parts I → R) (p : Parts I) :=
  ((p.card-1).factorial : R) * f p

theorem single (a : b ∈ blocks A s) (f : Parts I → R) :
    ordered A (s \ b) (fun p => f (insert b p)) =
    ∑ p ∈ partials A s with b ∈ p, mark f p := by
  refine sum_bij' (fun p _ => insert b p) (fun p _ => p.erase b) ?_ ?_ ?_ ?_ ?_
  · exact fun p h => mem_filter.mpr ⟨join a h,mem_insert_self b p⟩
  · intro p h
    exact drop (mem_filter.mp h).1 (mem_filter.mp h).2
  · exact fun p h => erase_insert (absent h)
  · exact fun p h => insert_erase (mem_filter.mp h).2
  intro p h
  rw [mark,card_insert_of_notMem (absent h),Nat.add_sub_cancel]

theorem total {p : Parts I} (h : p ∈ partials A s) (f : Parts I → R) :
    (∑ b ∈ blocks A s, if b ∈ p then mark f p else 0) +
      (if p = ∅ then f ∅ else 0) = (p.card.factorial : R) * f p := by
  by_cases a : p = ∅
  · simp [a]
  rw [sum_ite_mem,inter_eq_right.mpr (member.mp h).1,ite_eq_right a,add_zero,sum_const,
      nsmul_eq_mul,mark,← mul_assoc,← Nat.cast_mul]
  have e := Nat.sub_add_cancel (card_pos.mpr (nonempty_iff_ne_empty.mpr a))
  have g : p.card.factorial = p.card * (p.card-1).factorial := by
    simpa only [e] using Nat.factorial_succ (p.card-1)
  rw [g]

theorem first (A : Finset I → Prop) (s : Finset I) (f : Parts I → R) :
    ordered A s f = (∑ b ∈ blocks A s, ordered A (s \ b) (fun p => f (insert b p))) + f ∅ := by
  have g (b) (h : b ∈ blocks A s) :
      ordered A (s \ b) (fun p => f (insert b p)) =
        ∑ p ∈ partials A s, if b ∈ p then mark f p else 0 := by
    rw [single h f,sum_filter]
  conv_rhs => rw [sum_congr rfl g,sum_comm]
  unfold ordered
  have e : (∑ p ∈ partials A s, if p = ∅ then f ∅ else 0) = f ∅ := by simp [empty]
  conv_rhs => rhs; rw [← e]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun p hp => (total hp f).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderedBlocks
