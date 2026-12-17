import Mettapedia.Combinatorics.WitnessRigidity.MomentWindow

/-!
# Moment windows shrink by the degree of a multiplier

Multiplication by one bit uses the current zero face and the same
face with one more fixed bit. Products consume budget additively.
Interpolation gives the same statement for every bounded-degree
multiplier.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g h u v : Finset ι → K} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}

theorem Window.by_bit (e : Window Y (k+1) (n+1) f g) (i : ι) :
    Window Y k n (fun x => f x * bit K i x) (fun x => g x * bit K i x) := by
  intro T a b
  have le : insert i T \ Y ⊆ insert i (T \ Y) := by
    intro j h
    obtain ⟨t,n⟩ := mem_sdiff.mp h
    rcases mem_insert.mp t with p|p
    · exact mem_insert.mpr (.inl p)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨p,n⟩)
  have size := (card_le_card le).trans (card_insert_le ..)
  rw [face_mul_bit,face_mul_bit,entry,entry,e T (by omega) (by omega),
    e (insert i T) (by omega) (by have := card_insert_le i T; omega)]

theorem Window.product (e : Window Y (k+S.card) (n+S.card) f g) :
    Window Y k n (f * monomial K S) (g * monomial K S) := by
  induction S using Finset.induction_on generalizing f g with
  | empty =>
    rw [show monomial K (∅ : Finset ι) = 1 by funext x; simp [monomial],mul_one,mul_one]
    simpa using e
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi,← Nat.add_assoc,← Nat.add_assoc] at e
    have r := ih (e.by_bit i)
    have eq (h : Finset ι → K) : h * monomial K (insert i T) =
        (fun x => h x * bit K i x) * monomial K T := by
      funext x
      simp only [Pi.mul_apply,monomial_eq,prod_insert hi,mul_assoc]
    rw [eq,eq g]
    exact r

theorem Window.multiply (e : Window Y (k+m) (n+m) f g) (d : DegreeLE h m) :
    Window Y k n (f*h) (g*h) := by
  have law : LinearLaw (fun w : Finset ι → K => Window Y k n (f*w) (g*w)) := by
    refine ⟨?_,?_,?_⟩
    · intro T _ _
      simp [face]
    · intro u v a b T ht sz
      have u₀ := a T ht sz
      have v₀ := b T ht sz
      simp only [face,Pi.mul_apply,mul_add,sum_add_distrib] at u₀ v₀ ⊢
      rw [u₀,v₀]
    intro c u a T ht sz
    have u₀ := a T ht sz
    simp only [face,Pi.mul_apply] at u₀ ⊢
    simpa only [mul_sum,mul_left_comm c] using congrArg (c * ·) u₀
  refine d.test id law ?_
  intro S hs
  exact Window.product (S := S) (fun T a b => e T (by omega) (by omega))

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
