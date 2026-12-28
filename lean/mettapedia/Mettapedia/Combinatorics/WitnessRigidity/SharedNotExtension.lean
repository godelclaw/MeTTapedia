import Mettapedia.Combinatorics.WitnessRigidity.SharedNotPositive

/-!
# Every increasing test on the observed inputs is a positive circuit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharedNot
open Finset InversionBatches
open scoped Classical

variable {X J : Type*}

noncomputable section

variable {S T : Pool X} {p q : X → Bool} {out : X → J → Bool} {k : ℕ}

theorem seen_positive (S : Pool X) (x : X) :
    Positive (J := J) S (fun y => decide (Seen S x y)) := by
  suffices ∀ T ⊆ S, Positive (J := J) S (fun y => decide (Seen T x y)) from
    this S (Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simpa [Seen] using positive_const (J := J) S true
  | @insert p T _ ih =>
    intro h
    have hu := ih ((subset_insert _ _).trans h)
    cases e : p x with
    | false =>
      have he : (fun y => decide (Seen (insert p T) x y)) =
          (fun y => decide (Seen T x y)) := by
            funext y
            rw [Bool.eq_iff_iff]
            simp [Seen,e,Bool.le_iff_imp]
      rw [he];exact hu
    | true =>
      have he : (fun y => decide (Seen (insert p T) x y)) =
          (fun y => p y && decide (Seen T x y)) := by
            funext y
            rw [Bool.eq_iff_iff]
            simp [Seen,e,Bool.le_iff_imp]
      rw [he]
      exact (positive_input (h (mem_insert_self _ _))).meet hu

theorem any_positive (S : Pool X) (U : Finset X) :
    Positive (J := J) S (fun y => decide (∃ x ∈ U, Seen S x y)) := by
  induction U using Finset.induction_on with
  | empty => simpa using positive_const (J := J) S false
  | @insert x U _ ih =>
    have he : (fun y => decide (∃ z ∈ insert x U, Seen S z y)) =
        (fun y => decide (Seen S x y) || decide (∃ z ∈ U, Seen S z y)) := by
      funext y; simp
    rw [he];exact (seen_positive S x).join ih

theorem realize [Fintype X] (h : Respects (Seen S) p) : Positive (J := J) S p := by
  let U := univ.filter fun x => p x = true
  have he : (fun y => decide (∃ x ∈ U, Seen S x y)) = p := by
    funext y
    rw [Bool.eq_iff_iff]
    simp only [U,mem_filter,mem_univ,true_and,decide_eq_true_eq]
    exact ⟨fun ⟨_,hx,hh⟩ => Bool.le_iff_imp.mp (h hh) hx,
      fun hy => ⟨y,hy,fun _ _ => le_rfl⟩⟩
  exact he ▸ any_positive (J := J) S U

end

end Mettapedia.Combinatorics.WitnessRigidity.SharedNot
