import Mettapedia.Combinatorics.WitnessRigidity.SkipLoadRepeat

/-!
# A shared zero can be charged on both sides, a shared one only on its own
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]
variable {D : B → Finset I} {a c : B}
variable [Fintype B]
variable {x : Bits I} {d : B → Block I} {side : I → Bool} {t : Bool}

omit [Fintype I] [Fintype B] in
theorem hit_count (side : I → Bool) (x : Bits I) (S : Finset I) :
    (∑ t, onSide side t x S) + off x S = S.card := by
  have he (t : Bool) : onSide side t x S =
      ((S.filter fun i => x i = true).filter fun i => side i = t).card := by
    simp [filter_filter,onSide]
  simp_rw [he]
  have hh := card_eq_sum_card_fiberwise (f := side) (t := univ)
    (s := S.filter fun i => x i = true) (fun _ _ => mem_univ _)
  rw [← hh]
  simpa [off] using card_filter_add_card_filter_not (s := S) (fun i => x i = true)

omit [Fintype I] [Fintype B] in
theorem hit_loss (side : I → Bool) (x : Bits I) (S : Finset I) :
    (∑ t, loss (onSide side t x S) (off x S)) = 1200000 * S.card := by
  simp only [loss,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_bool,smul_eq_mul]
  have hh := hit_count side x S
  omega

omit [Fintype I] in
theorem total_loss (d : B → Block I) (x : Bits I) (a c : B) (side : I → Bool) :
    (∑ t, loss (hits d a c side t x) (zeros d a c x)) =
      1200000 * (shared d a c x).card :=
  hit_loss _ _ _

omit [Fintype B] in
theorem vertex_index (A : Finset I) : A.card < Fintype.card (I × I) + 1 := by
  have hh := card_le_univ A
  exact Nat.lt_succ_of_le (hh.trans (Fintype.card_le_of_injective (fun i => (i,i))
    (fun _ _ he => (Prod.mk.inj he).1)))

abbrev asIndex (A : Finset I) : Index I := ⟨A.card,vertex_index A⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
