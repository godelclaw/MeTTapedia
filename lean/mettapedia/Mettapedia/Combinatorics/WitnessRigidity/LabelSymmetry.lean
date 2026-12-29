import Mettapedia.Combinatorics.WitnessRigidity.LabelShuffle

/-!
# Relabeling symmetry of a uniformly shuffled array
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {T : Type*} [Fintype T]

theorem label_invariance (π : Perm (Option T)) (y z : T × T) (a b : Option T) :
    (∑ w : Shuffle T, tick (bucket w y = a) * tick (bucket w z = b)) =
      ∑ w : Shuffle T, tick (bucket w y = π a) * tick (bucket w z = π b) := by
  let e : Perm (Shuffle T) := (Equiv.refl _).prodCongr (Equiv.mulLeft π)
  apply Fintype.sum_equiv e
  intro w
  have he (u : T × T) : bucket (e w) u = π (bucket w u) := rfl
  rw [he,he,π.injective.eq_iff,π.injective.eq_iff]

theorem bucket_diagonal (y z : T × T) (a : Option T) :
    (Fintype.card T + 1) *
        (∑ w : Shuffle T, tick (bucket w y = a) * tick (bucket w z = a)) =
      ∑ w : Shuffle T, tick (bucket w y = bucket w z) := by
  have hh (b : Option T) := label_invariance (swap a b) y z a a
  simp only [swap_apply_left] at hh
  have he (w : Shuffle T) :
      (∑ b, tick (bucket w y = b) * tick (bucket w z = b)) =
        tick (bucket w y = bucket w z) := by simp [tick,eq_comm]
  simp_rw [← he]
  rw [sum_comm]
  simp_rw [← hh]
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_option]

theorem bucket_uniform (y : T × T) (a : Option T) :
    (Fintype.card T + 1) * (∑ w : Shuffle T, tick (bucket w y = a)) =
      Fintype.card (Shuffle T) := by
  have he (w : Shuffle T) :
      tick (bucket w y = a) * tick (bucket w y = a) = tick (bucket w y = a) := by
    by_cases h : bucket w y = a <;> simp [h]
  simpa only [he,eq_self,tick_true trivial,sum_const,card_univ,smul_eq_mul,mul_one] using
    bucket_diagonal y y a

theorem bucket_distinct (ht : 2 ≤ Fintype.card T) {y z : T × T} (hy : y ≠ z)
    (a : Option T) :
    (Fintype.card T + 1)^2 *
        (∑ w : Shuffle T, tick (bucket w y = a) * tick (bucket w z = a)) =
      Fintype.card (Shuffle T) := by
  rw [sq,mul_assoc,bucket_diagonal,bucket_collision ht hy]

theorem bucket_regular (ht : 2 ≤ Fintype.card T) :
    Regular (bucket (T := T)) (Fintype.card T) :=
  ⟨bucket_uniform,fun _ _ h a => (bucket_distinct ht h a).le⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
