import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesRoot

/-!
# A finite-dimensional test for disjointness against arbitrary small continuations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

theorem labels (U : Finset I) :
    ∃ F : I → ℝ, (∀ i ∈ U, ∀ j, F i = F j → i = j) ∧ (∀ i, F i ≠ 0) := by
  let e := Fintype.equivFin (↥U)
  let F := fun i : I => if hi : i ∈ U then ((e ⟨i,hi⟩).val:ℝ)+1 else -1
  refine ⟨F,?_,?_⟩
  · intro i hi j he
    unfold F at he
    rw [dite_eq_left hi] at he
    by_cases hj : j ∈ U
    · rw [dite_eq_left hj] at he
      have hh := add_right_cancel he
      have hv : (e ⟨i,hi⟩).val = (e ⟨j,hj⟩).val := by exact_mod_cast hh
      exact congrArg Subtype.val (e.injective (Fin.ext hv))
    rw [dite_eq_right hj] at he
    linarith [Nat.cast_nonneg (α := ℝ) (e ⟨i,hi⟩).val]
  intro i
  unfold F
  split
  · positivity
  norm_num

def available (P : J → Finset I) (j : J) (B : Finset I) := Disjoint (P j) B

def tests (I : Type) (b : ℕ) : Set (Finset I) := {B | B.card ≤ b}

theorem certificate (ha : ∀ i ∈ L, (P i).card ≤ a) (b : ℕ) :
    ∃ w : Fin (b+1) → Finset I → ℝ, Priority.Certifies (layer w a) (available P)
      (tests I b) L := by
  obtain ⟨F,hf,hp⟩ := labels (L.biUnion P)
  refine ⟨coordinate F b,?_⟩
  intro i hi B hb hd
  have hs : P i ⊆ L.biUnion P := fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  exact ⟨_,packed (coordinate F b) F (ha _ hi),
    (detects hf hp hs hb a).mpr hd,fun _ hu hn => by
      by_contra he
      exact hn ((detects hf hp hs hu a).mp he)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
