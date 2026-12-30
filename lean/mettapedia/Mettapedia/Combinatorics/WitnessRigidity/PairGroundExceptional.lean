import Mettapedia.Combinatorics.WitnessRigidity.PairGroundPenalty

/-!
# Few rows can have short second entries or many missing replacements
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

def tiny (G : Finset (Finset I)) (C : Finset I → Finset I) (b : ℕ) :=
  G.filter fun A => (C A).card < 2*b

def costly (G : Finset (Finset I)) (C : Finset I → Finset I) (b : ℕ) :=
  G.filter fun A => b ≤ defect G C A

def bad (G : Finset (Finset I)) (C : Finset I → Finset I) (b : ℕ) :=
  tiny G C b ∪ costly G C b

def choices (G : Finset (Finset I)) (C : Finset I → Finset I) (A : Finset I) (x : I) :=
  (C A).filter fun y => replace A x y ∈ G

theorem mem_choices : y ∈ choices G C A x ↔ y ∈ C A ∧ replace A x y ∈ G := mem_filter

theorem Rows.tiny_le (h : Rows G C t D) (ht : 1 ≤ t) (hd : 4*(t+1) ≤ D)
    (hb : 2*norm t*(t+2*b) ≤ D) :
    (tiny G C b).card * D ≤ loss G C t D := by
  apply h.penalty (filter_subset _ _)
  intro A ha
  exact tiny_cost ht hd ((Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (mem_filter.mp ha).2.le t)).trans hb)

theorem costly_le (G : Finset (Finset I)) (C : Finset I → Finset I) (b : ℕ) :
    (costly G C b).card * b ≤ misses G C := by
  rw [← smul_eq_mul,← sum_const]
  exact (sum_le_sum (g := defect G C) fun _ ha => (mem_filter.mp ha).2).trans
    (sum_le_sum_of_subset (filter_subset _ _))

theorem Rows.bad_le (h : Rows G C t D) (ht : 1 ≤ t) (hd : 4*(t+1) ≤ D)
    (hb : 2*norm t*(t+2*b) ≤ D) :
    (bad G C b).card * b ≤ (1+charge t) * loss G C t D := by
  have hu : b ≤ D := by
    have := norm_pos t
    nlinarith
  rw [add_mul,one_mul]
  refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
  rw [add_mul]
  exact Nat.add_le_add ((Nat.mul_le_mul_left _ hu).trans (h.tiny_le ht hd hb))
    ((costly_le _ _ _).trans (h.misses_le hd))

theorem enough (ha : A ∈ G) (hh : A ∉ bad G C b) (hx : x ∈ A) :
    b ≤ (choices G C A x).card := by
  have h₁ : 2*b ≤ (C A).card := Nat.le_of_not_gt fun hl =>
    hh (mem_union_left _ (mem_filter.mpr ⟨ha,hl⟩))
  have h₂ : defect G C A < b := Nat.lt_of_not_ge fun hl =>
    hh (mem_union_right _ (mem_filter.mpr ⟨ha,hl⟩))
  have h₃ : (holes G C A x).card ≤ defect G C A :=
    single_le_sum (f := fun z => (holes G C A z).card) (fun _ _ => Nat.zero_le _) hx
  have h₄ : (choices G C A x).card + (holes G C A x).card = (C A).card :=
    card_filter_add_card_filter_not ..
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
