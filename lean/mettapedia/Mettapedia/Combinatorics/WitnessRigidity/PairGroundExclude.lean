import Mettapedia.Combinatorics.WitnessRigidity.PairGroundRisk

/-!
# A controlled early set with no unintended rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F F₀ : ((I → ℕ) → ℝ) → ℝ} {f g : (I → ℕ) → ℝ}
variable {K : I → ((I → ℕ) → ℝ) → ℝ} {q w : I → ℕ}

def singletons (X : Finset I) : Finset (Finset I) := X.image fun i => {i}

def wrong (n : ℕ) (T X : Finset I) (G : Finset (Finset I)) (w : I → ℕ) :=
  risk n T (singletons X) w + ∑ B ∈ T.powerset, risk n T (slice G T B) w

def clear (n : ℕ) (T X : Finset I) (G : Finset (Finset I)) (w : I → ℕ) :=
  (∀ i ∈ X, n ≤ w i) ∧ (∀ B ∈ G, Early n B w → B ⊆ T)

def isolate (n : ℕ) (T X : Finset I) (G : Finset (Finset I)) (q w : I → ℕ) :=
  bit (Early n T w ∧ Sorted q w T ∧ clear n T X G w)

theorem risk_paid (ht : Early n T w) (hb : B ∈ G) (he : Early n B w) :
    1 ≤ risk n T G w := by
  have hh : Early n (T ∪ B) w := by
    intro i hi
    exact (mem_union.mp hi).elim (ht i) (he i)
  have heq : seen n (T ∪ B) w = 1 := by simp [seen,bit,hh]
  rw [← heq]
  exact single_le_sum (f := fun B => seen n (T ∪ B) w) (fun _ _ => bit_nonneg _) hb

theorem clear_charge (n : ℕ) (T X : Finset I) (G : Finset (Finset I)) (q w : I → ℕ) :
    inOrder n T q w ≤ isolate n T X G q w + wrong n T X G w := by
  have hp := risk_nn n T (singletons X) w
  have hs : 0 ≤ ∑ B ∈ T.powerset, risk n T (slice G T B) w :=
    sum_nonneg fun _ _ => risk_nn ..
  unfold wrong
  by_cases hh : Early n T w ∧ Sorted q w T
  · rw [show inOrder n T q w = 1 by simp [inOrder,bit,hh]]
    by_cases hc : clear n T X G w
    · have he : isolate n T X G q w = 1 := by simp [isolate,bit,hc,hh.1,hh.2]
      exact he.ge.trans (le_add_of_nonneg_right (add_nonneg hp hs))
    apply le_add_of_nonneg_of_le (bit_nonneg _)
    unfold clear at hc
    push Not at hc
    by_cases hi : ∀ i ∈ X, n ≤ w i
    · obtain ⟨B,hb,he,hn⟩ := hc hi
      apply le_add_of_nonneg_of_le hp
      refine le_trans (risk_paid (G := slice G T (B ∩ T)) hh.1
        (mem_filter.mpr ⟨hb,rfl,hn⟩) he) ?_
      exact single_le_sum (f := fun B => risk n T (slice G T B) w)
        (fun _ _ => risk_nn ..) (mem_powerset.mpr inter_subset_right)
    push Not at hi
    obtain ⟨i,hi,hl⟩ := hi
    exact (risk_paid hh.1 (mem_image_of_mem (fun i => {i}) hi)
      (by simpa [Early] using hl)).trans (le_add_of_nonneg_right hs)
  rw [show inOrder n T q w = 0 by simp [inOrder,bit,hh]]
  exact add_nonneg (bit_nonneg _) (add_nonneg hp hs)

theorem single_bound (h : Sample S (k*D) F) (ht : T ⊆ S) (hc : T.card = t+1)
    (hx : X ⊆ S) (hd : X.card ≤ D) (hh : Disjoint T X) :
    k * F (risk S.card T (singletons X)) ≤ (2*t+2).factorial * oneOrder (t+1) (k*D) := by
  refine risk_bound h (Nat.zero_lt_one) ht (card_image_le.trans (by simpa using hd))
    ?_ (by omega)
  intro B hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  exact ⟨singleton_subset_iff.mpr (hx hi),by
    simp [disjoint_right.mp hh hi,hc]⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
