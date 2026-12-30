import Mettapedia.Combinatorics.WitnessRigidity.PairGroundRows

/-!
# Bounding the probability of unintended early subsets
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

def risk (n : ℕ) (T : Finset I) (G : Finset (Finset I)) (w : I → ℕ) :=
  ∑ B ∈ G, seen n (T ∪ B) w

def slice (G : Finset (Finset I)) (T X : Finset I) :=
  G.filter fun B => B ∩ T = X ∧ ¬ B ⊆ T

theorem risk_nn (n : ℕ) (T : Finset I) (G : Finset (Finset I)) (w : I → ℕ) :
    0 ≤ risk n T G w := sum_nonneg fun _ _ => bit_nonneg _

theorem risk_bound (h : Sample S (k*D) F) (hr : 0 < r)
    (ht : T ⊆ S)
    (hg : G.card ≤ D^r) (hu : ∀ B ∈ G, B ⊆ S ∧ (T ∪ B).card = a+r)
    (hn : a+r ≤ n) :
    k * F (risk S.card T G) ≤ n.factorial * oneOrder a (k*D) := by
  have he (B) (hb : B ∈ G) :
      F (seen S.card (T ∪ B)) = weight (a+r) (k*D) := by
    obtain ⟨hs,he⟩ := hu B hb
    rw [h.marked _ (union_subset ht hs),he]
  have hw : k * G.card ≤ (k*D)^r := by
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.le_self_pow hr.ne' _) hg
  unfold risk
  rw [h.sum G (fun B => seen S.card (T ∪ B)),sum_congr rfl he,
    sum_const,nsmul_eq_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hw :
    (k:ℝ) * G.card ≤ (↑(k*D:ℕ):ℝ)^r) (weight_pos _ _).le).trans (weight_hi hn _)

theorem slice_bound (h : Sample S (k*D) F) (hh : Rows G C t D)
    (hs : core G ⊆ S) (ht : T ⊆ S) (hc : T.card = t+1) (X : Finset I) :
    k * F (risk S.card T (slice G T X)) ≤ (2*t+2).factorial * oneOrder (t+1) (k*D) := by
  rcases (slice G T X).eq_empty_or_nonempty with he|⟨B,hb⟩
  · have hz : risk S.card T (∅ : Finset (Finset I)) = fun _ => 0 :=
      by funext w; simp [risk]
    rw [he,hz,h.const,mul_zero]
    exact mul_nonneg (by positivity) (order_pos _ _).le
  obtain ⟨hb,hx,hn⟩ := mem_filter.mp hb
  have hl : X.card < t := by
    rw [← hx,← hh.size _ hb]
    apply card_lt_card
    exact ⟨inter_subset_left,fun hs => hn (hs.trans inter_subset_right)⟩
  have hu : slice G T X ⊆ link G X := by
    intro B hb
    obtain ⟨hb,he,_⟩ := mem_filter.mp hb
    exact mem_link.mpr ⟨hb,he ▸ inter_subset_left⟩
  refine risk_bound h (Nat.sub_pos_of_lt hl) ht
    ((card_le_card hu).trans (hh.extensions X)) ?_ (by omega)
  intro B hb
  obtain ⟨hb,he,_⟩ := mem_filter.mp hb
  refine ⟨(in_core hb).trans hs,?_⟩
  have ht := card_union_add_card_inter B T
  rw [he,hh.size _ hb,hc,union_comm] at ht
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
