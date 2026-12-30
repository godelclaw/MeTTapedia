import Mettapedia.Combinatorics.WitnessRigidity.PairGroundMark

/-!
# An ordered sample with tunable stopping rate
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

theorem sample (S : Finset I) (M : ℕ) : ∃ F, Sample S M F := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨F₀,hf⟩ := uniform S
    suffices ∃ F, Uniform S F ∧ (∀ A ⊆ S, A.Nonempty →
        F (seen S.card A) = weight A.card M ∧
        ∀ q, oneOrder A.card M ≤ F (inOrder S.card A q)) by
      obtain ⟨F,h,hq⟩ := this
      refine ⟨F,h,?_,?_⟩
      · intro A ha
        rcases A.eq_empty_or_nonempty with he|hn
        · have hz : seen S.card (∅ : Finset I) = fun _ => 1 := by
            funext w
            simp [seen,Early,bit]
          simp [he,hz,weight,h.const]
        exact (hq _ ha hn).1
      intro A ha q
      rcases A.eq_empty_or_nonempty with he|hn
      · have hz : inOrder S.card ∅ q = fun _ => 1 := by
          funext w
          simp [inOrder,Early,Sorted,bit]
        simp [he,hz,oneOrder,weight,h.const]
      exact (hq _ ha hn).2 q
    rcases S.eq_empty_or_nonempty with he|hs
    · exact ⟨F₀,hf,fun _ ha hn => (hn.ne_empty (subset_empty.mp (he ▸ ha))).elim⟩
    choose! K hk using fun i hi => ih _ (erase_ssubset (s := S) (a := i) hi)
    exact ⟨_,draw_uniform hs M hf (fun _ hi => (hk _ hi).toUniform),fun _ ha hn =>
      ⟨draw_marked hf.toAverage hk ha hn,draw_sorted hf.toAverage hk ha hn⟩⟩

theorem order_pos (a M : ℕ) : 0 < oneOrder a M :=
  div_pos (weight_pos a M) (by positivity)

theorem order_step (a M : ℕ) :
    oneOrder a M = ((a+1 : ℕ):ℝ) * oneOrder (a+1) M + M * oneOrder (a+1) M := by
  rw [← add_mul]
  exact oneOrder_step (Nat.succ_pos a) M

theorem order_lo (hu : a+M ≤ u) : 1 ≤ (u:ℝ)^a * oneOrder a M := by
  induction a with
  | zero => simp [oneOrder,weight]
  | succ a ih =>
    have hh := ih (by omega)
    rw [order_step a M,← add_mul] at hh
    rw [pow_succ,mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hu) (order_pos _ _).le) (by positivity))

theorem order_hi (a r M : ℕ) :
    (M:ℝ)^r * oneOrder (a+r) M ≤ oneOrder a M := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [order_step (a+r) M]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (order_pos _ _).le)

theorem weight_hi (h : a+r ≤ n) (M : ℕ) :
    (M:ℝ)^r * weight (a+r) M ≤ n.factorial * oneOrder a M := by
  have he : weight (a+r) M = ((a+r).factorial:ℝ) * oneOrder (a+r) M := by
    rw [oneOrder,mul_div_cancel₀ _ (by positivity)]
  rw [he,mul_left_comm]
  exact mul_le_mul (by exact_mod_cast Nat.factorial_le h) (order_hi _ _ _)
    (mul_nonneg (by positivity) (order_pos _ _).le) (by positivity)

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
