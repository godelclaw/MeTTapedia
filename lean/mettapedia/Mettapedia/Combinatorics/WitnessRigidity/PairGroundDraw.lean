import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbePeak

/-!
# A uniform ordering with a random initial segment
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

/-- Draw uniformly from the remaining sites and M stop symbols. When a stop
symbol wins, order all remaining sites uniformly above the threshold. -/
def draw (S : Finset I) (M : ℕ) (F₀ : ((I → ℕ) → ℝ) → ℝ)
    (K : I → ((I → ℕ) → ℝ) → ℝ) (f : (I → ℕ) → ℝ) :=
  ((∑ i ∈ S, K i fun w => f (first i w)) +
    M * F₀ (fun w => f (fun i => S.card + w i))) / ((S.card : ℝ) + M)

theorem draw_average (hs : S.Nonempty) (M : ℕ)
    (hf : Average F₀) (hk : ∀ i ∈ S, Average (K i)) :
    Average (draw S M F₀ K) := by
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  constructor
  · intro c
    rw [draw,sum_congr rfl fun i hi => (hk _ hi).const c,hf.const,sum_const,nsmul_eq_mul,
      ← add_mul,mul_div_cancel_left₀ _ (by positivity)]
  · intro f g
    simp only [draw]
    rw [sum_congr rfl fun i hi => (hk _ hi).plus (fun w => f (first i w))
      (fun w => g (first i w)),sum_add_distrib,hf.plus]
    ring
  intro f g h
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (S.card:ℝ) + M)
  exact add_le_add (sum_le_sum fun i hi => (hk _ hi).mono _ _ (fun w => h _))
    (mul_le_mul_of_nonneg_left (hf.mono _ _ fun w => h _) (Nat.cast_nonneg _))

theorem draw_uniform (hs : S.Nonempty) (M : ℕ) (hf : Uniform S F₀)
    (hk : ∀ i ∈ S, Uniform (S.erase i) (K i)) :
    Uniform S (draw S M F₀ K) := by
  have hav := draw_average hs M hf.toAverage (fun _ hi => (hk _ hi).toAverage)
  refine ⟨hav,fun A ha B hb hd => ?_⟩
  rcases A.eq_empty_or_nonempty with he|hne
  · have ht : event ∅ B = fun _ => 1 := by funext w; simp [event,before]
    simp [he,ht,weight,hav.const]
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have he : (fun w => event A B (fun i => S.card + w i)) = event A B := by
    funext w
    have ho : before A B (fun i => S.card + w i) ↔ before A B w := by simp [before]
    simp only [event,ho]
  rw [draw,he,hf.blocks _ ha _ hb hd,
    sum_congr rfl fun i hi => (hk _ hi).step ha hb hd hne,total_reduced ha hb hd hne,
    ← add_mul,mul_div_cancel_left₀ _ (by positivity)]

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
