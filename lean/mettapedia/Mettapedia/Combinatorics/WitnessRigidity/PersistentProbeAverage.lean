import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbePrice

/-!
# A finite distribution of priorities on sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {F : ((I → ℕ) → ℝ) → ℝ} {f g : (I → ℕ) → ℝ}


structure Average (F : ((I → ℕ) → ℝ) → ℝ) : Prop where
  const : ∀ c, F (fun _ => c) = c
  plus : ∀ f g, F (fun w => f w + g w) = F f + F g
  mono : ∀ f g, (∀ w, f w ≤ g w) → F f ≤ F g

theorem Average.sum (h : Average F) (L : Finset J) (p : J → (I → ℕ) → ℝ) :
    F (fun w => ∑ j ∈ L, p j w) = ∑ j ∈ L, F (p j) := by
  induction L using Finset.induction_on with
  | empty => simp [h.const]
  | @insert j L hj ih => simp only [sum_insert hj,h.plus,ih]

theorem Average.sub (h : Average F) (f g : (I → ℕ) → ℝ) :
    F (fun w => f w - g w) = F f - F g := by
  rw [eq_sub_iff_add_eq,← h.plus]
  simp

def first (i : I) (w : I → ℕ) : I → ℕ := fun j => if j = i then 0 else w j + 1

def mix (S : Finset I) (P : I → ((I → ℕ) → ℝ) → ℝ) (f : (I → ℕ) → ℝ) :=
  (∑ i ∈ S, P i (fun w => f (first i w))) / S.card

theorem average_mix (hs : S.Nonempty) {P : I → ((I → ℕ) → ℝ) → ℝ}
    (h : ∀ i ∈ S, Average (P i)) : Average (mix S P) := by
  have hc : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  constructor
  · intro c
    rw [mix,sum_congr rfl (fun i hi => (h i hi).const c),sum_const,nsmul_eq_mul,
      mul_div_cancel_left₀ _ hc.ne']
  · intro f g
    simp only [mix]
    rw [sum_congr rfl (fun i hi => (h i hi).plus (fun w => f (first i w))
      (fun w => g (first i w))),sum_add_distrib,add_div]
  intro f g he
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i hi => (h i hi).mono _ _ (fun w => he (first i w))) hc.le

def before (A B : Finset I) (w : I → ℕ) := ∀ i ∈ A, ∀ j ∈ B, w i < w j

def event (A B : Finset I) (w : I → ℕ) := if before A B w then (1:ℝ) else 0

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
