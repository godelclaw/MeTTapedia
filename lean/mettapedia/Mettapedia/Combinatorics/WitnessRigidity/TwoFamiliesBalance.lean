import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesCombine

/-!
# Balancing perfect mergers against the two-test extraction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

variable {c q l v : ℕ}

theorem overhead (a b : ℕ) :
    scaleCost b a*((b+a+1).choose b+(b+a).choose b) =
      2*scaleCost b a*(b+a).choose b + factor b*b*(b+a).choose b := by
  have hh := Nat.choose_mul_succ_eq (b+a) b
  rw [show b+a+1-b = a+1 by omega] at hh
  unfold scaleCost
  linarith [congrArg (factor b * ·) hh]

theorem residual_bound (hu : b+a ≤ U.card) (hs : ∀ E ∈ G, E ⊆ U)
    (hw : ∀ E ∈ G, E.card ≤ a) (hb : 0 < b) (ha : 4*(b+1) ≤ b+a)
    (hv : v ≤ a) (hc : b*(v-1) ≤ c) :
    ∃ H, Agrees G H b ∧
      2*scaleCost b a*H.card + v*(b+a).choose b ≤
        2*scaleCost b a*(b+a).choose b + factor b*b*(b+a).choose b ∧
      ∀ E ∈ H, E.card ≤ a+c := by
  rw [← overhead]
  exact residual_count hu hs hw hb ha hv hc

theorem cheaper (h₁ : k*m+N ≤ k*N) (h₂ : k*n+v*N ≤ k*N+l*N) :
    k*(1+l)*min m n+v*N ≤ k*(1+l)*N := by
  have hh := (Nat.add_le_add_right (Nat.mul_le_mul_left k (min_le_left m n)) N).trans h₁
  have hf := (Nat.add_le_add_right (Nat.mul_le_mul_left k (min_le_right m n)) (v*N)).trans h₂
  linarith [Nat.mul_le_mul_left l hh]

theorem allowance (hb : 0 < b) (a c : ℕ) :
    ∃ v, v ≤ a ∧ b*(v-1) ≤ c ∧ min a (c+1) ≤ b*v := by
  refine ⟨min a (c/b+1),min_le_left ..,?_,?_⟩
  · have := min_le_right a (c/b+1)
    have := Nat.zero_le (c/b)
    exact (Nat.mul_le_mul_left b (by omega : min a (c/b+1)-1 ≤ c/b)).trans
      (Nat.mul_div_le c b)
  rcases le_total a (c/b+1) with h|h
  · rw [min_eq_left h]
    exact (min_le_left ..).trans (Nat.le_mul_of_pos_left a hb)
  rw [min_eq_right h,mul_add,mul_one]
  have := Nat.mod_add_div c b
  have := Nat.mod_lt c hb
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
