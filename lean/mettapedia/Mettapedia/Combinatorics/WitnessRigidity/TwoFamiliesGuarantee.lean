import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesBalance

/-!
# Uniform saving for every permitted increase in width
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

def multiplier (b : ℕ) := b * (2 * factor b * (1+factor b*b))

theorem multiplier_pos (hb : 0 < b) : 0 < multiplier b := by
  unfold multiplier factor
  positivity

theorem savings (hu : b+a ≤ U.card) (hs : ∀ E ∈ G, E ⊆ U)
    (hw : ∀ E ∈ G, E.card ≤ a) (hb : 0 < b) (ha : 4*(b+1) ≤ b+a) (c : ℕ) :
    ∃ H, Agrees G H b ∧
      multiplier b*(a+1)*H.card + min a (c+1)*(b+a).choose b ≤
        multiplier b*(a+1)*(b+a).choose b ∧
      ∀ E ∈ H, E.card ≤ a+c := by
  obtain ⟨v,hv,hc,hl⟩ := allowance hb a c
  obtain ⟨H,he,h₁,hH⟩ := perfect hu hs hw hb ha c
  obtain ⟨T,ht,h₂,hT⟩ := residual_bound hu hs hw hb ha hv hc
  have hh := Nat.mul_le_mul_left b (cheaper h₁ h₂)
  have hn := Nat.mul_le_mul_right ((b+a).choose b) hl
  have hr : multiplier b*(a+1)*min H.card T.card + min a (c+1)*(b+a).choose b ≤
        multiplier b*(a+1)*(b+a).choose b := by
    unfold multiplier
    unfold scaleCost at hh
    linarith
  rcases le_total H.card T.card with hx|hx
  · rw [min_eq_left hx] at hr
    exact ⟨_,he,hr,hH⟩
  rw [min_eq_right hx] at hr
  exact ⟨_,ht,hr,hT⟩

theorem guaranteed (hb : 0 < b) (ha : 4*(b+1) ≤ b+a) (c : ℕ) :
    ∃ r, Universal a b c r ∧
      multiplier b*(a+1)*r + min a (c+1)*(b+a).choose b ≤
        multiplier b*(a+1)*(b+a).choose b :=
  universal_of_count (Nat.mul_pos (multiplier_pos hb) (Nat.succ_pos a))
    (fun _ _ _ hu hs hw => savings hu hs hw hb ha c)

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
