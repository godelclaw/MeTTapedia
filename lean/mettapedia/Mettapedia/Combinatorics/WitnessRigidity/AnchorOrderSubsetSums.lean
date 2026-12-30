import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderHalfInterval

/-!
# A one-sided separation for sums with additional edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Completion

variable {H L : ℕ} {t δ : ℝ} {f : X → ℝ}

namespace Concordance

variable {u : ℤ}

def aligned (R : X → X → Prop) (c : X → X → ℝ) (H : ℕ) (u : ℤ) :=
  ∀ S : Finset (X × X), (∀ e ∈ S, R e.1 e.2 ∧ e.1 ≠ e.2) →
    oriented H u (∑ e ∈ S, c e.1 e.2)

theorem align (hn : Near R c H) (hH : 0 < H) :
    ∃ u, (u = 4 ∨ u = -2) ∧ aligned R c H u := by
  obtain ⟨a,b,ha⟩ := hn.exceptional
  obtain ⟨u,hu,ho⟩ := choose_side hH (c a b)
  refine ⟨u,hu,?_⟩
  intro S hs
  have he (e : X × X) (h : e ∈ S) (hne : e ≠ (a,b)) : |c e.1 e.2| = H :=
    (ha e.1 e.2 (hs e h).1 (hs e h).2).resolve_right fun he =>
      hne (Prod.ext he.1 he.2)
  by_cases h : (a,b) ∈ S
  · obtain ⟨k,hk⟩ := saturated_sum (S.erase (a,b)) (fun e => c e.1 e.2)
      (fun e h => he e (mem_erase.mp h).2 (mem_erase.mp h).1)
    rw [← add_sum_erase _ _ h,hk]
    exact translate ho k
  obtain ⟨k,hk⟩ := saturated_sum S (fun e => c e.1 e.2)
    (fun e hh => he e hh (fun e => h (e ▸ hh)))
  refine ⟨k,?_⟩
  rw [hk,sub_self]
  have hp : (0:ℝ) < H := by positivity
  exact ⟨by linarith,by linarith,hu.imp (fun ha => ⟨ha,le_rfl⟩) (fun ha => ⟨ha,le_rfl⟩)⟩

theorem separate {a : ℝ} {j : ℕ} (h : oriented H u a) (hj : 0 < j) (hs : 8*j ≤ H) :
    a + j*(u:ℝ) < 0 ∨ 2*(j:ℝ) ≤ a + j*(u:ℝ) := by
  obtain ⟨z,hl,hr,hu⟩ := h
  have hp : (0:ℝ) < j := by positivity
  have hh : 8*(j:ℝ) ≤ H := by exact_mod_cast hs
  rcases hu with ⟨rfl,hu⟩|⟨rfl,hu⟩
  · push_cast
    rcases lt_or_ge z 0 with hz|hz
    · have h₀ : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      left
      linarith [mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α := ℝ) H)]
    right
    linarith [show (0:ℝ) ≤ z*H by positivity]
  push_cast
  rcases le_or_gt z 0 with hz|hz
  · have h₀ : (z:ℝ) ≤ 0 := by exact_mod_cast hz
    left
    linarith [mul_nonpos_of_nonpos_of_nonneg h₀ (Nat.cast_nonneg (α := ℝ) H)]
  have h₀ : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  right
  linarith [mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α := ℝ) H)]

end Concordance

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
