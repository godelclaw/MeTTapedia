import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSearch

/-!
# Orienting one exceptional residue for all subsets of the original edges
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

def side (H : ℕ) (u : ℤ) (r : ℝ) :=
  -(H:ℝ) ≤ 2*r ∧ 2*r < H ∧ ((u = 4 ∧ 0 ≤ r) ∨ (u = -2 ∧ r ≤ 0))

def oriented (H : ℕ) (u : ℤ) (a : ℝ) := ∃ z : ℤ, side H u (a - z*H)

theorem choose_side (hH : 0 < H) (a : ℝ) :
    ∃ u, (u = 4 ∨ u = -2) ∧ oriented H u a := by
  let z := ⌊a/H⌋
  have hh : (0:ℝ) < H := by positivity
  have hl : (z:ℝ)*H ≤ a := (le_div_iff₀ hh).mp (Int.floor_le _)
  have hr : a < ((z:ℝ)+1)*H := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  by_cases h : 2*(a-z*H) < H
  · exact ⟨4,.inl rfl,z,by linarith,h,.inl ⟨rfl,by linarith⟩⟩
  refine ⟨-2,.inr rfl,z+1,?_⟩
  rw [Int.cast_add,Int.cast_one]
  exact ⟨by linarith,by linarith,.inr ⟨rfl,by linarith⟩⟩

theorem translate {a : ℝ} (h : oriented H u a) (k : ℤ) :
    oriented H u (a + k*H) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z+k,?_⟩
  rwa [Int.cast_add,add_mul,add_sub_add_right_eq_sub]

theorem saturated_sum {Y : Type*} (S : Finset Y) (g : Y → ℝ)
    (h : ∀ i ∈ S, |g i| = H) : ∃ k : ℤ, ∑ i ∈ S, g i = k*H := by
  have he (i) (hi : i ∈ S) : ∃ k : ℤ, g i = k*H := by
    rcases (abs_eq (by positivity : 0 ≤ (H:ℝ))).mp (h i hi) with hh|hh
    · exact ⟨1,by simpa using hh⟩
    exact ⟨-1,by simpa using hh⟩
  choose! k hk using he
  refine ⟨∑ i ∈ S, k i,?_⟩
  rw [Int.cast_sum,sum_mul]
  exact sum_congr rfl hk

end Concordance

end Completion

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
