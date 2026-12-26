import Mettapedia.Combinatorics.WitnessRigidity.WeightMinorMixed
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# No universal polynomial bound in the three dimensions

The counterexamples have coefficient one, no negative exponents and
total degree at most two. We allow an arbitrary common weight, and
even require rank preservation only for square maximal submatrices.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
open Matrix Equiv Equiv.Perm Finset

open Filter Topology

variable {k : ℕ} {K L : Type*} [Field K] [Field L]

def Preserves (x : Var k → K) (y : Var k → L) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (r : I → Row k) (c : J → Col k),
    Function.Injective r → Function.Injective c →
    ((evaluate x).submatrix r c).rank = ((evaluate y).submatrix r c).rank

theorem Preserves.keeps {x : Var k → K} {y : Var k → L} (h : Preserves x y) : Keeps x y :=
  fun f hf => (h _ _ f id hf Function.injective_id).le

def dimensions (k : ℕ) :=
  Fintype.card (Row k) + Fintype.card (Col k) + Fintype.card (Var k)

theorem eventually_large (C d : ℕ) :
    ∀ᶠ k : ℕ in atTop, k * (C * dimensions k ^ d) + 1 < 2 ^ k := by
  let c := C * 10^d + 1
  have lim : Tendsto (fun k : ℕ => (c:ℝ) * (k^(d+1) / (2:ℝ)^k)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt (d+1)
      (by norm_num : (1:ℝ) < 2)).const_mul (c:ℝ)
  filter_upwards [eventually_ge_atTop 1, lim.eventually (gt_mem_nhds zero_lt_one)] with k hk h
  change (c:ℝ) * ((k:ℝ)^(d+1) / 2^k) < 1 at h
  rw [← mul_div_assoc, div_lt_one (by positivity)] at h
  have big : c * k^(d+1) < 2^k := by exact_mod_cast h
  have size : dimensions k ≤ 10*k := by
    unfold dimensions
    obtain ⟨r,s,t⟩ := sizes k
    omega
  apply lt_of_le_of_lt _ big
  calc
    _ ≤ k * (C * (10*k)^d) + 1 := by gcongr
    _ ≤ k * (C * (10*k)^d) + k^(d+1) := by
      exact Nat.add_le_add_left (one_le_pow₀ hk) _
    _ = _ := by unfold c; rw [mul_pow, pow_succ]; ring

theorem superpolynomial (C d : ℕ) :
    ∀ᶠ k : ℕ in atTop, Even k → ∀ w : Var k → ℕ,
      Keeps (generic k) (powers parameter w) →
      ∃ i : Fin k, C * dimensions k ^ d < w (some i) := by
  filter_upwards [eventually_ge_atTop 2, eventually_large C d] with k size bound
  intro even w h
  by_contra! small
  exact bound.not_ge (lower size even parameter_ne h small)

theorem counterexample (C d start : ℕ) :
    ∃ k : ℕ, start ≤ k ∧ 2 ≤ k ∧ Even k ∧
      (∀ r c, #(board k r c) ≤ 2) ∧
      ∀ w : Var k → ℕ, (∀ i, w i ≤ C * dimensions k ^ d) →
        ¬ Preserves (generic k) (powers parameter w) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (superpolynomial C d)
  let a := start + m + 1
  have even : Even (a+a) := ⟨a,rfl⟩
  refine ⟨a+a, by unfold a; omega, by unfold a; omega, even, degree, ?_⟩
  intro w bound keep
  obtain ⟨i,hi⟩ := hm (a+a) (by unfold a; omega) even w keep.keeps
  exact hi.not_ge (bound _)

end Mettapedia.Combinatorics.WitnessRigidity.WeightMinor
