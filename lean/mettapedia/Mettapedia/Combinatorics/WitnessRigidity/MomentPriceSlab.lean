import Mettapedia.Combinatorics.WitnessRigidity.MomentPriceFit
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Convex.Radon

/-!
# Convex constraints in the coefficient space of bounded degree
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {A : Type*} [DecidableEq A] {s : Finset A} {v u : A → ℝ} {k : ℕ}
def slab (k : ℕ) (x y ε : ℝ) : Set (Polynomial.degreeLT ℝ (k+1)) :=
  {P | |y - P.val.eval x| ≤ ε}

theorem convex_slab (k : ℕ) (x y ε : ℝ) : Convex ℝ (slab k x y ε) := by
  intro P hp Q hq a b ha hb hab
  change |y - P.val.eval x| ≤ ε at hp
  change |y - Q.val.eval x| ≤ ε at hq
  change |y - Polynomial.eval x (a • P.val + b • Q.val)| ≤ ε
  simp only [Polynomial.eval_add,Polynomial.eval_smul,smul_eq_mul]
  have he : y - (a * P.val.eval x + b * Q.val.eval x) =
      a * (y - P.val.eval x) + b * (y - Q.val.eval x) := by
    linear_combination -y * hab
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hp ha)
    (mul_le_mul_of_nonneg_left hq hb)).trans_eq (by rw [← add_mul,hab,one_mul])

theorem dimension (k : ℕ) : Module.finrank ℝ (Polynomial.degreeLT ℝ (k+1)) = k+1 := by
  rw [(Polynomial.degreeLTEquiv ℝ (k+1)).finrank_eq]
  simp

omit [DecidableEq A] in
theorem feasible {ε : ℝ} : Fits k s v u ε ↔ (⋂ i ∈ s, slab k (v i) (u i) ε).Nonempty := by
  constructor
  · rintro ⟨P,hP,h⟩
    have hh : P ∈ Polynomial.degreeLT ℝ (k+1) :=
      Polynomial.mem_degreeLT.mpr (Polynomial.degree_le_natDegree.trans_lt (by
        exact_mod_cast Nat.lt_succ_of_le hP))
    exact ⟨⟨P,hh⟩,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => h i hi⟩
  rintro ⟨⟨P,hP⟩,h⟩
  refine ⟨P,?_,fun i hi => Set.mem_iInter.mp (Set.mem_iInter.mp h i) hi⟩
  by_cases hn : P = 0
  · simp [hn]
  exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr
    (Polynomial.mem_degreeLT.mp hP))

end Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
