import Mettapedia.Combinatorics.WitnessRigidity.ParityCounts

/-!
# Single-block agreement at the threshold

An absent bit pairs success with failure. Equality then forces the
response to be a sign on every input. With all coefficients present
the six-state count gives a strict bound.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {L : Type*} [Fintype L] [DecidableEq L]

theorem missing (A : L → F) {i : L} (zero : A i = 0) (c : F) :
    2 * atomMass A univ c 1 =
      𝔼 x, hit ((c + signedSum A univ x) * (c + signedSum A univ x) = 1) := by
  let T := (univ : Finset L).erase i
  have e : insert i T = univ := insert_erase (mem_univ i)
  have out : i ∉ T := notMem_erase i _
  rw [← e,step A out,zero,add_zero,sub_zero,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  unfold atomMass
  rw [← expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  have eq : signedSum A (insert i T) x = signedSum A T x := by
    simp [signedSum,sum_insert out,zero]
  rw [eq,one_mul,neg_mul,one_mul]
  let a := c + signedSum A T x
  let t := ∏ j ∈ T, spin F (x j)
  have sign : t*t = 1 := by unfold t; rw [← prod_mul_distrib]; simp
  have iff : (a = t ∨ a = -t) ↔ a*a = 1 :=
    (by decide : ∀ u v : F, v*v = 1 → (u = v ∨ u = -v ↔ u*u = 1)) a t sign
  change hit (a = t) + hit (a = -t) = hit (a*a = 1)
  rw [← iff]
  by_cases h : a = t
  · have ne := (by decide : ∀ v : F, v*v = 1 → v ≠ -v) t sign
    simp [h,ne]
  rw [hit_false h,zero_add,or_iff_right h]

theorem scalar (A : L → F) (c : F) (many : 8 ≤ Fintype.card L) :
    atomMass A univ c 1 ≤ 1/2 ∧
      (atomMass A univ c 1 = 1/2 → ∀ x, (c+signedSum A univ x) * (c+signedSum A univ x) = 1) := by
  by_cases h : ∀ i, A i ≠ 0
  · have nz : 1 * ∏ i, A i ≠ 0 := by rw [one_mul]; exact prod_ne_zero_iff.mpr (fun i _ => h i)
    have lt : atomMass A univ c 1 < 1 / 2 := by
      rw [mass_formula _ _ (fun i _ => h i),card_univ]
      exact count_bound _ _ nz many
    exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩
  push Not at h
  obtain ⟨i,zero⟩ := h
  let Q x := (c+signedSum A univ x) * (c+signedSum A univ x) = 1
  have le (x) (_ : x ∈ univ) : hit (Q x) ≤ 1 := by unfold hit; split <;> norm_num
  have e : 2 * atomMass A univ c 1 = 𝔼 x, hit (Q x) := missing _ zero _
  constructor
  · have bound := expect_le univ_nonempty le
    linarith
  intro eq x
  by_contra no
  have lt := expect_lt_expect le ⟨x,mem_univ _,by rw [hit_false no]; norm_num⟩
  rw [Fintype.expect_const] at lt
  linarith

theorem seven_example :
    atomMass (fun _ : Fin 7 => (-1:F)) univ 0 1 = 70/128 := by
  rw [mass_formula _ _ (fun _ _ => by decide)]
  rw [prod_const,card_univ,Fintype.card_fin,show (1:F)*(-1)^7 = -1 by decide,seven]
  norm_num

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
