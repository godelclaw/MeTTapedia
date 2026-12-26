import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutEvaluation

/-!
# Attaining every cut rank at once

Partial words supply zero-one inputs. The change from partial monomials
to these point evaluations is unitriangular under extension. Therefore
the rank sum is attained over every field, including finite fields.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
open Matrix Finset
open scoped Classical

variable {I A E K : Type*} [Field K]

theorem det_by_price [Fintype A] [DecidableEq A] (T : Matrix A A K) (price : A → ℕ)
    (diag : ∀ a, T a a = 1) (strict : ∀ a b, T a b ≠ 0 → a ≠ b → price b < price a) :
    T.det = 1 := by
  rw [det_apply', Fintype.sum_eq_single (1 : Equiv.Perm A)]
  · simp [diag]
  intro p ne
  suffices (∏ i, T (p i) i) = 0 by rw [this,mul_zero]
  by_contra nz
  have cmp (i : A) (hi : i ∈ univ) (e : p i ≠ i) :=
    strict (p i) i (prod_ne_zero_iff.mp nz i hi) e
  have inc : ∀ i ∈ univ, price i ≤ price (p i) := by
    intro i hi
    by_cases e : p i = i
    · rw [e]
    · exact (cmp i hi e).le
  have eq := (sum_eq_sum_iff_of_le inc).mp (Equiv.sum_comp p price).symm
  apply ne
  ext i
  exact by_contra fun h => (cmp i (mem_univ i) h).ne (eq i (mem_univ i))

noncomputable def grid (K : Type*) [Zero K] [One K] (u : Part I E) (i : I) (e : E) : K :=
  if u i = some e then 1 else 0

variable [Fintype I]

theorem grid_diag (u : Part I E) : values (grid K) u u = 1 := by
  apply prod_eq_one
  intro i _
  cases e : u i <;> simp [grid,e]

theorem grid_agree {u v : Part I E} (nz : values (grid K) u v ≠ 0)
    (i : I) (hi : i ∈ dom v) : u i = v i := by
  have e := prod_ne_zero_iff.mp (show monomial (grid K u) v ≠ 0 from nz) i (mem_univ i)
  cases hv : v i with
  | none => simp [dom,hv] at hi
  | some a => simpa [hv,grid] using e

theorem grid_strict (u v : Part I E) (nz : values (grid K) u v ≠ 0) (ne : u ≠ v) :
    (dom v).card < (dom u).card := by
  have sub : dom v ⊆ dom u := by
    intro i hi
    simpa only [dom, mem_filter, grid_agree nz i hi] using hi
  apply card_lt_card
  refine ⟨sub, fun back => ne ?_⟩
  funext i
  by_cases hv : i ∈ dom v
  · exact grid_agree nz i hv
  · have hu : i ∉ dom u := fun h => hv (back h)
    simp [dom] at hv hu
    exact hu.trans hv.symm

variable [DecidableEq I] [Fintype E]

theorem grid_det (K : Type*) [Field K] :
    (values (grid K) : Matrix (Part I E) (Part I E) K).det = 1 :=
  det_by_price _ (fun u => (dom u).card) grid_diag grid_strict

theorem attained (c : (I → E) → K) :
    (evaluate c (grid K) (grid K)).rank = ∑ s, (cut c s).rank := by
  have det : (values (grid K) : Matrix (Part I E) (Part I E) K).det ≠ 0 :=
    (grid_det K).trans_ne one_ne_zero
  rw [factor, rank_mul_eq_left_of_det_ne_zero _ _ (by rw [det_transpose]; exact det),
      rank_mul_eq_right_of_det_ne_zero _ _ det, coeff_rank]

end Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
