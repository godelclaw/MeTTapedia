import Mettapedia.Combinatorics.WitnessRigidity.JetMatrix
import Mettapedia.Combinatorics.WitnessRigidity.JetCertificate
import Mathlib.FieldTheory.Finite.Basic

/-!
# A block of simultaneous affine observations
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Jet
open Finset MvPolynomial Module
open scoped Classical

variable {n k : ℕ} {Y Z : Type*}

theorem one_fibre (A : Square k F) (u : Point k → Z)
    (e : ∀ t v, u t = u v → A.mulVec t = A.mulVec v) (z : Z) :
    #(univ.filter fun t => u t = z) ≤ 3^(k-A.rank) := by
  let S := univ.filter fun t => u t = z
  by_cases a : S.Nonempty
  · obtain ⟨v,j⟩ := a
    let l := A.mulVecLin
    have d : finrank F l.ker = k - A.rank := by
      have m := l.finrank_range_add_finrank_ker
      rw [finrank_pi, Fintype.card_fin] at m
      change finrank F l.ker = k - finrank F l.range
      omega
    let f : S → l.ker := fun t => ⟨t.val - v, by
      apply LinearMap.mem_ker.mpr
      rw [map_sub]
      exact sub_eq_zero.mpr (e _ _ ((mem_filter.mp t.property).2.trans
        (mem_filter.mp j).2.symm))⟩
    have i : Function.Injective f := by
      intro t w p
      exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val p))
    have r := Fintype.card_le_of_injective f i
    rw [Fintype.card_coe,Module.card_eq_pow_finrank (K := F), size,d] at r
    exact r
  change #S ≤ _
  rw [not_nonempty_iff_eq_empty.mp a,card_empty]
  exact Nat.zero_le _

theorem affine_cover (g : Point (n+k) → Z) (M : Square k (Test n))
    (e : ∀ (x : Point n) (t v : Point k), g (join x t) = g (join x v) →
       ((eval x).mapMatrix M).mulVec t = ((eval x).mapMatrix M).mulVec v) :
    Covers g M.det := by
  intro x z d a
  let A := (eval x).mapMatrix M
  have v := one_fibre A (g ∘ join x) (e x) z
  have r : (#(univ.filter fun t : Point k => g (join x t) = z) : ℚ) ≤
      3 ^ (k-A.rank) := by exact_mod_cast v
  refine (mul_le_mul r ((det_order x M).pay_le a) (pay_pos _).le (by positivity)).trans ?_
  change (3 : ℚ)^(k-A.rank) * (1/3 : ℚ)^(k-A.rank) ≤ 1
  rw [← mul_pow]; norm_num

theorem Wide.affine {f : Point n → Y} (h : Wide f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ (x : Point n) (t : Point k), read (g (join x t)) = f x)
    (M : Square k (Test n)) (nz : M.det ≠ 0) (deg : M.det.totalDegree ≤ k)
    (e : ∀ (x : Point n) (t v : Point k), g (join x t) = g (join x v) →
       ((eval x).mapMatrix M).mulVec t = ((eval x).mapMatrix M).mulVec v) : Wide g :=
  h.batch g read old nz deg (affine_cover g M e)

theorem Wide.pencil {f : Point n → Y} (h : Wide f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ (x : Point n) (t : Point k), read (g (join x t)) = f x)
    (M : Square k (Test n)) (nz : M.det ≠ 0) (deg : ∀ i j, (M i j).totalDegree ≤ 1)
    (e : ∀ (x : Point n) (t v : Point k), g (join x t) = g (join x v) →
       ((eval x).mapMatrix M).mulVec t = ((eval x).mapMatrix M).mulVec v) : Wide g :=
  h.affine g read old M nz (det_degree M deg) e

end Mettapedia.Combinatorics.WitnessRigidity.Jet
