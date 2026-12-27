import Mettapedia.Combinatorics.WitnessRigidity.ReachableRowsWitness
import Mettapedia.Combinatorics.WitnessRigidity.LaminarMinorsRectangles

/-!
# Reflections of independent increments

Changing the sign of a single increment isolates its rectangle.
Changing every sign isolates the all-ones term.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReachableRows
open Finset Matrix MvPolynomial PrimitiveRows WideMinors TightWeights
open scoped Classical

variable {r : ℕ} {σ K I J : Type*}

open LaminarMinors

variable [Field K]

noncomputable def flag (K : Type*) [Field K] (s : Set I) (i : I) : K :=
  if i ∈ s then 1 else 0

noncomputable def flip (K : Type*) [Field K] (s : Set σ) : Poly σ K →+* Poly σ K :=
  eval₂Hom C (fun e => if e ∈ s then -X e else X e)

@[simp] theorem flip_C (s : Set σ) (c : K) :
    flip K s (C c) = C c := eval₂Hom_C _ _ _

@[simp] theorem flip_X (s : Set σ) (i : σ) :
    flip K s (X i) = if i ∈ s then -X i else X i := eval₂Hom_X' _ _ _

theorem injective (K : Type*) [Field K] (s : Set σ) : Function.Injective (flip K s) := by
  have inv : (flip K s).comp (flip K s) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    intro i
    by_cases h : i ∈ s <;> simp [h]
  exact Function.LeftInverse.injective (g := flip K s)
    (fun p => DFunLike.congr_fun inv p)

theorem one_flip (K : Type*) [Field K] (e : σ) (s : Finset σ) :
    pathSum K s = flip K {e} (pathSum K s) + if e ∈ s then 2 * X e else 0 := by
  unfold pathSum
  rw [map_add,map_one,map_sum]
  have er : ∀ i ∈ s.erase e, flip K {e} (X i) = X i :=
    fun i hi => by simp [(mem_erase.mp hi).1]
  split
  · rename_i mem
    rw [← add_sum_erase _ X mem,← add_sum_erase _ _ mem,sum_congr rfl er,
      flip_X,ite_eq_left (Set.mem_singleton _),two_mul]
    abel
  · rename_i out
    rw [erase_eq_of_notMem out] at er
    rw [sum_congr rfl er,add_zero]

theorem all_flip (K : Type*) [Field K] (s : Finset σ) :
    pathSum K s = -flip K Set.univ (pathSum K s) + 2 := by
  simp only [pathSum,map_add,map_one,map_sum,flip_X,Set.mem_univ,ite_true,
    Finset.sum_neg_distrib,← one_add_one_eq_two]
  abel

variable [Fintype σ] [Fintype J] [NeZero (2 : K)] {U : σ → Set (Fin r × J)}

theorem alternative {e : σ} {s : Set (Fin r)} {t : Set J} (rect : U e = s ×ˢ t) :
    flag K s ∈ outputs (linear K U) ∨ flag K t ∈ constants (linear K U) := by
  apply or_iff_not_imp_right.mpr
  intro out
  apply displacement out (flip K {e}) (injective K _) (flip_C _) 1
    (mul_ne_zero (show (2 : Poly σ K) ≠ 0 from by
      simpa only [map_ofNat,map_zero] using (C_injective σ K).ne (NeZero.ne (2 : K))) (X_ne_zero e))
  intro i
  funext j
  simp only [one_smul,Pi.add_apply,Pi.smul_apply,Function.comp_apply,Matrix.map_apply,
    smul_eq_mul,linear,of_apply]
  have eq := one_flip K e (through U (i,j))
  simp only [through_iff,rect,Set.mem_prod] at eq
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ t <;> simpa [hi,hj,flag] using eq

theorem root_alternative :
    (1 : Fin r → K) ∈ outputs (linear K U) ∨ (1 : J → K) ∈ constants (linear K U) := by
  apply or_iff_not_imp_right.mpr
  intro out
  apply displacement out (flip K Set.univ) (injective K _) (flip_C _) (-1)
    (show (2 : Poly σ K) ≠ 0 from by simpa only [map_ofNat,map_zero] using (C_injective σ K).ne (NeZero.ne (2 : K)))
  intro i
  funext j
  simpa only [neg_one_smul,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.one_apply,
    Function.comp_apply,Matrix.map_apply,smul_eq_mul,linear,of_apply,map_one,mul_one]
    using all_flip K (through U (i,j))

end Mettapedia.Combinatorics.WitnessRigidity.ReachableRows
