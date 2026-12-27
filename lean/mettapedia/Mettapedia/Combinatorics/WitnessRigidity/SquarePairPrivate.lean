import Mettapedia.Combinatorics.WitnessRigidity.SquarePairGram
import Mettapedia.Combinatorics.WitnessRigidity.SquarePairExtract

/-!
# Systematic residual forms and centered monomials
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SquarePair
open Finset Matrix SubsetTest ResidualKernel
open scoped Classical

variable {K V A D : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] [Fintype D] [DecidableEq D] {t : ℕ}

open Sum

def systematic (a : D → V → K) (i : D) : V ⊕ D → K :=
  Sum.elim (a i) (fun j => if j = i then 1 else 0)

def y (x : V ⊕ D → A) (v : V) := x (inl v)
def z (x : V ⊕ D → A) (a : D → V → K) (i : D) :=
  x (inr i) - form (y x) (a i)

def centered (x : V ⊕ D → A) (a : D → V → K) (H : Finset D) (S : Finset V) :=
  word (y x) S * word (z x a) H

variable {x : V ⊕ D → A} (hx : Laws K x) (a : D → V → K)

omit [DecidableEq V] in
theorem split (i : D) : form x (systematic a i) = x (inr i) + form (y x) (a i) := by
  simp [form,Fintype.sum_sum_type,systematic,ite_smul,y,add_comm]

include hx

theorem member {h : ℕ} (H : Slice D h) (le : h ≤ t) (S : Slice V (t-h)) :
    centered x a H.val S.val ∈ piece K x t := by
  have core (v : V) : y x v ∈ piece K x 1 := linear_letter _
  have unit (i : D) : z x a i ∈ piece K x 1 :=
    Submodule.sub_mem _ (linear_letter _) (linear_form core _)
  simpa only [centered,S.property,H.property,Nat.sub_add_cancel le] using
    mul_piece hx.vanish (word_piece hx.vanish core S.val) (word_piece hx.vanish unit H.val)

theorem reduce (H G : Finset D) (S T : Finset V) (b : K)
    (eq : centered x a H S * centered x a G T * (∏ i, form x (systematic a i)) =
      b • ∏ v, x v) :
    word (y x) S * word (y x) T *
      ((∏ i, coeff H G i (form (y x) (a i))) * ∏ i, x (inr i)) = b • ∏ v, x v := by
  choose f hf using fun i : D => hx.erase (inr i)
  have hy (i v) : f i (y x v) = y x v := by simp [y,hf]
  refine center f (fun i => x (inr i)) (fun i => form (y x) (a i)) H G _ _ ?_ ?_
    (fun i => hx.vanish _) ?_ ?_ ?_
  · intro i
    simp [word,map_prod,hy]
  · intro i
    rw [map_smul,map_prod,Finset.prod_eq_zero (mem_univ (inr i)) (by simp [hf]),smul_zero]
  · intro i j
    simp [hf]
  · intro i j
    simp only [form,map_sum,map_smul,hy]
  simp only [centered,split] at eq
  rw [mul_mul_mul_comm] at eq
  exact eq

end Mettapedia.Combinatorics.WitnessRigidity.SquarePair
