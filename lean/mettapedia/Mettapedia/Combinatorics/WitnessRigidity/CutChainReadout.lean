import Mettapedia.Combinatorics.WitnessRigidity.CutChainProducts

/-!
# The continuation map has the exact cut rank on partial evaluations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutChain
open Finset Submodule Module
open scoped Classical

variable {K I J T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [Fintype T]

noncomputable section

variable {F : (I → J) → K} {c : T → K} {a : T → I → J → K} {s b : Finset I}

def readout (c : T → K) (a : T → I → J → K) (s : Finset I) :
    (T → K) →ₗ[K] ((I → J) → K) where
  toFun v y := ∑ t, c t * (v t * eval a sᶜ y t)
  map_add' v w := by ext y; simp [add_mul,mul_add,sum_add_distrib]
  map_smul' r v := by
    ext y
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

omit [Fintype J] in
theorem read (h : Represents F c a) (s : Finset I) (x y : I → J) :
    readout c a s (eval a s x) y = F (joinAt s x y) := by
  have e := combine a (disjoint_compl_right (a := s)) x y
  rw [sup_eq_union.symm,sup_compl_eq_top] at e
  rw [← h]
  refine sum_congr rfl fun t _ => ?_
  exact congrArg (c t * ·) ((congrFun e t).trans (full ..))

theorem image_eq (h : Represents F c a) (s : Finset I) :
    finrank K ((partialSpace a s).map (readout c a s)) = width F s := by
  rw [width_rows,partialSpace,map_span,← Set.range_comp]
  have e : readout c a s ∘ eval a s = (fun x y => F (joinAt s x y)) :=
    funext fun x => funext (read h s x)
  rw [e]

theorem initial (h : Represents F c a) (s : Finset I) :
    width F s ≤ finrank K (partialSpace a s) := by
  have e := split (readout c a s) (partialSpace a s)
  rw [image_eq h] at e
  exact Nat.le.intro e

end

end Mettapedia.Combinatorics.WitnessRigidity.CutChain
