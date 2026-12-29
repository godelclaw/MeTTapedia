import Mettapedia.Combinatorics.WitnessRigidity.SpliceSignal

/-!
# Independent blocks and choices with unrestricted cross-block dependence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section

variable {I C Z J R : Type*} [CommRing R]
variable {D : (I → C) → (I → Z) → R} {M : (I → Z) → I → C}


local instance (priority := high) pairDec : DecidableEq (J × I) :=
  fun _ _ => Classical.propDecidable _

def sectionAt {A : Type*} (x : J × I → A) (j : J) (i : I) := x (j,i)

theorem section_update {A : Type*} (x : J × I → A) (j : J) (i : I) (a : A) :
    sectionAt (Function.update x (j,i) a) j = Function.update (sectionAt x j) i a := by
  funext k
  by_cases e : k = i <;> simp [sectionAt,e]

theorem section_other {A : Type*} (x : J × I → A) {j k : J} (i : I) (a : A) (h : k ≠ j) :
    sectionAt (Function.update x (j,i) a) k = sectionAt x k := by
  funext l
  simp [sectionAt,h]

def parallel (J : Type*) (M : (I → Z) → I → C) (x : J × I → Z) (p : J × I) :=
  M (sectionAt x p.1) p.2

theorem Separated.parallel (h : Separated M) (J : Type*) :
    Separated (SpliceMasks.parallel J M) := by
  intro x y he
  obtain ⟨⟨j,i⟩,hi⟩ := Function.ne_iff.mp he
  obtain ⟨k,hk,hc⟩ := h (sectionAt x j) (sectionAt y j) (fun e => hi (congrFun e i))
  exact ⟨(j,k),hk,hc⟩

variable [Fintype J]

def tensor (J : Type*) [Fintype J] (D : (I → C) → (I → Z) → R)
    (c : J × I → C) (x : J × I → Z) :=
  ∏ j, D (sectionAt c j) (sectionAt x j)

theorem tensor_step (c : J × I → C) (x : J × I → Z) (j : J) (i : I) (a : C) (z : Z) :
    tensor J D (Function.update c (j,i) a) (Function.update x (j,i) z) =
      D (Function.update (sectionAt c j) i a) (Function.update (sectionAt x j) i z) *
        ∏ k ∈ univ.erase j, D (sectionAt c k) (sectionAt x k) := by
  rw [tensor,← mul_prod_erase _ _ (mem_univ j),section_update,section_update]
  congr 1
  apply prod_congr rfl
  intro k hk
  rw [section_other _ _ _ (mem_erase.mp hk).1,section_other _ _ _ (mem_erase.mp hk).1]

variable [Fintype Z]

theorem NoSignal.tensor (h : NoSignal D) (J : Type*) [Fintype J] :
    NoSignal (SpliceMasks.tensor J D) := by
  rintro ⟨j,i⟩ c x a
  conv_rhs => arg 2; ext z; lhs; rw [← Function.update_eq_self (j,i) c]
  simp only [tensor_step,← sum_mul]
  rw [h _ _ _ _,h _ _ _ _]

attribute [-instance] pairDec

variable [Fintype I]

theorem parallel_mass (J : Type*) [Fintype J] (M : (I → Z) → I → C)
    (D : (I → C) → (I → Z) → R) :
    ∑ y, tensor J D (parallel J M y) y = (∑ x, D (M x) x) ^ Fintype.card J := by
  let f (z : I → Z) := D (M z) z
  have he : (∑ x, D (M x) x) ^ Fintype.card J = ∏ _ : J, ∑ z, f z := by
    simp [f]
  rw [he,Fintype.prod_sum,← Equiv.sum_comp (Equiv.curry J I Z).symm]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
