import Mettapedia.Combinatorics.WitnessRigidity.GreedyDerivative

/-!
# A product of four-word ternary fibres

The five inputs consist of a selector and two pairs. Exactly one
input in the selected pair is on and the other pair is off. The
sixth bit reads the second position of the active pair.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Syndrome

namespace Selector

variable {J : Type*} [Fintype J] [DecidableEq J] {T : Finset (J × Fin 6)}

def inputs (J : Type*) [Fintype J] : Finset (J × Fin 6) :=
  univ.filter fun p => p.2 ≠ 5

def col (p : J × Fin 6) (j : J) : F × F :=
  let v (k : Fin 6) : F := if p = (j,k) then 1 else 0
  (v 1 + v 2 - v 0,v 0 + v 3 + v 4)

def target (J : Type*) : J → F × F := fun _ => (0,1)

def row (x : Finset (J × Fin 6)) (j : J) (k : Fin 6) := bit F (j,k) x

def code (J : Type*) [Fintype J] [DecidableEq J] : Finset (Finset (J × Fin 6)) :=
  univ.filter fun x => total col x = target J ∧ ∀ j, row x j 5 = row x j 2 + row x j 4

theorem dimension (J : Type*) [Fintype J] :
    Module.finrank F (J → F × F) = 2 * Fintype.card J := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod,mul_comm]

omit [Fintype J] in
theorem check (x : Finset (J × Fin 6)) (j : J) :
    total col x j = (row x j 1 + row x j 2 - row x j 0,row x j 0 + row x j 3 + row x j 4) := by
  simp only [total, Finset.sum_apply]
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp [col,row,bit,sum_sub_distrib,sum_add_distrib]
  rw [Prod.snd_sum]
  simp [col,row,bit,sum_add_distrib]

theorem input_read (x : Finset (J × Fin 6)) (j : J) {k : Fin 6} (n : k ≠ 5) :
    row (x ∩ inputs J) j k = row x j k := by
  simp [row,inputs,bit,n]

theorem checks (x : Finset (J × Fin 6)) : total col (x ∩ inputs J) = total col x := by
  funext j
  rw [check,check]
  simp only [input_read x j (show 0 ≠ (5:Fin 6) by decide),
    input_read x j (show 1 ≠ (5:Fin 6) by decide),input_read x j (show 2 ≠ (5:Fin 6) by decide),
    input_read x j (show 3 ≠ (5:Fin 6) by decide),input_read x j (show 4 ≠ (5:Fin 6) by decide)]

theorem outputs : Outputs (code J) (inputs J) := by
  rintro ⟨j,k⟩
  have copy (t : Fin 6) (n : t ≠ 5) (x : Finset (J × Fin 6)) :
      row x j t = ∑ p ∈ x ∩ inputs J, if p = (j,t) then (1:F) else 0 := by
    simp [row,bit,inputs,n]
  by_cases e : k = 5
  · subst k
    refine ⟨0,fun p => (if p = (j,2) then 1 else 0) + (if p = (j,4) then 1 else 0),?_⟩
    intro x hx
    rw [total,zero_add,sum_add_distrib,← copy 2 (by decide),← copy 4 (by decide)]
    exact (mem_filter.mp hx).2.2 j
  exact ⟨0,fun p => if p = (j,k) then 1 else 0,fun x _ => by rw [zero_add]; exact copy k e x⟩

omit [Fintype J] in
theorem choice {x : Finset (J × Fin 6)} (t : total col x = target J) (j : J) :
    row x j 2 + row x j 4 = if row x j 0 = 0 then row x j 4 else row x j 2 := by
  have law : ∀ a b c d e : F, a ≠ 2 → b ≠ 2 → c ≠ 2 → d ≠ 2 → e ≠ 2 →
      (b+c-a,a+d+e) = ((0:F),(1:F)) → c+e = if a = 0 then e else c := by decide
  have h := congrFun t j
  rw [check] at h
  exact law _ (row x j 1) _ (row x j 3) _ (bit_ok _ _) (bit_ok _ _) (bit_ok _ _) (bit_ok _ _) (bit_ok _ _) h

theorem projection_eq (J : Type*) [Fintype J] [DecidableEq J] :
    projection (code J) (inputs J) = fibre (inputs J) col (target J) := by
  ext x
  rw [projection,mem_image,fibre,mem_filter,mem_powerset]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨inter_subset_right,(checks y).trans (mem_filter.mp hy).2.1⟩
  rintro ⟨sub,t⟩
  change total col x = target J at t
  let y := x ∪ (univ.filter fun p : J × Fin 6 =>
    p.2 = 5 ∧ row x p.1 2 + row x p.1 4 = 1)
  have e : y ∩ inputs J = x := by
    ext p
    have : p ∈ x → p.2 ≠ 5 := fun h => (mem_filter.mp (sub h)).2
    simp [y,inputs]
    grind
  have r (j : J) (k : Fin 6) (n : k ≠ 5) : row y j k = row x j k := by
    rw [← input_read y j n,e]
  refine ⟨y,mem_filter.mpr ⟨mem_univ _,(checks y).symm.trans (by rw [e,t]),?_⟩,e⟩
  intro j
  rw [r j 2 (by decide),r j 4 (by decide)]
  have ok : row x j 2 + row x j 4 ≠ 2 := by rw [choice t j]; split <;> exact bit_ok _ _
  have nz : (j,(5:Fin 6)) ∉ x := fun h => (mem_filter.mp (sub h)).2 rfl
  change (if (j,5) ∈ y then (1:F) else 0) = _
  rcases (is_bit _).mp ok with a|a <;> simp [y,nz,a]

theorem saturated : Saturated (code J) (inputs J) (inputs J) col := by
  intro x hx y hy _ e
  rw [projection_eq] at hx ⊢
  exact mem_filter.mpr ⟨mem_powerset.mpr hy,e.symm.trans (mem_filter.mp hx).2⟩

end Selector

end Syndrome

end Mettapedia.Combinatorics.WitnessRigidity
