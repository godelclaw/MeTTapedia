import Mettapedia.Combinatorics.WitnessRigidity.InterpolationMean

/-!
# Eliminating an input block by interpolation

Every output has a separate constant and one term from each
block's linear space. For any two distinct residuals of the pivot
equation, there is a single replacement for every other equation
that works at both values of the eliminated block.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

namespace Interpolation

variable {B K : Type*} [Field K] [Fintype B] [DecidableEq B]
  {X : B → Type*} {V : (i : B) → Submodule K (X i → K)}

structure Rule {B K : Type*} [Field K] {X : B → Type*}
    (V : (i : B) → Submodule K (X i → K)) where
  offset : K
  term : (i : B) → V i

def Rule.eval (a : Rule V) (x : ∀ i, X i) :=
  a.offset + ∑ i, (a.term i).val (x i)

def Rule.rest (a : Rule V) (b : B) : Rule V :=
  ⟨a.offset,fun j => if j = b then 0 else a.term j⟩

theorem Rule.separate (a : Rule V) (b : B) (x : ∀ i, X i) (u : X b) :
    a.eval (Function.update x b u) = (a.rest b).eval x + (a.term b).val u := by
  unfold eval
  rw [← sum_erase_add _ _ (mem_univ b),← sum_erase_add univ
    (fun j => ((a.rest b).term j).val (x j)) (mem_univ b),Function.update_self]
  have eq : ∑ i ∈ univ.erase b, (a.term i).val (Function.update x b u i) =
      ∑ i ∈ univ.erase b, ((a.rest b).term i).val (x i) := by
    refine sum_congr rfl fun i h => ?_
    have ne := (mem_erase.mp h).1
    simp [Rule.rest,ne]
  rw [eq]
  simp [rest,add_assoc]

def Rule.adjust (a g : Rule V) (c d : K) : Rule V :=
  ⟨a.offset+c*g.offset+d,fun j => a.term j + c • g.term j⟩

omit [DecidableEq B] in
theorem Rule.adjust_eval (a g : Rule V) (c d : K) (x : ∀ i, X i) :
    (a.adjust g c d).eval x = a.eval x + c * g.eval x + d := by
  simp only [adjust,eval,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,sum_add_distrib,← mul_sum]
  ring

variable (f : ∀ i, X i → K) (R : B → Rule V) (b : B)

def key (u : X b) := f b u - ((R b).term b).val u

def interpolate (u v : X b) (i : B) : Rule V :=
  let w := ((R i).term b).val
  let c := (w v - w u) / (key f R b v - key f R b u)
  ((R i).rest b).adjust ((R b).rest b) c (w u - c * key f R b u)

def correct (S : Finset B) (x : ∀ i, X i) := ∀ i ∈ S, f i (x i) = (R i).eval x

variable {f R b} {S : Finset B} {x : ∀ i, X i} {u v w : X b}

omit [Fintype B] [DecidableEq B] in
theorem key_diff (h : key f R b u ≠ key f R b v) :
    key f R b v - key f R b u ≠ 0 := sub_ne_zero.mpr h.symm

theorem signal (hb : b ∈ S) (pass : correct f R S (Function.update x b w)) :
    ((R b).rest b).eval x = key f R b w := by
  have eq := pass b hb
  rw [Function.update_self,Rule.separate] at eq
  exact eq_sub_iff_add_eq.mpr eq.symm

theorem eliminate (hb : b ∈ S) (ne : key f R b u ≠ key f R b v)
    (pick : w = u ∨ w = v) (pass : correct f R S (Function.update x b w)) :
    correct f (interpolate f R b u v) (S.erase b) x := by
  intro i hi
  obtain ⟨diff,h⟩ := mem_erase.mp hi
  have eq := pass i h
  rw [Function.update_of_ne diff,Rule.separate] at eq
  rw [eq,interpolate,Rule.adjust_eval,signal hb pass]
  have nz := key_diff ne
  rcases pick with rfl|rfl
  · ring
  field_simp
  ring

end Interpolation

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
