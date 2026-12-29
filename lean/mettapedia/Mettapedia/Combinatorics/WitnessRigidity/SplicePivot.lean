import Mettapedia.Combinatorics.WitnessRigidity.SpliceCommon

/-!
# A division-free projection onto the no-signalling equations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section

variable {I C Z E : Type*} [Fintype Z] [AddCommGroup E]
variable {D : (I → C) → (I → Z) → E} {i : I} {S : Finset I}


def NoSignal (D : (I → C) → (I → Z) → E) :=
  ∀ i c x a, ∑ z, D (Function.update c i a) (Function.update x i z) =
    ∑ z, D c (Function.update x i z)

def pin (D : (I → C) → (I → Z) → E) (i : I) (a : C × Z) (c : I → C) (x : I → Z) :=
  D (Function.update c i a.1) (Function.update x i a.2)

theorem NoSignal.pin (h : NoSignal D) (i : I) (a : C × Z) :
    NoSignal (SpliceMasks.pin D i a) := by
  intro j c x b
  unfold SpliceMasks.pin
  by_cases e : j = i
  · subst j
    simp
  simp only [Function.update_comm e]
  exact h _ _ _ _

def pivot (c₀ : C) (z₀ : Z) (a : C × Z) (c : C) (z : Z) : ℤ :=
  (if a.1 = c then (if a.2 = z then 1 else 0) else 0) +
  (if z₀ = z then (if a.1 = c₀ then 1 else 0) - (if a.1 = c then 1 else 0) else 0)

theorem pivot_sum (c₀ : C) (z₀ : Z) (a : C × Z) (c : C) :
    ∑ z, pivot c₀ z₀ a c z = if a.1 = c₀ then 1 else 0 := by
  by_cases h : a.1 = c <;> simp [pivot,sum_add_distrib,h]

variable [Fintype C]

theorem NoSignal.expand (h : NoSignal D) (c₀ : C) (z₀ : Z) (i : I) (c : I → C) (x : I → Z) :
    D c x = ∑ a : C × Z, pivot c₀ z₀ a (c i) (x i) • SpliceMasks.pin D i a c x := by
  rw [Fintype.sum_prod_type]
  by_cases e : z₀ = x i
  · simp [pivot,SpliceMasks.pin,e,add_smul,sub_smul,ite_smul,sum_add_distrib,
      sum_sub_distrib,sum_ite_irrel,h i c x c₀]
  simp [pivot,SpliceMasks.pin,e,ite_smul,sum_ite_irrel]

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
