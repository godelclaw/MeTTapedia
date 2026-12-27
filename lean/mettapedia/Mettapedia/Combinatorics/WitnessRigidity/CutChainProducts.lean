import Mettapedia.Combinatorics.WitnessRigidity.CutChainCuts

/-!
# Partial evaluations and inactive terms in a tensor decomposition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutChain
open Finset Submodule Module
open scoped Classical

variable {K I J T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [Fintype T]

noncomputable section

def Represents (F : (I → J) → K) (c : T → K) (a : T → I → J → K) :=
  ∀ x, ∑ t, c t * productOn univ (a t) x = F x

def Active (a : I → J → K) := ∀ i, ∃ j, a i j ≠ 0

def eval (a : T → I → J → K) (s : Finset I) (x : I → J) (t : T) :=
  if Active (a t) then productOn s (a t) x else 0

def partialSpace (a : T → I → J → K) (s : Finset I) : Space K T :=
  span K (Set.range (eval a s))

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem active {a : I → J → K} (h : Active a) (s : Finset I) : productOn s a ≠ 0 := by
  choose x b using h
  exact fun e => (prod_ne_zero_iff.mpr (fun i (_ : i ∈ s) => b i)) (congrFun e x)

omit [Fintype J] [DecidableEq I] [Fintype T] in
theorem full (a : T → I → J → K) (x : I → J) (t : T) :
    eval a univ x t = productOn univ (a t) x := by
  by_cases h : Active (a t)
  · exact ite_eq_left h
  rw [eval,ite_eq_right h]
  unfold Active at h
  push Not at h
  obtain ⟨i,u⟩ := h
  exact (prod_eq_zero (mem_univ i) (u (x i))).symm

omit [Fintype I] [Fintype J] [Fintype T] in
theorem combine (a : T → I → J → K) {s b : Finset I} (h : Disjoint b s) (x y : I → J) :
    eval a b x * eval a s y = eval a (b ∪ s) (joinAt b x y) := by
  funext t
  rw [Pi.mul_apply,eval,eval,eval]
  by_cases e : Active (a t)
  · rw [ite_eq_left e,ite_eq_left e,ite_eq_left e,productOn,productOn,productOn,prod_union h]
    congr 1
    · exact prod_congr rfl fun i hi => by simp [joinAt,hi]
    exact prod_congr rfl fun i hi => by simp [joinAt,disjoint_left.mp h.symm hi]
  simp [e]

omit [Fintype I] [Fintype J] [DecidableEq I] [Fintype T] in
theorem visible {a : T → I → J → K} {s : Finset I} {t : T}
    (h : ∃ v ∈ partialSpace a s, v t ≠ 0) : Active (a t) := by
  by_contra e
  have p : partialSpace a s ≤ LinearMap.ker (LinearMap.proj t : (T → K) →ₗ[K] K) := by
    refine span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    change eval a s x t = 0
    simp [eval,e]
  obtain ⟨v,u,d⟩ := h
  exact d (p u)

end

end Mettapedia.Combinatorics.WitnessRigidity.CutChain
