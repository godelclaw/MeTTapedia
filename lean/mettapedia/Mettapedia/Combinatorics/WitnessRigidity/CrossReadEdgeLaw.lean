import Mettapedia.Combinatorics.WitnessRigidity.CrossReadBernoulli

/-!
# Likelihood ratio of an isolated edge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

variable {x : Bits I} {i j : I} {t : ℝ} {S T : Finset I}

def marginal (t : ℝ) (b : Bool) : ℝ := (if b then t else 1) / (1 + t)

def localMass (t : ℝ) (x : Bits I) (i j : I) (S : Finset I) : ℝ :=
  if i ∈ S then
    if j ∈ S then
      (if x i then (if x j then 0 else t) else (if x j then t else 1 - t)) / (1 + t)
    else marginal t (x i)
  else if j ∈ S then marginal t (x j) else 1

def divided (S T : Finset I) (i j : I) := (i ∈ S ∧ j ∈ T) ∨ (i ∈ T ∧ j ∈ S)

def factor (t : ℝ) (x : Bits I) (i j : I) (S T : Finset I) :=
  if divided S T i j then (if x i || x j then 1 + t else 1 - t ^ 2) else 1

theorem factor_pos (ht : 0 ≤ t) (ht' : t ≤ 1) (x : Bits I)
    (i j : I) (S T : Finset I) : 0 ≤ factor t x i j S T := by
  unfold factor
  split_ifs <;> nlinarith

theorem split_mass (ht : 0 ≤ t) (x : Bits I) (i j : I)
    (hf : x i = true → x j ≠ true) :
    localMass t x i j {i,j} = (if x i || x j then 1 + t else 1 - t ^ 2) *
      (marginal t (x i) * marginal t (x j)) := by
  have hn : 0 < 1 + t := by positivity
  cases hi : x i <;> cases hj : x j
  · simp [localMass,hi,hj,marginal]
    field_simp
    ring
  · simp [localMass,hi,hj,marginal]
    field_simp
  · simp [localMass,hi,hj,marginal]
    field_simp
  · exact (hf hi hj).elim

theorem factor_paid (ht : 0 ≤ t) (x : Bits I) (i j : I)
    (hf : x i = true → x j ≠ true) (hd : Disjoint S T) :
    localMass t x i j (S ∪ T) = factor t x i j S T *
      (localMass t x i j S * localMass t x i j T) := by
  have hh := split_mass ht x i j hf
  simp only [localMass,mem_insert,mem_singleton,true_or,or_true,ite_true] at hh
  have h₁ : i ∈ S → i ∈ T → False := fun ha hb => disjoint_left.mp hd ha hb
  have h₂ : j ∈ S → j ∈ T → False := fun ha hb => disjoint_left.mp hd ha hb
  by_cases a : i ∈ S <;> by_cases b : i ∈ T <;>
    by_cases c : j ∈ S <;> by_cases d : j ∈ T <;>
    first | exact (h₁ a b).elim | exact (h₂ c d).elim |
      simp [localMass,factor,divided,a,b,c,d,hh,mul_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
