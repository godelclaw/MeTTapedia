import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureAdaptive

/-!
# Positive feasible budgets saturating an entire chain of tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

def stepPrice (k : ℕ) : ℝ := if k < 2 then 1 else 2 * k

theorem step_sum (k : ℕ) (hk : 1 < k) :
    ∑ j ∈ range k, stepPrice j = (k : ℝ) * ((k : ℝ) - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [sum_range_succ,stepPrice]
  | succ k hk ih =>
    rw [sum_range_succ,ih]
    simp only [stepPrice,show ¬ k < 2 by omega,ite_false,Nat.cast_succ]
    ring

variable {n : ℕ} {p q : Equiv.Perm (Fin n)} {s t : Finset (Fin n)}

def corner (p : Equiv.Perm (Fin n)) (x : Fin n) := stepPrice (p x).val

theorem corner_pos (p : Equiv.Perm (Fin n)) (i : Fin n) : 0 < corner p i := by
  unfold corner stepPrice
  split
  · exact one_pos
  next h =>
    have : 0 < (p i).val := by omega
    positivity

theorem corner_order (p : Equiv.Perm (Fin n)) : ranked p (corner p) := by
  intro i j h
  have hh : (p i).val ≤ (p j).val := h
  unfold corner stepPrice
  split_ifs with h₁ h₂
  · exact le_rfl
  · have hl : (2 : ℝ) ≤ (p j).val := by exact_mod_cast not_lt.mp h₂
    linarith
  · omega
  gcongr

theorem corner_tight (hs : s ∈ shapes (ranked p)) :
    ∑ x ∈ s, corner p x = inside ends unitWeight s := by
  obtain ⟨i,hi,rfl⟩ := (ranked_shapes p _).mp hs
  rw [pairs_count,first_size,first,sum_map]
  simp only [corner,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]
  have hh : ∑ j ∈ Iic i, stepPrice j.val = ∑ j ∈ range (i.val+1), stepPrice j := by
    rw [show range (i.val+1) = Iic i.val by ext; simp,← Fin.map_valEmbedding_Iic,sum_map]
    rfl
  rw [hh,step_sum _ (by omega)]

theorem corner_allowed (p : Equiv.Perm (Fin n)) : Allowed (corner p) := by
  refine (thresholds (fun i => (corner_pos p i).le)).mpr (fun u hu => ?_)
  exact (corner_tight ((shape_iff _ _).mpr
    ⟨hu,corner p,corner_order p,fun i => (corner_pos p i).le,u,rfl⟩)).symm.le

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
