import Mettapedia.Combinatorics.WitnessRigidity.LayerCarryMap

/-!
# Row rank and separation in an evaluation table

Discard columns of degree above the budget. The row rank goes
up on adjoining the target layer exactly when a linear combination
of the retained columns separates a point on that layer.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K X : Type*} [Field K] [Fintype X] {A : Table K X}
  {d j : ℕ} {E : Set ℕ} {x : X}

def vector (A : Table K X) (d : ℕ) (x t : X) :=
  if A.wt t ≤ d then A.eval x t else 0

def rows (A : Table K X) (d : ℕ) (E : Set ℕ) :=
  Submodule.span K ((vector A d) '' {x | A.wt x ∈ E})

noncomputable def rank (A : Table K X) (d : ℕ) (E : Set ℕ) :=
  Module.finrank K (rows A d E)

omit [Fintype X] in
theorem rows_mem (A : Table K X) (d : ℕ) (h : A.wt x ∈ E) :
    vector A d x ∈ rows A d E := Submodule.subset_span ⟨x,h,rfl⟩

omit [Fintype X] in
theorem rows_mono {H : Set ℕ} (a : E ⊆ H) : rows A d E ≤ rows A d H := by
  apply Submodule.span_mono
  rintro _ ⟨y,h,rfl⟩
  exact ⟨y,a h,rfl⟩

def contract (c : X → K) : (X → K) →ₗ[K] K where
  toFun v := ∑ t, v t * c t
  map_add' u v := by simp [add_mul,sum_add_distrib]
  map_smul' a v := by simp [mul_sum,mul_assoc]

theorem contract_vector {c : X → K} (hc : A.Bounded d c) (x : X) :
    contract c (vector A d x) = A.apply c x := by
  apply sum_congr rfl
  intro t _
  by_cases a : A.wt t ≤ d
  · simp [vector,a]
  simp [vector,a,hc _ (not_le.mp a)]

theorem Detect.outside_rows (h : Detect A d E j) :
    ∃ x, A.wt x = j ∧ vector A d x ∉ rows A d E := by
  obtain ⟨c,hc,z,x,hx,ne⟩ := h
  have l : rows A d E ≤ (contract c).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact LinearMap.mem_ker.mpr ((contract_vector hc _).trans (z y hy))
  exact ⟨x,hx,fun a => ne ((contract_vector hc _).symm.trans (LinearMap.mem_ker.mp (l a)))⟩

theorem detect_of_outside (hx : A.wt x = j) (ne : vector A d x ∉ rows A d E) :
    Detect A d E j := by
  classical
  obtain ⟨L,hn,zero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ne inferInstance
  let c (t : X) := if A.wt t ≤ d then L (Pi.single t 1) else 0
  have e (y : X) : A.apply c y = L (vector A d y) := by
    have u : ∑ t, vector A d y t • (Pi.single t 1 : X → K) = vector A d y := by
      ext t
      simp [sum_apply,Pi.single_apply,mul_ite]
    rw [← u,map_sum]
    apply sum_congr rfl
    intro t _
    by_cases h : A.wt t ≤ d <;> simp [vector,h,c]
  refine ⟨c,fun t h => by simp [c,not_le.mpr h],?_,x,hx,by rwa [e]⟩
  intro y hy
  have b := Submodule.mem_map_of_mem (f := L) (rows_mem A d hy)
  rwa [e,← Submodule.mem_bot (R := K),← zero]

theorem Detect.rank_lt (h : Detect A d E j) :
    rank A d E < rank A d (insert j E) := by
  obtain ⟨x,hx,ne⟩ := h.outside_rows
  have mem : A.wt x ∈ insert j E := by rw [hx]; exact Set.mem_insert _ _
  exact Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (rows_mono (Set.subset_insert _ _)) fun he => ne (he (rows_mem A d mem)))

theorem detect_iff : Detect A d E j ↔ rank A d E < rank A d (insert j E) := by
  refine ⟨Detect.rank_lt,fun h => ?_⟩
  by_contra no
  have le : rows A d (insert j E) ≤ rows A d E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    rcases Set.mem_insert_iff.mp hy with eq|a
    · by_contra ne
      exact no (detect_of_outside eq ne)
    exact rows_mem A d a
  exact h.not_ge (Submodule.finrank_mono le)

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
