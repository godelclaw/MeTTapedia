import Mettapedia.Combinatorics.WitnessRigidity.ReachableRowsBinary

/-!
# Disjoint indicators in one nonzero coset

If the all-ones vector belongs to a subspace, a collection of disjoint
indicator vectors in the same exterior coset forces that many dimensions.
The diagonal test needs the number of indicators nonzero in the field.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
open Finset Matrix MvPolynomial PrimitiveRows WideMinors TightWeights ReachableRows
open scoped Classical

variable {r : ℕ} {σ K H I J : Type*}

variable [Field K] [Fintype H] {V : Submodule K (I → K)} {x : I → K}
  {S : H → Set I}

noncomputable def center (K : Type*) [Field K] (S : H → Set I) (j : H) :=
  (1 : I → K) + ∑ l, (flag K (S j) - flag K (S l))

theorem inside (one : 1 ∈ V) (same : ∀ j, x - flag K (S j) ∈ V) (j : H) :
    center K S j ∈ V := by
  refine V.add_mem one (Submodule.sum_mem _ (fun l _ => ?_))
  simpa only [sub_sub_sub_cancel_left] using V.sub_mem (same l) (same j)

theorem diagonal (K : Type*) [Field K]
    (apart : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {i : I} {j : H} (hit : i ∈ S j) (l : H) :
    center K S l i = if l = j then (Fintype.card H : K) else 0 := by
  have one (k : H) : flag K (S k) i = if k = j then 1 else 0 := by
    by_cases kj : k = j
    · simp [kj,flag,hit]
    have no : i ∉ S k := fun hi => Set.disjoint_left.mp (apart k j kj) hi hit
    simp [flag,kj,no]
  simp only [center,Pi.add_apply,Pi.one_apply,Finset.sum_apply,Pi.sub_apply,
    Finset.sum_sub_distrib,one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  by_cases e : l = j <;> simp [e,one]

theorem independent (out : x ∉ V)
    (same : ∀ j, x - flag K (S j) ∈ V)
    (apart : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (nz : (Fintype.card H : K) ≠ 0) :
    LinearIndependent K (center K S) := by
  rw [Fintype.linearIndependent_iff]
  intro c zero j
  have ne : (S j).Nonempty := by
    by_contra no
    apply out
    have eq : flag K (S j) = 0 := by
      funext i
      simp [flag,Set.not_nonempty_iff_eq_empty.mp no]
    simpa [eq] using same j
  obtain ⟨i,hi⟩ := ne
  have e := congrFun zero i
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,diagonal K apart hi,
    smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true] at e
  exact (mul_eq_zero.mp e).resolve_right nz

theorem projected [Fintype J] (f : J → I) (one : 1 ∈ V) (out : x ∉ V)
    (same : ∀ j, x - flag K (S j) ∈ V)
    (apart : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (nz : (Fintype.card H : K) ≠ 0)
    (sees : ∀ v ∈ V, (∀ j, v (f j) = 0) → v = 0) :
    Fintype.card H ≤ Fintype.card J := by
  have base := independent out same apart nz
  rw [Fintype.linearIndependent_iff] at base
  have li : LinearIndependent K (fun j => center K S j ∘ f) := by
    rw [Fintype.linearIndependent_iff]
    intro c zero
    refine base c ?_
    refine sees _ ?_ ?_
    · exact Submodule.sum_mem _ (fun j _ => V.smul_mem _ (inside one same j))
    intro j
    simpa only [Finset.sum_apply,Pi.smul_apply,Function.comp_apply,Pi.zero_apply] using
      congrFun zero j
  simpa only [Module.finrank_pi] using li.fintype_card_le_finrank

theorem dimension [Fintype I] (one : 1 ∈ V) (out : x ∉ V)
    (same : ∀ j, x - flag K (S j) ∈ V)
    (apart : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (nz : (Fintype.card H : K) ≠ 0) :
    Fintype.card H ≤ Module.finrank K V := by
  rw [← finrank_span_eq_card (independent out same apart nz)]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact inside one same j

end Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
