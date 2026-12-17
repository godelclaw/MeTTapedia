import Mettapedia.Combinatorics.WitnessRigidity.LiftSliceBound

/-!
# Sites occurring in linear dependencies

A vector in a dependence lies in the span of the other participating
vectors. Deleting all the sites outside the union of such supports
therefore preserves every dependence. The deleted sites are independent.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {I Z : Type*} [Fintype I] [AddCommGroup Z] [Module F Z] {u : I → Z}

def participating (u : I → Z) : Set I :=
  {i | ∃ f : Vec I, ∑ j, f j • u j = 0 ∧ f i ≠ 0}

def Redundant (u : I → Z) (R : Set I) :=
  ∀ i ∈ R, u i ∈ Submodule.span F (u '' {j | j ∈ R ∧ j ≠ i})

theorem participating_redundant (u : I → Z) : Redundant u (participating u) := by
  classical
  rintro i ⟨f,eq,hi⟩
  let S := Submodule.span F (u '' {j | j ∈ participating u ∧ j ≠ i})
  have m : ∑ j ∈ univ.erase i, f j • u j ∈ S := by
    refine S.sum_mem fun j hj => ?_
    by_cases h : f j = 0
    · simp [h]
    exact S.smul_mem _ (Submodule.subset_span
      ⟨j,⟨⟨f,eq,h⟩,(mem_erase.mp hj).1⟩,rfl⟩)
  rw [← add_sum_erase _ _ (mem_univ i)] at eq
  have v := S.neg_mem m
  rw [← eq_neg_of_add_eq_zero_left eq] at v
  simpa only [smul_smul,inv_mul_cancel₀ hi,one_smul] using S.smul_mem (f i)⁻¹ v

theorem outside_independent [DecidablePred (fun i => i ∉ participating u)] :
    LinearIndependent F (fun i : {j // j ∉ participating u} => u i.val) := by
  classical
  let R (i) := i ∉ participating u
  refine Fintype.linearIndependent_iff.mpr fun f eq i => ?_
  by_contra ne
  let g : Vec I := fun j => if e : R j then f ⟨j,e⟩ else 0
  have zero : ∑ j, g j • u j = 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype R]
    have e : ∑ j : {i // R i}, g j • u j.val = 0 := by
      have w (j : {i // R i}) : g j = f j := dite_eq_left j.property
      simp_rw [w]
      exact eq
    rw [e,zero_add]
    exact sum_eq_zero fun j _ => by simp [g,j.property]
  exact i.property ⟨g,zero,by unfold g; rw [dite_eq_left (show R i from i.property)]; exact ne⟩

theorem participating_count [Module.Finite F Z] (u : I → Z) [Fintype (participating u)] :
    Fintype.card I ≤ Fintype.card (participating u) + finrank F Z := by
  classical
  have h := (outside_independent (u := u)).fintype_card_le_finrank
  have e : Fintype.card {i // i ∉ participating u} =
      Fintype.card I - Fintype.card (participating u) :=
    Fintype.card_subtype_compl (fun i => i ∈ participating u)
  rw [e] at h
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Lift
