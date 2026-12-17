import Mettapedia.Combinatorics.WitnessRigidity.BitRestriction
import Mettapedia.Combinatorics.WitnessRigidity.Affine

/-!
# Generating a space by implications on columns

A closed subspace containing any ordinary column in a block also
contains that block's distinguished column. A seed generates the
ambient space by span and these implications. Lifting a seed from
a quotient costs at most the dimension of the kernel, and costs
nothing extra if every closed subspace contains the kernel.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

variable {V B J : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
  {a : B → J → V} {i : J} {U : Submodule F V}

def Closed (a : B → J → V) (i : J) (W : Submodule F V) :=
  ∀ b j, j ≠ i → a b j ∈ W → a b i ∈ W

def Generates (a : B → J → V) (i : J) (D : Submodule F V) :=
  ∀ W : Submodule F V, D ≤ W → Closed a i W → W = ⊤

omit [Module.Finite F V] in
theorem Closed.project {W : Submodule F V} (h : Closed a i W) (incl : U ≤ W) :
    Closed (fun b j => U.mkQ (a b j)) i (W.map U.mkQ) := by
  have e (v) : U.mkQ v ∈ W.map U.mkQ ↔ v ∈ W := by
    change v ∈ (W.map U.mkQ).comap U.mkQ ↔ v ∈ W
    rw [Submodule.comap_map_mkQ,sup_eq_right.mpr incl]
  exact fun b j ne m => (e _).mpr (h b j ne ((e _).mp m))

variable {D : Submodule F (V ⧸ U)}

omit [Module.Finite F V] in
theorem Generates.pull (h : Generates (fun b j => U.mkQ (a b j)) i D) :
    Generates a i (D.comap U.mkQ) := by
  intro W incl hw
  have sub : U ≤ W := by
    apply le_trans _ incl
    intro v hv
    change U.mkQ v ∈ D
    rw [show U.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero U).mpr hv]
    exact D.zero_mem
  have proj := Submodule.map_mono (f := U.mkQ) incl
  rw [Submodule.map_comap_eq_of_surjective U.mkQ_surjective] at proj
  have eq := h _ proj (hw.project sub)
  rwa [Submodule.map_mkQ_eq_top,sup_eq_right.mpr sub] at eq

theorem Generates.lift (h : Generates (fun b j => U.mkQ (a b j)) i D)
    (free : ∀ W, Closed a i W → U ≤ W) :
    ∃ T : Submodule F V, Generates a i T ∧ finrank F T ≤ finrank F D := by
  obtain ⟨g,eq⟩ := LinearMap.exists_rightInverse_of_surjective U.mkQ
    (LinearMap.range_eq_top.mpr U.mkQ_surjective)
  refine ⟨D.map g,?_,Submodule.finrank_map_le _ _⟩
  intro W incl hw
  apply h.pull W _ hw
  have le := Submodule.map_mono (f := U.mkQ) incl
  rw [← Submodule.map_comp,eq,Submodule.map_id] at le
  have sub := Submodule.comap_mono (f := U.mkQ) le
  rwa [Submodule.comap_map_mkQ,sup_eq_right.mpr (free W hw)] at sub

theorem pull_rank (U : Submodule F V) (D : Submodule F (V ⧸ U)) :
    finrank F (D.comap U.mkQ) ≤ finrank F D + finrank F U := by
  have r := Filtration.rank_nullity (D.comap U.mkQ) U.mkQ
  rw [Submodule.map_comap_eq_of_surjective U.mkQ_surjective,Submodule.ker_mkQ] at r
  have := Submodule.finrank_mono (show D.comap U.mkQ ⊓ U ≤ U from inf_le_right)
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
