import Mettapedia.Combinatorics.WitnessRigidity.InteriorMass

/-!
# Products of residuals with pivot bits

At order at least four every such product is orthogonal to the
residual space and centered on every label.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


noncomputable def products (Y : Finset ι) (V : Submodule F (Finset ι → F)) :=
  ⨆ i ∈ Y, V.map (cut F i true)

omit [Fintype ι] in
theorem product_inc (V : Submodule F (Finset ι → F)) (hi : i ∈ Y) :
    V.map (cut F i true) ≤ products Y V :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

omit [Fintype ι] in
theorem product_mem (hi : i ∈ Y) (hu : u ∈ V) :
    cut F i true u ∈ products Y V := product_inc V hi (Submodule.mem_map.mpr ⟨_,hu,rfl⟩)

theorem product_orthogonal (p : Pivot f Y) (big : 4 ≤ Y.card) :
    products Y (residualSpace f Y) ≤ orthogonalTo f Y ⊓ LinearMap.ker (masses Y) := by
  apply iSup_le
  intro i
  apply iSup_le
  intro hi
  rintro _ ⟨_,⟨g,d,rfl⟩,rfl⟩
  have o := order (p.lower.mul_linear d.linear) i true
  refine ⟨⟨fun x hx => ?_,fun h a => ?_⟩,LinearMap.mem_ker.mpr (funext fun y => ?_)⟩
  · have t : i ∈ x ∧ f x ≠ 0 ∧ g x ≠ 0 := by simpa [cut_apply,onSide] using hx
    exact mem_filter.mpr ⟨mem_univ _,t.2.1,nonempty_iff_ne_empty.mp ⟨i,mem_inter.mpr ⟨t.1,hi⟩⟩⟩
  · have v := o.mul_linear a.linear ∅ (by rw [card_empty]; omega)
    simp only [face,inter_empty,filter_true] at v
    exact v
  change face _ Y y = 0
  by_cases hy : y ⊆ Y
  · by_cases iy : i ∈ y
    · rw [← d.zero y hy]
      exact sum_congr rfl fun x hx => by
        have ix := (mem_inter.mp ((mem_filter.mp hx).2.symm ▸ iy : i ∈ x ∩ Y)).1
        simp [cut_apply,onSide,ix]
    exact sum_eq_zero fun x hx => by
      have off : i ∉ x := fun ix => iy ((mem_filter.mp hx).2 ▸ mem_inter.mpr ⟨ix,hi⟩)
      simp [cut_apply,onSide,off]
  exact face_zero_outside _ hy

theorem product_cost (p : Pivot f Y) (big : 4 ≤ Y.card) :
    (cell f Y ∅).card + (2^Y.card-1) + visibleRank f Y +
      finrank F (products Y (residualSpace f Y)) ≤ weight f := by
  have t := Submodule.finrank_mono (product_orthogonal p big)
  have := rank_nullity (orthogonalTo f Y) (masses Y)
  have := masses_rank p
  have := orthogonal_bound f Y
  have := outer_card f Y
  omega

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
