import Mettapedia.Combinatorics.WitnessRigidity.InteriorProducts

/-!
# Independent samples on every sublabel
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


variable {D : Finset (Finset ι)}

theorem Saturated.propagate (a : Saturated (residualSpace f Y) Y D)
    (p : Pivot f Y) (h : Visible f Y) (hu : u ∈ residualSpace f Y)
    (z : sliceAt Y y u = 0) (hd : x ∈ D) (sub : y ⊆ x ∩ Y) : u x = 0 := by
  have off (w) (e : w ∩ Y = y) : u w = 0 :=
    (keep_eq (P := fun w => w ∩ Y = y) e).symm.trans (congrFun z w)
  have size := a.pair x hd
  have t := a.pair_zero p hu inter_subset_right size sub off
  obtain ⟨g,c,e⟩ := full f Y _ hu
  have q : face u Y (x ∩ Y) = 0 := e ▸ c.zero _ inter_subset_right
  by_contra v
  have ne : x ∩ Y ≠ ∅ := by intro w; simp [w] at size
  exact (h _ inter_subset_right ne).not_gt (room_order p inter_subset_right hu
    (order_two_of_bits q t) (card_pos.mpr ⟨x,mem_cell.mpr ⟨v,rfl⟩⟩))

theorem center_room (p : Pivot f Y) (hy : y ⊆ Y) :
    finrank F ((residualSpace f Y).map (sliceAt Y y)) < (cell f Y y).card := by
  have inc : (residualSpace f Y).map (sliceAt Y y) < (readings f).map (sliceAt Y y) := by
    refine lt_of_le_not_ge (Submodule.map_mono ?_) ?_
    · rintro u ⟨g,c,e⟩
      exact ⟨g,c.linear,e⟩
    intro w
    have mem : f ∈ readings f := ⟨1,LinearForm.const 1,mul_one _⟩
    obtain ⟨_,⟨g,c,rfl⟩,e⟩ := w (Submodule.mem_map.mpr ⟨_,mem,rfl⟩)
    have v : face (f*g) Y y = face f Y y := by
      apply sum_congr rfl
      intro x hx
      have l := (mem_filter.mp hx).2
      simpa [sliceAt,keep,l] using congrFun e x
    exact p.face_ne hy (v.symm.trans (c.zero _ hy))
  refine lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt inc) (Carries.rank ?_)
  rintro _ ⟨_,⟨g,l,rfl⟩,rfl⟩ x nz
  have t := keep_ne.mp nz
  exact mem_cell.mpr ⟨left_ne_zero_of_mul t.2,t.1⟩

theorem Saturated.places (a : Saturated (residualSpace f Y) Y D)
    (p : Pivot f Y) (h : Visible f Y) (hy : y ⊆ Y) :
    (D.filter (fun x => y ⊆ x ∩ Y)).card + 1 ≤ (cell f Y y).card := by
  let S := D.filter (fun x => y ⊆ x ∩ Y)
  let L : (Finset ι → F) →ₗ[F] (S → F) := LinearMap.funLeft F F Subtype.val
  let V := residualSpace f Y
  have sur : V.map L = ⊤ := by
    apply top_unique
    intro w _
    obtain ⟨u,hu,e⟩ := a.can (fun d => if ht : d.val ∈ S then w ⟨d.val,ht⟩ else 0)
    refine ⟨u,hu,funext fun d => ?_⟩
    exact (e ⟨d.val,(mem_filter.mp d.property).1⟩).trans (dite_eq_left d.property)
  have inc : V ⊓ LinearMap.ker (sliceAt Y y) ≤ V ⊓ LinearMap.ker L := by
    intro u hu
    refine ⟨hu.1,LinearMap.mem_ker.mpr (funext fun d => ?_)⟩
    obtain ⟨hd,e⟩ := mem_filter.mp d.property
    exact a.propagate p h hu.1 (LinearMap.mem_ker.mp hu.2) hd e
  have d := rank_nullity V L
  rw [sur,finrank_top,finrank_pi,Fintype.card_coe] at d
  have := rank_nullity V (sliceAt Y y)
  have := Submodule.finrank_mono inc
  have w : finrank F (V.map (sliceAt Y y)) < (cell f Y y).card := center_room p hy
  change S.card + 1 ≤ _
  omega

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
