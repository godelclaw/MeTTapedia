import Mettapedia.Combinatorics.WitnessRigidity.ContinuationWeights
import Mettapedia.Combinatorics.WitnessRigidity.SevenQuarters
import Mettapedia.Combinatorics.WitnessRigidity.CoreProjection

/-!
# Projected widths and exact weights below seven quarters

Enlarge a prescribed pivot by exactly two coordinates when possible.
A lossless affine projection then gives a sparse quadratic in the
retained bits. When all physical outputs use a copy basis, the
forward recursion handles arbitrary independent weights directly.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace QuadraticCut

variable {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommSemiring R]
  {X Y S T x y : Finset ι} {i : ι} {f : Finset ι → F}

theorem projected_models (a : AffineProjection f S) :
    projection (models f) S = accepted (projected f S) S := by
  ext x
  simp only [projection,models,mem_image,mem_filter,mem_univ,true_and,
    accepted,mem_powerset,a.extension]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨inter_subset_right,z,hz,by simp [inter_assoc]⟩
  rintro ⟨sub,z,hz,e⟩
  exact ⟨z,hz,e.trans (inter_eq_left.mpr sub)⟩

theorem projected_card (a : AffineProjection f S) :
    (accepted (projected f S) S).card = weight f := by
  have inj : Set.InjOn (fun x => x ∩ S) (models f : Set (Finset ι)) :=
    fun x hx y hy => a.injective (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [← projected_models a,projection,card_image_of_injOn inj]
  rfl

theorem quadratic (p : Pivot f Y) (room : Y.card + 2 ≤ Fintype.card ι)
    (lt : 4 * weight f < 7 * 2^Y.card) :
    ∃ S, Y ⊆ S ∧ S.card = Y.card+2 ∧ AffineProjection f S ∧
      DegreeLE (projected f S) 2 ∧ sparse S (projected f S) := by
  obtain ⟨T,ht,hc,h⟩ := p.seven_quarters lt
  obtain ⟨S,hs,sz⟩ := exists_superset_card_eq hc room
  have a := h.enlarge hs
  refine ⟨S,ht.trans hs,sz,a,?_,?_⟩
  · exact ((p.lower.projected_cost _).mono (by omega : S.card - Y.card ≤ 2)).degree
  change 16 * (accepted (projected f S) S).card ≤ _
  rw [projected_card a,sz,pow_add]
  omega

theorem projected_width (p : Pivot f Y) (room : Y.card + 2 ≤ Fintype.card ι)
    (lt : 4 * weight f < 7 * 2^Y.card) :
    ∃ S, Y ⊆ S ∧ S.card = Y.card+2 ∧ AffineProjection f S ∧
      ∀ X ⊆ S, (continuations (projected f S) X (S \ X)).card ≤ 6561 := by
  obtain ⟨S,sub,sz,a,k,b⟩ := quadratic p room lt
  refine ⟨S,sub,sz,a,fun X hx => width sdiff_disjoint.symm k ?_⟩
  rwa [union_sdiff_of_subset hx]

theorem collected {g : Finset ι → F} (c : CopyBasis (models f) S)
    (a : projection (models f) S = accepted g S) :
    ∃ C, Uses C S ∧ ∀ w : ι → F → R, partition (models f) w =
      Output.offset C w 0 * ∑ s ∈ continuations g S ∅,
        stage g (Output.inputs C w) S ∅ s * (if s ∅ ≠ 0 then 1 else 0) := by
  obtain ⟨C,m,e⟩ := c.partition_eq (R := R)
  exact ⟨C,m,fun w => by rw [e,a,finish]⟩

end QuadraticCut

end Mettapedia.Combinatorics.WitnessRigidity
