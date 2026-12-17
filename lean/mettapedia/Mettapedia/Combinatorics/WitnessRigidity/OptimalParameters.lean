import Mettapedia.Combinatorics.WitnessRigidity.AffineParameters

/-!
# Exact minimum number of affine parameters

The dimension of the residual space is independent of the chosen
pivot. Adding the size of the pivot gives the affine dimension of
the support. Recovery by retaining physical bits attains this
dimension, even when the pivot must be retained.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}
variable {J : Type*} [Fintype J] {T : Finset ι}

/-- A reading of the pivot variables has zero sum in every cell
only if all its coefficients vanish. -/
theorem visible (p : Pivot f Y) (a : F × (Y → F))
    (h : evaluate f (fun j : Y => bit F j.val) a ∈ residualSpace f Y) : a = 0 := by
  obtain ⟨g,d,e⟩ := h
  have eq (y : Finset ι) (hy : y ⊆ Y) :
      a.1 + ∑ j : Y, bit F j.val y * a.2 j = 0 := by
    have z : face (f*g) Y y = 0 := d.zero y hy
    rw [e] at z
    apply (mul_eq_zero.mp (show face f Y y * (a.1 + ∑ j : Y, bit F j.val y * a.2 j) = 0
      from ?_)).resolve_left (p.face_ne hy)
    rw [← z,face,face,sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [evaluate_apply,← (mem_filter.mp hx).2]
    simp [bit]
  have z : a.1 = 0 := by simpa [bit] using eq ∅ (empty_subset _)
  apply Prod.ext z
  funext j
  have t := eq {j.val} (singleton_subset_iff.mpr j.property)
  simpa [z,bit,Subtype.val_inj,ite_mul] using t

theorem dimension (p : Pivot f Y) :
    finrank F (readings f) = 1 + (Y.card + finrank F (residualSpace f Y)) := by
  obtain ⟨T,_,hc,o⟩ := project p
  apply le_antisymm ((physical_upper o).trans (Nat.add_le_add_left hc _))
  let L := evaluate f (fun j : Y => bit F j.val)
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact visible p a (by change L a ∈ _; rw [ha]; exact Submodule.zero_mem _)
  have le : L.range ≤ readings f := below (fun _ => LinearForm.bit ..)
  have sub : residualSpace f Y ≤ readings f := by
    intro v hv
    obtain ⟨g,d,rfl⟩ := full f Y v hv
    exact ⟨_,d.linear,rfl⟩
  have eq : L.range ⊓ residualSpace f Y = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    obtain ⟨a,rfl⟩ := hu.1
    rw [visible p a hu.2,map_zero]
  have h := Submodule.finrank_sup_add_finrank_inf_eq L.range (residualSpace f Y)
  rw [eq,Submodule.finrank_eq_zero.mpr rfl,add_zero,LinearMap.finrank_range_of_inj inj,
    finrank_prod,finrank_self,finrank_pi,Fintype.card_coe,add_assoc] at h
  exact h ▸ Submodule.finrank_mono (sup_le le sub)

theorem minimum_parameters (p : Pivot f Y) (z : J → Finset ι → F)
    (param : ∀ i, ∃ c : F, ∃ b : J → F, ∀ x, f x ≠ 0 →
      bit F i x = c + ∑ j, z j x * b j) :
    Y.card + finrank F (residualSpace f Y) ≤ Fintype.card J := by
  have e := readings_upper z param
  rw [dimension p] at e
  omega

theorem minimum_coordinates (p : Pivot f Y) :
    ∃ T, Y ⊆ T ∧ T.card = Y.card + finrank F (residualSpace f Y) ∧ AffineProjection f T := by
  obtain ⟨T,sub,sz,o⟩ := project p
  have e := physical_upper o
  rw [dimension p] at e
  exact ⟨T,sub,by omega,o⟩

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
