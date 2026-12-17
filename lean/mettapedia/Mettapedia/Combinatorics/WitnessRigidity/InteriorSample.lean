import Mettapedia.Combinatorics.WitnessRigidity.InteriorCells

/-!
# A basis of samples from high-weight labels
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


noncomputable abbrev seen (Y : Finset ι) (V : Submodule F (Finset ι → F)) := V.map (outside Y)
noncomputable abbrev hidden (Y : Finset ι) (V : Submodule F (Finset ι → F)) :=
  V ⊓ LinearMap.ker (outside Y)

noncomputable def visibleRank (f : Finset ι → F) (Y : Finset ι) :=
  finrank F (seen Y (residualSpace f Y))
noncomputable def countAt (V : Submodule F (Finset ι → F)) (i : ι) :=
  finrank F (V.map (cut F i true))

structure HighSample (V : Submodule F (Finset ι → F)) (Y : Finset ι)
    (D : Finset (Finset ι)) : Prop where
  high : D ⊆ topSet Y
  can : ∀ a : D → F, ∃ u ∈ V, ∀ x : D, u x = a x
  size : D.card = finrank F (seen Y V)

variable {D : Finset (Finset ι)}

theorem sample_high (p : Pivot f Y) (h : Visible f Y) (big : 4 ≤ Y.card) :
    ∃ D, HighSample (residualSpace f Y) Y D := by
  let V := residualSpace f Y
  let P := fun x => x ∈ topSet Y
  let U := V.map (keep P)
  obtain ⟨D,s,z⟩ := samples U
  obtain ⟨size,r⟩ := interpolate_sample z s
  have sub : D ⊆ topSet Y := by
    intro x hx
    obtain ⟨_,⟨u,_,rfl⟩,e⟩ := r (fun _ => 1)
    exact (keep_ne.mp ((e ⟨x,hx⟩).trans_ne one_ne_zero)).1
  refine ⟨D,sub,fun a => ?_,?_⟩
  · obtain ⟨_,⟨u,hu,rfl⟩,e⟩ := r a
    refine ⟨u,hu,fun x => ?_⟩
    exact (keep_eq (P := P) (u := u) (sub x.property)).symm.trans (e x)
  have k : V ⊓ LinearMap.ker (keep P) = hidden Y V := by
    ext u
    simp only [hidden,Submodule.mem_inf,LinearMap.mem_ker]
    refine and_congr_right (fun hu => ⟨fun a => top_detects p h hu ?_,fun a => ?_⟩)
    · intro x hx
      exact (keep_eq (P := P) (u := u) hx).symm.trans (congrFun a x)
    ext x
    by_cases v : P x
    · have l := (mem_filter.mp (show x ∈ topSet Y from v)).2
      have ne : x ∩ Y ≠ ∅ := by intro d; rw [d,card_empty] at l; omega
      exact (keep_eq v).trans ((keep_eq (P := fun x => x ∩ Y ≠ ∅) ne).symm.trans (congrFun a x))
    exact keep_off v
  have e := rank_nullity V (keep P)
  rw [k] at e
  have t := rank_nullity V (outside Y)
  rw [size]
  change finrank F U + finrank F (hidden Y V) = _ at e
  change finrank F (seen Y V) + finrank F (hidden Y V) = _ at t
  change finrank F U = finrank F (seen Y V)
  omega

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
