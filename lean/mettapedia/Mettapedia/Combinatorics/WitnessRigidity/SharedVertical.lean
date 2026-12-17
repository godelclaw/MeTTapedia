import Mettapedia.Combinatorics.WitnessRigidity.SharedRank
import Mettapedia.Combinatorics.WitnessRigidity.LiftPairBound

/-!
# What disappears on quotienting by the mixed image

The vertical lines at different sites are independent. Yet all their
pairings inside the site vanish in the quotient by the mixed image.
This happens even for an exact system with unique witnesses.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift.Shared

variable {I : Type*} [DecidableEq I] {i : I} {p u : Input I}

def axis (i : I) : Input I := (0,0,Pi.single i 2,1)

theorem axis_mem (i : I) : axis i ∈ site i := by
  have a : one i 1 0 ∈ site i :=
    Submodule.subset_span ⟨_,_,one_ne_zero,rfl⟩
  have b : one i (-1) 0 ∈ site i :=
    Submodule.subset_span ⟨_,_,neg_ne_zero.mpr one_ne_zero,rfl⟩
  have h : -(one i 1 0 + one i (-1) 0) = axis i := by
    ext j <;> simp [axis,one,Pi.single_apply,twice]
    split <;> simp
  rw [← h]
  exact (site i).neg_mem ((site i).add_mem a b)

theorem site_constraint (h : p ∈ site i) :
    p.2.2.1 = p.2.2.2 • (Pi.single i 2 : Vec I) := by
  induction h using Submodule.span_induction with
  | mem p h => obtain ⟨a,b,_,rfl⟩ := h; simp [one]
  | zero => simp
  | add _ _ _ _ h g => simp [h,g,add_smul]
  | smul t u _ h => simp [h,mul_smul]

theorem line (h : p ∈ site i) (x : p.1 = 0) (y : p.2.1 = 0) :
    p = p.2.2.2 • axis i := by
  exact Prod.ext (by simp [axis,x]) (Prod.ext (by simp [axis,y])
    (Prod.ext (site_constraint h) (by simp [axis])))

variable [Fintype I]

theorem independent {c : Vec I} (e : ∑ i, c i • axis i = 0) : c = 0 := by
  ext i
  have h := congrArg (fun t : Input I => t.2.2.1 i) e
  have nz : (2:F) ≠ 0 := by decide
  simpa [axis,Prod.snd_sum,Prod.fst_sum,sum_apply,Pi.single_apply,mul_ite,nz] using h

theorem internal (size : 3 ≤ Fintype.card I) (h : p ∈ site i) (x : p.1 = 0) (y : p.2.1 = 0)
    (hu : u ∈ site i) : polar system p u ∈ mixed I := by
  have f : p ∈ Submodule.span F {axis i} :=
    Submodule.mem_span_singleton.mpr ⟨_,(line h x y).symm⟩
  apply span_polar quadratic (A := {axis i}) (B := letters i) _ f hu
  rintro _ rfl _ ⟨a,b,_,rfl⟩
  rw [mixed_eq size]
  apply LinearMap.mem_range.mpr
  refine ⟨((polar system (axis i) (one i a b)).1,(polar system (axis i) (one i a b)).2.1),
    Prod.ext rfl (Prod.ext rfl ?_)⟩
  rw [bilinear]
  simp [pack,axis,one,sum_add_distrib]
  decide

omit [DecidableEq I] in
theorem auxiliary :
    finrank F (Vec I × F) = Fintype.card I + 1 := by rw [finrank_prod,finrank_pi,finrank_self]

end Mettapedia.Combinatorics.WitnessRigidity.Lift.Shared
