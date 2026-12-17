import Mettapedia.Combinatorics.WitnessRigidity.BoundaryLeading

/-!
# Two kernels on a rectangle of restrictions

A direction lost on both light sides survives two extra orders in
the opposite corner. The sum of the kernels survives one extra order.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


abbrev box (i j : ι) (b c : Bool) := (cut F j c).comp (cut F i b)
abbrev lost (V : Submodule F (Finset ι → F)) (i : ι) (b : Bool) :=
  V ⊓ LinearMap.ker (cut F i b)

omit [Fintype ι] in
theorem box_apply (f : Finset ι → F) (i j : ι) (b c : Bool) :
    box i j b c f = cut F j c (cut F i b f) := rfl

omit [Fintype ι] in
theorem alive (h : cut F i b u = 0) : cut F i (!b) u = u :=
  fixed (by rw [Bool.not_not]; exact LinearMap.mem_ker.mpr h)

omit [Fintype ι] in
theorem from_lost (a : u ∈ lost V i b) (c : Bool) :
    box i j (!b) c u = cut F j c u := by
  rw [box_apply,alive (LinearMap.mem_ker.mp a.2)]

omit [Fintype ι] in
theorem from_other (a : u ∈ lost V j c) (b : Bool) :
    box i j b (!c) u = cut F i b u := by
  rw [box_apply,cut_comm,alive (LinearMap.mem_ker.mp a.2)]

omit [Fintype ι] in
theorem kern_sum (V : Submodule F (Finset ι → F)) (i j : ι) (b c : Bool) :
    lost V i b ⊔ lost V j c ≤ V ⊓ LinearMap.ker (box i j b c) := by
  apply sup_le
  · intro u hu
    exact ⟨hu.1,LinearMap.mem_ker.mpr (by rw [box_apply,LinearMap.mem_ker.mp hu.2,map_zero])⟩
  intro u hu
  exact ⟨hu.1,LinearMap.mem_ker.mpr (by rw [box_apply,cut_comm,LinearMap.mem_ker.mp hu.2,map_zero])⟩

theorem kern_inf (o : V ≤ vanishing ι F (n+1)) (i j : ι) (b c : Bool) :
    lost V i b ⊓ lost V j c ≤ level (V.map (box i j (!b) (!c))) (n+1) := by
  rintro u ⟨a,d⟩
  exact ⟨⟨u,a.1,by rw [from_lost a,alive (LinearMap.mem_ker.mp d.2)]⟩,o a.1⟩

theorem kern_map (o : V ≤ vanishing ι F (n+1)) (i j : ι) (b c : Bool) :
    (lost V i b ⊔ lost V j c).map (box i j (!b) (!c)) ≤
      level (V.map (box i j (!b) (!c))) n := by
  apply le_inf (Submodule.map_mono ((kern_sum ..).trans inf_le_left))
  rw [Submodule.map_sup]
  apply sup_le
  · rintro _ ⟨u,hu,rfl⟩
    rw [from_lost hu]
    exact order (o hu.1) j (!c)
  rintro _ ⟨u,hu,rfl⟩
  rw [from_other hu]
  exact order (o hu.1) i (!b)

theorem rectangle (p : Pivot f (insert i (insert j Y))) (hi : i ∉ insert j Y)
    (hj : j ∉ Y) (b c : Bool) :
    (residualSpace f (insert i (insert j Y))).map (box i j b c) =
      residualSpace (box i j b c f) Y := by
  rw [box,Submodule.map_comp,residual_cut p hi,residual_cut (branch_pivot p hi b) hj]
  rfl

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
