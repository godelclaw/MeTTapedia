import Mettapedia.Combinatorics.WitnessRigidity.LiftDependence

/-!
# Separable coordinates imply the two span conditions

A coordinate is separable if its contribution is independent of the
other coordinates. Terms supported entirely outside R are unrestricted.
The vertical sum of the two opposite lifts measures the nonlinear
part of each coordinate's contribution.
-/

open Finset Function
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {I Z Y : Type*} [DecidableEq I] [AddCommGroup Y] [Module F Y] [AddCommGroup Z]
  [Module F Z] {q : Point I Z → Y} {h : Vec I → Z} {R : Set I} {i : I}

def SeparableAt (h : Vec I → Z) (i : I) :=
  ∀ x : Vec I, ∀ t : F, h (update x i t) = h (update x i 0) + h (Pi.single i t)

def bend (h : Vec I → Z) (i : I) := h (Pi.single i 1) + h (Pi.single i (-1))

omit [Module F Z] in
theorem bend_eq (h : Vec I → Z) (i : I) :
    graphPt h (Pi.single i 1) + graphPt h (Pi.single i (-1)) = (0,0,bend h i) := by
  ext j <;> simp [graphPt,bend,Pi.single_apply]
  split <;> simp

theorem bend_spans (span : Submodule.span F (Set.range (bend h)) = ⊤) : Spanning h := by
  let S := Submodule.span F (Set.range (graphPt h))
  have sub : Submodule.span F (Set.range (bend h)) ≤ S.comap (vertical I Z) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change (0,0,bend h i) ∈ S
    rw [← bend_eq]
    exact S.add_mem (Submodule.subset_span (Set.mem_range_self _))
      (Submodule.subset_span (Set.mem_range_self _))
  rw [span] at sub
  exact fun z => sub (Submodule.mem_top : z ∈ (⊤ : Submodule F Z))

namespace SeparableAt

variable (s : SeparableAt h i)
include s

omit [Module F Z] in
theorem point (x : Vec I) (t : F) :
    graphPt h (update x i t) = graphPt h (update x i 0) + graphPt h (Pi.single i t) := by
  ext j <;> simp [graphPt,s x t,Pi.single_apply,update_apply]
  split <;> simp

omit [Module F Z] in
theorem split (x : Vec I) :
    graphPt h x = graphPt h (update x i 0) + graphPt h (Pi.single i (x i)) := by
  simpa using s.point x (x i)

theorem cycle (x : Vec I) : graphPt h (update x i 0) + graphPt h (update x i 1) +
    graphPt h (update x i (-1)) = vertical I Z (bend h i) := by
  rw [s.point x 1,s.point x (-1)]
  calc
    _ = graphPt h (update x i 0) + graphPt h (update x i 0) + graphPt h (update x i 0) +
        (graphPt h (Pi.single i 1) + graphPt h (Pi.single i (-1))) := by abel
    _ = _ := by rw [triple,zero_add,bend_eq]; rfl

theorem good (all : ∀ j ∈ R, SeparableAt h j) (hi : i ∈ R)
    (red : Redundant (bend h) R) : GoodSpan h R i := by
  intro x hx
  let y := update x i 1
  let S := Submodule.span F ((fun z => graphPt h z - graphPt h y) ''
    {z | z i ≠ 0 ∧ ∀ j, j ∉ R → x j = z j})
  have same (j) (hj : j ∉ R) : x j = y j := (update_of_ne (by rintro rfl; contradiction) ..).symm
  have one : y i = 1 := update_self ..
  refine ⟨y,by simp [one],same,?_⟩
  have sub : Submodule.span F (bend h '' {j | j ∈ R ∧ j ≠ i}) ≤ S.comap (vertical I Z) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,⟨hj,ne⟩,rfl⟩
    have d (t : F) : graphPt h (update y j t) - graphPt h y ∈ S := by
      refine Submodule.subset_span ⟨_,⟨?_,?_⟩,rfl⟩
      · simp [update_of_ne ne.symm,one]
      intro k hk
      rw [update_of_ne (show k ≠ j by rintro rfl; contradiction),same k hk]
    have w := S.add_mem (S.add_mem (d 0) (d 1)) (d (-1))
    rw [SetLike.mem_coe,Submodule.mem_comap,← (all j hj).cycle y]
    convert w using 1
    conv_lhs => rw [← sub_zero (_ + _ + _),← triple (graphPt h y)]
    abel
  have m : vertical I Z (bend h i) ∈ S := sub (red i hi)
  have w : graphPt h (update x i (-1)) - graphPt h y ∈ S := by
    refine Submodule.subset_span ⟨_,⟨by simp,?_⟩,rfl⟩
    intro k hk
    rw [update_of_ne (show k ≠ i by rintro rfl; contradiction)]
  rw [← s.cycle x,← hx,update_eq_self] at m
  have e : graphPt h x - graphPt h y =
      graphPt h x + graphPt h y + graphPt h (update x i (-1)) -
        (graphPt h (update x i (-1)) - graphPt h y) := by
    conv_lhs => rw [sub_eq_add_neg,← twice]
    abel
  rw [e]
  exact S.sub_mem m w

theorem bad (sp : Spanning h) (hi : i ∈ R) (red : Redundant (bend h) R) : BadSpan h i := by
  let S := Submodule.span F (graphPt h '' {x | x i = 0})
  have zero (x : Vec I) (z : x i = 0) : graphPt h x ∈ S :=
    Submodule.subset_span ⟨_,z,rfl⟩
  have sub : Submodule.span F (bend h '' {j | j ∈ R ∧ j ≠ i}) ≤ S.comap (vertical I Z) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,⟨_,ne⟩,rfl⟩
    change (0,0,bend h j) ∈ S
    rw [← bend_eq]
    exact S.add_mem (zero _ (by simp [ne.symm])) (zero _ (by simp [ne.symm]))
  have m : (0,0,bend h i) ∈ S := sub (red i hi)
  rw [← bend_eq] at m
  let L : Point I Z →ₗ[F] Point I Z := {
    toFun := fun v => v - v.1 i • graphPt h (Pi.single i 1)
    map_add' := by intros; simp [add_smul]; abel
    map_smul' := by intros; simp [smul_sub,mul_smul] }
  have e : Submodule.span F (Set.range (graphPt h)) ≤ S.comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    change graphPt h x - x i • graphPt h (Pi.single i 1) ∈ S
    rw [s.split x,add_sub_assoc]
    refine S.add_mem (zero _ (update_self ..)) ?_
    have t : ∀ a : F, a = 0 ∨ a = 1 ∨ a = -1 := by decide
    rcases t (x i) with h0|h1|hn
    · rw [h0,zero_smul,sub_zero]
      exact zero _ (by simp)
    · rw [h1,one_smul,sub_self]; exact S.zero_mem
    rw [hn,neg_smul,one_smul,sub_neg_eq_add,add_comm]
    exact m
  intro z
  have t : L (vertical I Z z) ∈ S := e (sp z)
  simpa [L,vertical] using t

end SeparableAt
end Mettapedia.Combinatorics.WitnessRigidity.Lift
