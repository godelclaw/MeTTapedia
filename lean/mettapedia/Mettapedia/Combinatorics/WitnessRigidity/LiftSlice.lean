import Mettapedia.Combinatorics.WitnessRigidity.LiftCenter

/-!
# An affine extension criterion for independent increments

Fix some sites R and freeze all other inputs. Suppose the vertical
polar is constant on each such slice. At each selected site i, ask
that within each slice the good graph points affinely span the bad
ones. On the full graph also ask that the points with x i = 0 span
the vertical space. These conditions suffice to identify the response
of each midpoint on the whole graph.
-/

open Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {I Z Y : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  {q : Point I Z → Y} {h : Vec I → Z} {R : Set I} {i : I} {u : Point I Z} {d : Z}

def GoodSpan (h : Vec I → Z) (R : Set I) (i : I) : Prop :=
  ∀ x : Vec I, x i = 0 → ∃ y : Vec I, y i ≠ 0 ∧ (∀ j, j ∉ R → x j = y j) ∧
    graphPt h x - graphPt h y ∈ Submodule.span F
      ((fun z => graphPt h z - graphPt h y) '' {z | z i ≠ 0 ∧ ∀ j, j ∉ R → x j = z j})

def BadSpan (h : Vec I → Z) (i : I) : Prop :=
  ∀ z, vertical I Z z ∈ Submodule.span F (graphPt h '' {x | x i = 0})

theorem BadSpan.spans (bad : BadSpan h i) : Spanning h := by
  intro z
  exact (Submodule.span_mono (Set.image_subset_range _ _)) (bad z)

structure SliceTest (q : Point I Z → Y) (h : Vec I → Z) (R : Set I)
    (i : I) (u : Point I Z) (d : Z) : Prop where
  quad : Quadratic q
  origin : h 0 = 0
  inv : Invariant q h R
  good : GoodSpan h R i
  bad : BadSpan h i
  test : ∀ x, x i ≠ 0 ↔
    EitherSign (testValue q h u (vertical I Z d) x) (testSlope q h u (vertical I Z d) x)

namespace SliceTest

variable (p : SliceTest q h R i u d)
include p

theorem vanishes (x : Vec I) (no : x i = 0) : testValue q h u (vertical I Z d) x = 0 := by
  let v := vertical I Z d
  let S := F ∙ testSlope q h u v x
  have yes (z : Vec I) (hz : z i ≠ 0) (same : ∀ j, j ∉ R → x j = z j) :
      testValue q h u v z ∈ S := by
    have eq : testSlope q h u v x = testSlope q h u v z := by
      unfold testSlope
      rw [slope_move p.quad,slope_move p.quad v (graphPt h z)]
      unfold slope v
      rw [p.inv x z same d]
    unfold S
    rw [eq]
    exact ((p.test z).mp hz).mem
  obtain ⟨y,hy,same,mem⟩ := p.good x no
  have andY := yes y hy same
  have sub : Submodule.span F ((fun z => graphPt h z - graphPt h y) ''
      {z | z i ≠ 0 ∧ ∀ j, j ∉ R → x j = z j}) ≤ S.comap (p.quad.lin u) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z,⟨hz,s⟩,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,map_sub]
    simpa only [testValue,Quadratic.lin_apply,add_sub_add_left_eq_sub] using S.sub_mem (yes z hz s) andY
  have m := sub mem
  rw [Submodule.mem_comap,map_sub] at m
  have a : testValue q h u v x ∈ S := by
    have e : testValue q h u v x - testValue q h u v y ∈ S := by
      simpa only [testValue,Quadratic.lin_apply,add_sub_add_left_eq_sub] using m
    simpa only [sub_add_cancel] using S.add_mem e andY
  by_contra ne
  exact (p.test x).mpr (sign_of_mem ne a) no

theorem at_origin : q u = polar q (vertical I Z d) (vertical I Z d) := by
  have t := p.vanishes 0 rfl
  have e : graphPt h 0 = 0 := by unfold graphPt; rw [p.origin]; rfl
  rw [testValue,e,show polar q u 0 = 0 by simp [polar],add_zero] at t
  exact sub_eq_zero.mp t

theorem off (x : Vec I) (hx : x i = 0) : polar q u (graphPt h x) = 0 := by
  simpa only [testValue,p.at_origin,sub_self,zero_add] using p.vanishes x hx

theorem vertical_zero (z : Z) : polar q u (vertical I Z z) = 0 := by
  have sub : Submodule.span F (graphPt h '' {x | x i = 0}) ≤ (p.quad.lin u).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact LinearMap.mem_ker.mpr (p.off x hx)
  exact LinearMap.mem_ker.mp (sub (p.bad z))

variable [DecidableEq I]

def coeff (q : Point I Z → Y) (i : I) (u : Point I Z) :=
  polar q u (Pi.single i 1,0,0)

theorem read (x : Vec I) : polar q u (graphPt h x) = x i • coeff q i u := by
  let y := x - x i • Pi.single i (1:F)
  have no : y i = 0 := by simp [y]
  have e : graphPt h x = graphPt h y + vertical I Z (h x - h y) +
      x i • (Pi.single i 1,0,0) := by
    ext <;> simp [graphPt,y,vertical]
  rw [e,p.quad,p.quad,p.off _ no,p.vertical_zero,zero_add,zero_add]
  exact map_smul (p.quad.lin u) _ _

theorem signs (inside : i ∈ R) (x : Vec I) :
    EitherSign (slope q (vertical I Z d) (graphPt h x)) (coeff q i u) := by
  let y := Function.update x i 1
  have y1 : y i = 1 := by simp [y]
  have s := (p.test y).mp (by simp [y])
  have same (j) (hj : j ∉ R) : y j = x j :=
    Function.update_of_ne (by rintro rfl; contradiction) ..
  rw [testValue,p.at_origin,sub_self,zero_add,p.read,y1,one_smul,
    testSlope,slope_move p.quad,symmetric _ u,p.vertical_zero,add_zero] at s
  unfold slope at s
  rw [p.inv _ _ same d] at s
  exact s.flip

theorem along (inside : i ∈ R) (z : Z) :
    polar q (vertical I Z d) (vertical I Z z) ∈ F ∙ coeff q i u := by
  apply p.bad.spans.extend p.quad
  intro x
  have e : graphPt h 0 = 0 := by unfold graphPt; rw [p.origin]; rfl
  have m := (p.signs inside 0).mem
  rw [e,slope_zero] at m
  simpa only [slope,add_sub_cancel_left] using
    (F ∙ coeff q i u).sub_mem (p.signs inside x).mem m

end SliceTest
end Mettapedia.Combinatorics.WitnessRigidity.Lift
