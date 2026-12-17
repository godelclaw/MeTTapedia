import Mettapedia.Combinatorics.WitnessRigidity.LiftDiagonal

/-!
# Independence from a common mask

If separate unit tests read the corresponding x coordinates on the
graph, ask for a mask containing all these sites. A dependence lets
us shift one required coordinate to zero at fixed displacement from
the graph, provided the vertical polar is unchanged.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

variable {I Y Z : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  {q : Point I Z → Y} {h : Vec I → Z} {R : Set I}

def graphPt (h : Vec I → Z) (x : Vec I) : Point I Z := (x,0,h x)

def Spanning (h : Vec I → Z) : Prop :=
  ∀ z, vertical I Z z ∈ Submodule.span F (Set.range (graphPt h))

def Invariant (q : Point I Z → Y) (h : Vec I → Z) (R : Set I) : Prop :=
  ∀ x x' : Vec I, (∀ i, i ∉ R → x i = x' i) → ∀ z,
    polar q (vertical I Z z) (graphPt h x) = polar q (vertical I Z z) (graphPt h x')

theorem Spanning.extend (p : Spanning h) (g : Quadratic q) (u : Point I Z)
    (S : Submodule F Y) (inS : ∀ x, polar q u (graphPt h x) ∈ S) (z : Z) :
    polar q u (vertical I Z z) ∈ S := by
  have e : Submodule.span F (Set.range (graphPt h)) ≤ S.comap (g.lin u) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    exact inS x
  exact e (p z)

theorem Spanning.zero_of_read (p : Spanning h) (g : Quadratic q)
    (u : Point I Z) (i : I) (b : Y) (read : ∀ x, polar q u (graphPt h x) = x i • b)
    (z : Z) : polar q u (vertical I Z z) = 0 := by
  let L : Point I Z →ₗ[F] Y := {
    toFun := fun v => v.1 i • b
    map_add' := by intros; simp [add_smul]
    map_smul' := by intros; simp [mul_smul] }
  have e : Submodule.span F (Set.range (graphPt h)) ≤ (g.lin u - L).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (read x))
  have a := sub_eq_zero.mp (LinearMap.mem_ker.mp (e (p z)))
  simpa [L,vertical] using a

variable [DecidableEq I]

def centre (i : I) (z : Z) : Point I Z := (0,Pi.single i 1,z)

theorem joint_mask [Fintype R] (quad : Quadratic q) (proj : Exact q)
    (base : ∀ x, q (graphPt h x) = 0) (inv : Invariant q h R)
    (c : R → Z) (b : R → Y)
    (read : ∀ (i : R) x, polar q (centre i.val (c i)) (graphPt h x) = x i • b i) :
    LinearIndependent F b := by
  classical
  let U := ∑ i : R, centre i.val (c i)
  have hits (i : R) : U.2.1 i = 1 := by
    simp [U,centre,Prod.snd_sum,Prod.fst_sum,sum_apply,Pi.single_apply,Subtype.val_inj]
  have at_mask (x : Vec I) (z : Z) :
      polar q (U + vertical I Z z) (graphPt h x) =
        (∑ i : R, x i • b i) + polar q (vertical I Z z) (graphPt h x) := by
    rw [quad.left,symmetric]
    congr 1
    change quad.lin (graphPt h x) (∑ i : R, centre i.val (c i)) = _
    rw [map_sum]
    exact sum_congr rfl fun i _ => (symmetric ..).trans (read i x)
  refine Fintype.linearIndependent_iff.mpr fun f rel j => ?_
  by_contra ne
  let x : Vec I := fun i => if m : i ∈ R then
    (if f ⟨i,m⟩ = 0 then 1 else -f ⟨i,m⟩) else 1
  let w : Vec I := fun i => if m : i ∈ R then f ⟨i,m⟩ else 0
  have xnz (i) : x i ≠ 0 := by
    unfold x
    split_ifs <;> simp_all only [ne_eq,neg_eq_zero,not_false_eq_true,one_ne_zero]
  obtain ⟨t,ok⟩ := (proj x U.2.1).mpr (fun i z => False.elim (xnz i z))
  let z := t - U.2.2 - h x
  have u : U.1 = 0 := by simp [U,centre,Prod.fst_sum]
  have eq (a : Vec I) : graphPt h a + (U + vertical I Z z) =
      (a,U.2.1,h a + (U.2.2 + z)) := by
    ext <;> simp [graphPt,u,vertical]
  have sol : q (graphPt h x + (U + vertical I Z z)) = 0 := by
    rw [eq,show h x + (U.2.2 + z) = t by unfold z; abel,ok]
  rw [increment (base _),at_mask] at sol
  have changeX : q (graphPt h (x+w) + (U + vertical I Z z)) = 0 := by
    rw [increment (base _),at_mask,inv (x+w) x (by intro i hi; simp [w,hi])]
    simpa [w,add_smul,sum_add_distrib,rel] using sol
  rw [eq] at changeX
  have valid := (proj (x+w) U.2.1).mp ⟨_,changeX⟩
  have bad := valid j (by simp [x,w,j.property,ne])
  exact one_ne_zero ((hits j).symm.trans bad)

end Mettapedia.Combinatorics.WitnessRigidity.Lift
