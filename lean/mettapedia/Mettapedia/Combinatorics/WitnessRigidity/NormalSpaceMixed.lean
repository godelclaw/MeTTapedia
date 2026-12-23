import Mettapedia.Combinatorics.WitnessRigidity.NormalSpaceSpans

/-!
# Two active coordinates and a common normal reading
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}

variable [Fintype I]

theorem pair (p : Test d L B) (s : signs c) (a : RSpace L B c ≤ LinearMap.ker μ)
    (b : VSpace L B c ≤ LinearMap.ker ν) (e : i ≠ j) :
    (μ (E B i i + E B i j) ≠ 0 ∧ ν (E B i i + E B i j) ≠ 0) ↔
      (μ (E B j j + E B i j) ≠ 0 ∧ ν (E B j j + E B i j) ≠ 0) := by
  let w := unit i + (unit j : I → F)
  have f (k : I) : polar B w k = E B i k + E B j k := by
    simp only [w,polar,map_add,up_unit,crossTerm,E,LinearMap.add_apply]
    abel
  have g := two p s (μ := μ) (ν := ν) (fun k => a (rmem L B c k))
    (fun k => b (vmem L B c k)) w e (by simp [w,unit,e]) (by simp [w,unit,e.symm])
    (by intro k u v; simp [w,unit,u,v])
  unfold marked at g
  rw [f,f,swap B j i,add_comm (E B i j) (E B j j)] at g
  exact g

theorem agree {x y : Y} {P Q : Submodule F Y} (f : Form Y)
    (l : P ≤ f.ker) (r : Q ≤ f.ker) (hx : f x ≠ 0) (hy : f y = f x)
    (link : ∀ μ ν : Form Y, P ≤ μ.ker → Q ≤ ν.ker →
      (μ x ≠ 0 ∧ ν x ≠ 0 ↔ μ y ≠ 0 ∧ ν y ≠ 0)) : x-y ∈ P := by
  by_contra v
  obtain ⟨μ,n,h⟩ := Submodule.exists_le_ker_of_notMem v
  let g := μ - (μ x / f x) • f
  have k : P ≤ g.ker := by
    intro z hz
    change g z = 0
    rw [show g = _ from rfl,LinearMap.sub_apply,LinearMap.smul_apply,
      show μ z = 0 from h hz,show f z = 0 from l hz,smul_zero,sub_zero]
  have z : g x = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hx).symm
  have nz : g y ≠ 0 := by
    rw [show g = _ from rfl,LinearMap.sub_apply,LinearMap.smul_apply,hy,smul_eq_mul,div_mul_cancel₀ _ hx]
    exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (by rwa [map_sub] at n)))
  exact (link g f k r |>.mpr ⟨nz,hy.symm ▸ hx⟩).1 z

theorem mixed (p : Test d L B) (s : signs c) (i j : I) :
    E B i j ∈ (jacobian L B c).range ∨ E B i i = E B j j := by
  by_cases e : i = j
  · exact Or.inr (by rw [e])
  apply or_iff_not_imp_left.mpr
  intro v
  obtain ⟨f,n,h⟩ := Submodule.exists_le_ker_of_notMem v
  have z (k) : f (E B k k) = 0 := h (diagonal p s k)
  have a : f (E B i i + E B i j) ≠ 0 := by rw [map_add,z,zero_add];exact n
  have b : f (E B j j + E B i j) = f (E B i i + E B i j) := by rw [map_add,map_add,z,z]
  have l := (rle L B c).trans h
  have r := (vle L B c).trans h
  have u := agree f l r a b (fun _ _ g k => pair p s g k e)
  have w := agree f r l a b (fun _ _ g k => by simpa only [and_comm] using pair p s k g e)
  simpa only [add_sub_add_right_eq_sub,sub_eq_zero] using
    Submodule.disjoint_def.mp (disjoint p s) _ u w

end Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
