import Mettapedia.Combinatorics.WitnessRigidity.TraceBalanced

/-!
# Symmetry of every separating quadratic at minimum dimension
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trace
open scoped Classical
open Finset Module Locus
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {b : Vec J} {L : Word I →ₗ[F] Vec J} {Q : Quad (Word I) (Vec J)}

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem split (A : Vec J →ₗ[F] F) (x : Word I) :
    A (value b L Q x - b) = A (L x) + A (Q x x) := by
  simp only [value,map_sub,map_add]
  abel

theorem right_zero (small : Fintype.card J ≤ Fintype.card I)
    (s : Separated (value b L Q)) (i : I) : L (basis (.inr i)) = 0 := by
  funext j
  let A : Vec J →ₗ[F] F := LinearMap.proj j
  change A (L (basis (.inr i))) = 0
  rw [← LinearMap.comp_apply,← vertical]
  refine symmetric_test 2 (by decide)
    (test small s (.inr i) (fun u => A (u-b))) (fun x => ?_)
  simp only [split,Pi.neg_apply,map_neg,LinearMap.neg_apply,neg_neg,LinearMap.comp_apply]
  ring

theorem orthogonal (small : Fintype.card J ≤ Fintype.card I)
    (s : Separated (value b L Q)) (i : I) (A : Vec J →ₗ[F] F) :
    A (L (basis (.inl i))) * A (Q (basis (.inr i)) (basis (.inr i))) = 0 := by
  let B : Quad (Word I) F :=
    { toFun := fun x => A.comp (Q x)
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro a x; ext z; simp }
  have u := radial i (A.comp L) B (by rw [LinearMap.comp_apply,right_zero small s,map_zero])
  apply u.symm.trans
  refine symmetric_test 4 (by decide)
    (test small s (.inl i) (fun y => (A (y-b))^2)) (fun x => ?_)
  simp only [split,Pi.neg_apply,map_neg,LinearMap.neg_apply,neg_neg,LinearMap.comp_apply,B,
    LinearMap.coe_mk,AddHom.coe_mk]
  ring

omit [DecidableEq I] [DecidableEq J] [Fintype J] [Fintype I] in
theorem annihilate {x y : Vec J} (h : ∀ A : Vec J →ₗ[F] F, A x * A y = 0) (n : y ≠ 0) :
    x = 0 := by
  obtain ⟨j,a⟩ := Function.ne_iff.mp n
  let u (l : J) : Vec J →ₗ[F] F := LinearMap.proj l
  have t : u j y ≠ 0 := a
  have e := (mul_eq_zero.mp (h (u j))).resolve_right t
  funext i
  change u i x = 0
  by_cases z : u i y = 0
  · have g := h (u i + u j)
    rw [LinearMap.add_apply,LinearMap.add_apply,z,e,add_zero,zero_add] at g
    exact (mul_eq_zero.mp g).resolve_right t
  exact (mul_eq_zero.mp (h (u i))).resolve_right z

theorem vertical_square (small : Fintype.card J ≤ Fintype.card I)
    (s : Separated (value b L Q)) (i : I) :
    Q (basis (.inr i)) (basis (.inr i)) ≠ 0 := by
  intro t
  have e := s (basis (.inr i)) 0 (by simp [value,t,right_zero small s])
  rw [accept_iff,accept_iff] at e
  have n : ¬∀ j, basis (.inr i) (.inl j) = 0 → basis (.inr i) (.inr j) = 0 :=
    fun u => by simpa [basis] using u i (by simp [basis])
  simp [n] at e

theorem homogeneous (small : Fintype.card J ≤ Fintype.card I)
    (s : Separated (value b L Q)) : L = 0 := by
  have h (k : I ⊕ I) : L (basis k) = 0 := by
    cases k with
    | inr i => exact right_zero small s i
    | inl i => exact annihilate (orthogonal small s i) (vertical_square small s i)
  apply LinearMap.ext
  intro x
  rw [← coordinates_sum x,map_sum,LinearMap.zero_apply]
  exact sum_eq_zero fun k _ => by rw [map_smul]; exact (congrArg (fun t => x k • t) (h k)).trans (smul_zero _)

end Mettapedia.Combinatorics.WitnessRigidity.Trace
