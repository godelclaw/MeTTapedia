import MettapediaFourColor.AnnularFacePassages

/-!
# Annular passages remain injective at a degree-four outer vertex

A repeated label two positions apart would close a three-dart star.
Thus degree four already excludes the short return. The remaining
reverse-passage argument uses only the upper bound six. The original
five/six interface stays unchanged.
-/
namespace FourColor.NativeAnnulusPassages

open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness
open Fin.NatCast Fin.CommRing
open EulerianSphere EulerianDartGeometry

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) {n : ℕ} (F : Data R n) (geometry : Geometry R)
  (simple : NativeSimpleCore.Simple R)
  (lower : ∀ i, 4 ≤ degree R (F.boundary i))
  (upper : ∀ i, degree R (F.boundary i) ≤ 6)

include geometry simple lower upper in
theorem boundary_injective_lower_four : Function.Injective F.boundary := by
  have oneVal : (1 : Fin (n + 3)).val = 1 := by simp
  have twoVal : (2 : Fin (n + 3)).val = 2 := by simp
  have atVertex (k : ℕ) (a : R.D) : R.vertOf ((R.rho ^ k) a) = R.vertOf a := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, R.vert_rho, ih]
  have adjacent (i : Fin (n + 3)) : F.boundary i ≠ F.boundary (i + 1) := by
    have different := R.no_self_loops ((R.rho ^ 3) (F.passage i))
    rwa [atVertex, F.source, F.next] at different
  have skip (i : Fin (n + 3)) : F.boundary i ≠ F.boundary (i + 2) := by
    intro same
    let a := F.passage (i + 1)
    have returned : (R.rho ^ 3) a = a := by
      apply simple
      · exact atVertex 3 a
      · dsimp [a]
        rw [F.next, F.previous, add_sub_cancel_right]
        have eq : i + 1 + 1 = i + 2 := by rw [add_assoc]; norm_num
        rw [eq]
        exact same.symm
    have cycle := vertex_cycle R geometry (R.vertOf a)
    have divides := (cycle.pow_apply_eq (by simp [RotationSystem.dartsAt])).mp returned
    have bound := Nat.le_of_dvd (by decide : 0 < 3) divides
    have small : degree R (R.vertOf a) ≤ 3 := bound
    have high := lower (i + 1)
    dsimp [a] at small
    rw [F.source] at small
    omega
  have reverse (i j : Fin (n + 3)) (different : i ≠ j)
      (same : F.boundary i = F.boundary j) :
      F.boundary (i + 1) = F.boundary (j - 1) := by
    let a := F.passage i
    let b := F.passage j
    have source : R.vertOf a = R.vertOf b := by dsimp [a, b]; rw [F.source, F.source, same]
    have cycle := vertex_cycle R geometry (R.vertOf a)
    have first : a ≠ b := by
      intro eq
      apply different
      apply F.rim_injective
      have h := congrArg (fun d => R.vertOf (R.alpha (R.rho d))) eq
      simpa only [a, b, F.first] using h
    have hba : b ≠ R.rho a := by
      intro eq
      have h := congrArg (fun d => R.vertOf (R.alpha d)) eq
      exact F.outside (j - 1) i (by simpa only [a, b, F.previous, F.first] using h)
    have hb2a : b ≠ (R.rho ^ 2) a := by
      intro eq
      have h := congrArg (fun d => R.vertOf (R.alpha d)) eq
      exact F.outside (j - 1) (i + 1) (by simpa only [a, b, F.previous, F.second] using h)
    have hab : a ≠ R.rho b := by
      intro eq
      have h := congrArg (fun d => R.vertOf (R.alpha d)) eq
      exact F.outside (i - 1) j (by simpa only [a, b, F.previous, F.first] using h)
    have ha2b : a ≠ (R.rho ^ 2) b := by
      intro eq
      have h := congrArg (fun d => R.vertOf (R.alpha d)) eq
      exact F.outside (i - 1) (j + 1) (by simpa only [a, b, F.previous, F.second] using h)
    have six : (R.dartsAt (R.vertOf a)).card ≤ 6 := by
      change degree R (R.vertOf a) ≤ 6
      simpa only [a, F.source] using upper i
    have opposite := InnerBoundaryPassages.opposite_of_separated R.rho
      (R.dartsAt (R.vertOf a)) cycle six a b
      (by simp [RotationSystem.dartsAt]) (by simp [RotationSystem.dartsAt, source])
      first hba hb2a hab ha2b
    have h := congrArg (fun d => R.vertOf (R.alpha d)) opposite.2.1
    simpa only [a, b, F.next, F.previous] using h
  apply InnerBoundaryPassages.injective_of_reversed_repeats
  · intro i j eq
    have index : j = i + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, oneVal]
      rw [Nat.mod_eq_of_lt (by have h := j.isLt; omega)]
      exact eq
    simpa only [index] using adjacent i
  · intro i j eq
    have index : j = i + 2 := by
      apply Fin.ext
      simp only [Fin.val_add, twoVal]
      rw [Nat.mod_eq_of_lt (by have h := j.isLt; omega)]
      exact eq
    simpa only [index] using skip i
  · intro i j gap same
    have different : i ≠ j := by intro eq; have h := congrArg Fin.val eq; omega
    have h := reverse i j different same
    have left : (⟨i.val + 1, by omega⟩ : Fin (n + 3)) = i + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, oneVal]
      rw [Nat.mod_eq_of_lt (by have h := j.isLt; omega)]
    have right : (⟨j.val - 1, by omega⟩ : Fin (n + 3)) = j - 1 := by
      apply Fin.ext
      change j.val - 1 = (j - 1).val
      rw [Fin.val_sub_one_of_ne_zero (by
        intro eq
        have h : j.val = 0 := congrArg Fin.val eq
        omega)]
    simpa only [left, right] using h

end FourColor.NativeAnnulusPassages

namespace FourColor.AnnularFacePassages

open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation GoertzelV24FaceDualConnectedness

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (rotation : Data G) {n : ℕ} (rim boundary : Fin (n + 3) → V)
  (cells : Cells rotation rim boundary) (injective : Function.Injective rim)
  (outside : ∀ i j, boundary i ≠ rim j)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (lower : ∀ i, 4 ≤ G.degree (boundary i))
  (upper : ∀ i, G.degree (boundary i) ≤ 6)

include cells injective outside sphere lower upper in
theorem lower_four_injective : Function.Injective boundary := by
  have simple : NativeSimpleCore.Simple rotation.toRotationSystem := by
    intro a b source target
    apply SimpleGraph.Dart.ext
    exact Prod.ext source target
  apply NativeAnnulusPassages.boundary_injective_lower_four rotation.toRotationSystem
    (passages rotation rim boundary cells injective outside)
    (EulerianSphere.ofSimple rotation sphere) simple
  · intro i
    rw [EulerianSimpleColouring.degree]
    exact lower i
  · intro i
    rw [EulerianSimpleColouring.degree]
    exact upper i

end
end FourColor.AnnularFacePassages
