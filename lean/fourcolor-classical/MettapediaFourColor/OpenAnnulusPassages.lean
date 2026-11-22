import MettapediaFourColor.InnerBoundaryPassages

/-!
# Actual open annular passages supply an injective outer row

The inner row is cyclic and injective. The proposed outer row is linear:
its two end passages may continue to separate exterior vertices. Two
repeated outer labels force reversed neighbouring labels in a star of
size six, and the interval therefore shrinks to an impossible short return.
No closure of the outer row or successful colouring is assumed.
-/
namespace FourColor.OpenAnnulusPassages

open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartGeometry
open Fin.NatCast Fin.CommRing

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

structure Data (n : ℕ) where
  rim : Fin (n + 3) → V
  boundary : Fin (n + 3) → V
  previous : Fin (n + 3) → V
  following : Fin (n + 3) → V
  passage : Fin (n + 3) → R.D
  rim_injective : Function.Injective rim
  previous_outside : ∀ i j, previous i ≠ rim j
  source : ∀ i, R.vertOf (passage i) = boundary i
  previous_value : ∀ i, R.vertOf (R.alpha (passage i)) = previous i
  first : ∀ i, R.vertOf (R.alpha (R.rho (passage i))) = rim i
  second : ∀ i, R.vertOf (R.alpha ((R.rho ^ 2) (passage i))) = rim (i + 1)
  following_value : ∀ i, R.vertOf (R.alpha ((R.rho ^ 3) (passage i))) = following i
  previous_read : ∀ i j, i.val + 1 = j.val → previous j = boundary i
  following_read : ∀ i j, i.val + 1 = j.val → following i = boundary j

variable {n : ℕ} (F : Data R n) (geometry : Geometry R)
  (simple : NativeSimpleCore.Simple R)
  (lower : ∀ i, 5 ≤ degree R (F.boundary i))
  (upper : ∀ i, degree R (F.boundary i) ≤ 6)

include geometry simple lower in
theorem passage_ends_distinct (i : Fin (n + 3)) : F.following i ≠ F.previous i := by
  intro same
  let a := F.passage i
  have returned : (R.rho ^ 3) a = a := by
    apply simple
    · have keep : ∀ k : ℕ, R.vertOf ((R.rho ^ k) a) = R.vertOf a := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ',Perm.mul_apply,R.vert_rho,ih]
      exact keep 3
    · exact (F.following_value i).trans (same.trans (F.previous_value i).symm)
  have cycle := vertex_cycle R geometry (R.vertOf a)
  have divides := (cycle.pow_apply_eq (by simp [RotationSystem.dartsAt])).mp returned
  have bound := Nat.le_of_dvd (by decide : 0 < 3) divides
  have small : degree R (R.vertOf a) ≤ 3 := bound
  have high := lower i
  dsimp only [a] at small
  rw [F.source] at small
  omega

include geometry simple lower upper in
theorem boundary_injective : Function.Injective F.boundary := by
  have atVertex (k : ℕ) (a : R.D) : R.vertOf ((R.rho ^ k) a) = R.vertOf a := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Perm.mul_apply,R.vert_rho,ih]
  have adjacent (i j : Fin (n + 3)) (distance : i.val + 1 = j.val) :
      F.boundary i ≠ F.boundary j := by
    have different := R.no_self_loops ((R.rho ^ 3) (F.passage i))
    rwa [atVertex,F.source,F.following_value,F.following_read i j distance] at different
  have skip (i k : Fin (n + 3)) (distance : i.val + 2 = k.val) :
      F.boundary i ≠ F.boundary k := by
    intro same
    let j : Fin (n + 3) := ⟨i.val + 1,by have := k.isLt; omega⟩
    let a := F.passage j
    have returned : (R.rho ^ 3) a = a := by
      apply simple
      · exact atVertex 3 a
      · dsimp only [a]
        rw [F.following_value,F.previous_value,
          F.following_read j k (by dsimp [j]; omega),
          F.previous_read i j (by dsimp [j])]
        exact same.symm
    have cycle := vertex_cycle R geometry (R.vertOf a)
    have divides := (cycle.pow_apply_eq (by simp [RotationSystem.dartsAt])).mp returned
    have bound := Nat.le_of_dvd (by decide : 0 < 3) divides
    have small : degree R (R.vertOf a) ≤ 3 := bound
    have high := lower j
    dsimp only [a] at small
    rw [F.source] at small
    omega
  have reverse (i j : Fin (n + 3)) (gap : i.val + 2 < j.val)
      (same : F.boundary i = F.boundary j) :
      F.boundary ⟨i.val + 1,by omega⟩ = F.boundary ⟨j.val - 1,by omega⟩ := by
    let a := F.passage i
    let b := F.passage j
    have source : R.vertOf a = R.vertOf b := by
      dsimp only [a,b]
      rw [F.source,F.source,same]
    have cycle := vertex_cycle R geometry (R.vertOf a)
    have first : a ≠ b := by
      intro equal
      have indices : i = j := F.rim_injective (by
        have observed := congrArg (fun d => R.vertOf (R.alpha (R.rho d))) equal
        simpa only [a,b,F.first] using observed)
      have values := congrArg Fin.val indices
      omega
    have hba : b ≠ R.rho a := by
      intro equal
      have observed := congrArg (fun d => R.vertOf (R.alpha d)) equal
      exact F.previous_outside j i (by simpa only [a,b,F.previous_value,F.first] using observed)
    have hb2a : b ≠ (R.rho ^ 2) a := by
      intro equal
      have observed := congrArg (fun d => R.vertOf (R.alpha d)) equal
      exact F.previous_outside j (i + 1)
        (by simpa only [a,b,F.previous_value,F.second] using observed)
    have hab : a ≠ R.rho b := by
      intro equal
      have observed := congrArg (fun d => R.vertOf (R.alpha d)) equal
      exact F.previous_outside i j (by simpa only [a,b,F.previous_value,F.first] using observed)
    have ha2b : a ≠ (R.rho ^ 2) b := by
      intro equal
      have observed := congrArg (fun d => R.vertOf (R.alpha d)) equal
      exact F.previous_outside i (j + 1)
        (by simpa only [a,b,F.previous_value,F.second] using observed)
    have six : (R.dartsAt (R.vertOf a)).card ≤ 6 := by
      change degree R (R.vertOf a) ≤ 6
      simpa only [a,F.source] using upper i
    have opposite := InnerBoundaryPassages.opposite_of_separated R.rho
      (R.dartsAt (R.vertOf a)) cycle six a b
      (by simp [RotationSystem.dartsAt]) (by simp [RotationSystem.dartsAt,source])
      first hba hb2a hab ha2b
    have observed := congrArg (fun d => R.vertOf (R.alpha d)) opposite.2.1
    have labels : F.following i = F.previous j := by
      simpa only [a,b,F.following_value,F.previous_value] using observed
    rw [F.following_read i ⟨i.val + 1,by omega⟩ rfl,
      F.previous_read ⟨j.val - 1,by omega⟩ j (by change j.val - 1 + 1 = j.val; omega)] at labels
    exact labels
  exact InnerBoundaryPassages.injective_of_reversed_repeats F.boundary
    (fun i j h => adjacent i j h.symm) (fun i j h => skip i j h.symm) reverse

end FourColor.OpenAnnulusPassages
