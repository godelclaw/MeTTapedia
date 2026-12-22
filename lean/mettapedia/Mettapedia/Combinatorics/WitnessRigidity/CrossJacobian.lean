import Mettapedia.Combinatorics.WitnessRigidity.CrossNormal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Pi

/-!
# Jacobians at full sign centres

The radial direction at each site is the centre letter. The other
direction is (1,−1). A simultaneous use of both creates a forbidden
endpoint on precisely the side indicated by the radial coefficient.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Cross.Ternary
open Finset Module
abbrev F := ZMod 3
abbrev Word (I : Type*) := I → F × F

variable {I Y : Type*} [AddCommGroup Y] [Module F Y]

def legal (p : Word I) := ∀ i, p i ≠ (1,2) ∧ p i ≠ (2,1)

def signs (p : Word I) := ∀ i, (p i).1 + (p i).2 ≠ 0

def move (p : Word I) (a b : I → F) : Word I :=
  fun i => a i • p i + b i • ((1,-1) : F × F)

set_option maxHeartbeats 600000 in
theorem letter : ∀ (p : F × F) (a b : F), p.1 + p.2 ≠ 0 →
    let u := a • p + b • ((1,-1) : F × F)
    ((p+u ≠ (1,2) ∧ p+u ≠ (2,1)) ↔ (a = -1 → b = 0)) ∧
    ((p-u ≠ (1,2) ∧ p-u ≠ (2,1)) ↔ (a = 1 → b = 0)) := by decide

theorem balance {c : Word I} (s : signs c) {a b : I → F}
    (h : legal (c + move c a b) ↔ legal (c - move c a b)) : Balanced a b := by
  have t : (∀ i, a i = -1 → b i = 0) ↔ ∀ i, a i = 1 → b i = 0 := by
    exact (forall_congr' (fun i => (letter _ (a i) (b i) (s i)).1)).symm.trans
      (h.trans (forall_congr' fun i => (letter _ (a i) (b i) (s i)).2))
  intro i ha hb
  by_contra! e
  have k (j) (m : a j = -a i) : b j = 0 := by
    by_cases q : j = i
    · subst j
      exact False.elim (ha ((by decide : ∀ a : F, a = -a → a = 0) _ m))
    exact e j q m
  rcases (by decide : ∀ a : F, a ≠ 0 → a = 1 ∨ a = -1) _ ha with u|u
  · rw [u] at k
    exact hb (t.mp k i u)
  · rw [u,neg_neg] at k
    exact hb (t.mpr k i u)

def jacobian (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (c : Word I) :=
  L + B c + B.flip c

def eval (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (x : Word I) :=
  d + L x + B x x

theorem reflected (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c u : Word I) (k : jacobian L B c u = 0) :
    eval d L B (c+u) = eval d L B (c-u) := by
  simp only [jacobian,LinearMap.add_apply,LinearMap.flip_apply] at k
  simp only [eval,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  linear_combination (norm := abel) k + k

variable [Fintype I] [DecidableEq I]

def radial (J : Word I →ₗ[F] Y) (c : Word I) (i : I) := J (Pi.single i (c i))
def vertical (J : Word I →ₗ[F] Y) (i : I) := J (Pi.single i ((1,-1) : F × F))

theorem move_sum (J : Word I →ₗ[F] Y) (c : Word I) (a b : I → F) :
    J (move c a b) = ∑ i, (a i • radial J c i + b i • vertical J i) := by
  have t : move c a b =
      ∑ i, (a i • (Pi.single i (c i) : Word I) + b i • (Pi.single i (1,-1) : Word I)) := by
    funext j
    simp [move,Finset.sum_apply,Pi.single_apply,sum_add_distrib]
  rw [t,map_sum]
  simp only [map_add,map_smul,radial,vertical]

theorem sound (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (c : Word I) (s : signs c) :
    Sound F (radial (jacobian L B c).rangeRestrict c) (vertical (jacobian L B c).rangeRestrict) := by
  intro a b e
  rw [← move_sum] at e
  have h := reflected d L B c (move c a b) (congrArg Subtype.val e)
  exact balance s ⟨fun g => Classical.byContradiction fun n => sep _ g _ n h,
    fun g => Classical.byContradiction fun n => sep _ g _ n h.symm⟩

theorem rigidity (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (c : Word I) (s : signs c) (small : finrank F (jacobian L B c).range ≤ Fintype.card I) :
    let J := (jacobian L B c).rangeRestrict
    ∃ (u : I → Bool) (T : (I → F) →ₗ[F] I → F),
      LinearIndependent F (select u (radial J c) (vertical J)) ∧
      presentation u T (radial J c) (vertical J) ∧ Matching u T :=
  by
    let _ : NeZero (2 : F) := ⟨by decide⟩
    exact (normal small).mp (sound d L B sep c s)

end Mettapedia.Combinatorics.WitnessRigidity.Cross.Ternary
