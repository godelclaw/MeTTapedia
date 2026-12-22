import Mettapedia.Combinatorics.WitnessRigidity.TurnPattern

/-!
# Changing one letter and differentiating the radial columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Turn
open Finset Module Cross Cross.Ternary
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
variable {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {c : Word I} {i j k : I}

def ray (c : Word I) (i : I) : Word I := Pi.single i (c i)
def flip (c : Word I) (i : I) := c + ray c i
def rise (c : Word I) (i : I) (t : F) := c + t • upright i
def R (B : Word I →ₗ[F] Word I →ₗ[F] Y) (c : Word I) (i k : I) :=
  crossTerm B (ray c i) (upright k)

def isolated (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) :=
  ∀ k, k ≠ i → crossTerm B (upright i) (upright k) = 0

def flat (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) :=
  ∀ k, crossTerm B (upright i) (upright k) = 0

theorem rise_signs (s : signs c) (i : I) (t : F) : signs (rise c i t) := by
  intro k
  by_cases n : k = i
  · subst k
    simpa [rise,upright] using (by decide : ∀ (u : F × F) (z : F), u.1 + u.2 ≠ 0 →
      (u + z • (1,-1) : F × F).1 + (u + z • (1,-1) : F × F).2 ≠ 0) _ t (s i)
  · simpa [rise,upright,n] using s k

theorem flip_signs (s : signs c) (i : I) : signs (flip c i) := by
  intro k
  by_cases n : k = i
  · subst k
    simpa [flip,ray,twice] using
      (show -(c i).1 + -(c i).2 ≠ 0 by rw [← neg_add]; exact neg_ne_zero.mpr (s i))
  · simpa [flip,ray,n] using s k

theorem turn_D (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i k : I) : D L B (flip c i) k = D L B c k + R B c i k :=
  jac_add L B c (ray c i) (upright k)

theorem turn_R (B : Word I →ₗ[F] Word I →ₗ[F] Y) (c : Word I) (i j k : I) :
    R B (flip c i) j k = if j = i then -R B c j k else R B c j k := by
  by_cases n : j = i
  · subst j
    have e : ray (flip c i) i = - ray c i := by
      funext k
      by_cases m : k = i <;> simp [flip,ray,m,twice]
    simp [R,e,crossTerm,add_comm]
  · have e : ray (flip c i) j = ray c j := by simp [ray,flip,n]
    simp [R,n,e]

theorem rise_D (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i k : I) (t : F) :
    D L B (rise c i t) k = D L B c k + t • crossTerm B (upright i) (upright k) := by
  simp [D,vertical,rise,jac_add,crossTerm,upright,smul_add]

theorem rise_A (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i k : I) (t : F) :
    A L B (rise c i t) k = A L B c k + t • R B c k i +
      if k = i then t • D L B (rise c i t) k else 0 := by
  have e : ray (rise c i t) k = ray c k + if k = i then t • upright i else 0 := by
    funext l
    by_cases n : k = i
    · subst k
      by_cases m : l = i <;> simp [ray,rise,upright,m]
    · simp [ray,rise,upright,n]
  change jacobian L B (rise c i t) (ray (rise c i t) k) = _
  rw [e,map_add]
  have z : jacobian L B (rise c i t) (ray c k) = A L B c k + t • R B c k i := by
    rw [rise,jac_add]
    change _ + _ = jacobian L B c (ray c k) + _
    simp [R,crossTerm,smul_add,add_comm]
  rw [z]
  split <;> simp_all only [map_zero,map_smul]
  rfl

end Mettapedia.Combinatorics.WitnessRigidity.Turn
