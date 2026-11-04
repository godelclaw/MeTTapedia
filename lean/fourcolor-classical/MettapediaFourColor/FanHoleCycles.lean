import MettapediaFourColor.FanHoleFirstReturn

/-!
# Faithful vertex cycles of the fan filling

The hub and root are distinct old cycles. Joining their root darts merges
exactly these two cycles. Restricting by first return preserves every other
cycle and gives one cyclic rotation for each retained vertex label.
-/

namespace FourColor.FanHoleStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open EulerianSphere EulerianDartGeometry PermutationFirstReturnRestriction
open GoertzelV24OrderedCutFaceReturnProfile GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem embedded_swap {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (a b : A) : (swap a b).viaEmbedding e = swap (e a) (e b) := by
  apply Equiv.ext
  intro x
  by_cases hit : x ∈ Set.range e
  · obtain ⟨c,rfl⟩ := hit
    rw [Perm.viaEmbedding_apply]
    by_cases ca : c = a
    · subst c
      rw [Equiv.swap_apply_left,Equiv.swap_apply_left]
    · by_cases cb : c = b
      · subst c
        rw [Equiv.swap_apply_right,Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne ca cb,
          Equiv.swap_apply_of_ne_of_ne (fun h => ca (e.injective h)) (fun h => cb (e.injective h))]
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hit]
    exact (Equiv.swap_apply_of_ne_of_ne
      (fun h => hit ⟨a,h.symm⟩) (fun h => hit ⟨b,h.symm⟩)).symm

private theorem observation_sameCycle {A B : Type*} [Fintype A]
    (p : Perm A) (obs : A → B) (constant : ∀ x, obs (p x) = obs x)
    {x y : A} (same : p.SameCycle x y) : obs x = obs y := by
  obtain ⟨n,value⟩ := same.exists_nat_pow_eq
  subst y
  clear same
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,constant]; exact ih

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : ℕ} [NeZero n]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
  (boundary : Function.Injective (neighbour (n := n) R d))

theorem joined_native : joined R d geometry arity allowed boundary =
    R.rho * swap (spoke (n := n) R d 0) (reverse (n := n) R d 0) := by
  unfold joined joinFlip
  rw [embedded_swap]
  rfl

omit geometry arity allowed boundary in
theorem join_apart : ¬ R.rho.SameCycle (spoke (n := n) R d 0) (reverse (n := n) R d 0) := by
  intro same
  have labels := observation_sameCycle R.rho R.vertOf R.vert_rho same
  exact neighbour_away R d (0 : Fin n)
    (by simpa only [spoke_source,neighbour] using labels.symm)

theorem joined_lifts {x y : R.D} (same : R.rho.SameCycle x y) :
    (joined R d geometry arity allowed boundary).SameCycle x y := by
  rw [joined_native]
  exact PermutationCycleJoin.lift_right R.rho (spoke R d (0 : Fin n)) (reverse (n := n) R d 0)
    (join_apart (n := n) R d) same

theorem joined_first :
    (joined R d geometry arity allowed boundary).SameCycle d (reverse (n := n) R d 0) := by
  rw [joined_native]
  exact PermutationCycleJoin.right_joined R.rho (spoke R d (0 : Fin n)) (reverse (n := n) R d 0)
    (join_apart (n := n) R d)

theorem identified_connected (x : R.D) (hit : Identified (n := n) R d (R.vertOf x)) :
    (joined R d geometry arity allowed boundary).SameCycle d x := by
  rcases hit with hub | first
  · exact joined_lifts R d geometry arity allowed boundary (geometry.cyclic d x hub.symm)
  · exact (joined_first R d geometry arity allowed boundary).trans
      (joined_lifts R d geometry arity allowed boundary (geometry.cyclic _ x first.symm))

/-- Each retained vertex label has exactly one actual cyclic rotation. -/
theorem cyclic_filled : VertexRotationCyclic (filled R d geometry arity allowed boundary) := by
  intro x y same
  change FillDart (n := n) R d at x y
  change (rotationPerm R d geometry arity allowed boundary).SameCycle x y
  rw [rotation_firstReturn]
  apply (nextHitPerm_sameCycle_iff (joined R d geometry arity allowed boundary)
    (keep (n := n) R d) x y).mpr
  have labels : label (n := n) R d (R.vertOf x.val) = label (n := n) R d (R.vertOf y.val) :=
    congrArg Subtype.val same
  rcases equal_labels R d labels with old | both
  · exact joined_lifts R d geometry arity allowed boundary (geometry.cyclic _ _ old)
  · exact (identified_connected R d geometry arity allowed boundary x.val both.1).symm.trans
      (identified_connected R d geometry arity allowed boundary y.val both.2)

end
end FourColor.FanHoleStar
