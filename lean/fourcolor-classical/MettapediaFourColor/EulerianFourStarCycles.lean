import MettapediaFourColor.EulerianFourStarFirstReturn

/-!
# Faithful merged vertex cycles

The two chosen opposite neighbours belong to distinct old vertex cycles.
Joining them through the hub loses no old cycle connections. First return
therefore gives exactly one native cyclic rotation for each quotient vertex.
-/

namespace FourColor.EulerianFourStar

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
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 3 ≤ degree R v)

theorem joined_native : joined R d geometry four minimum =
    R.rho * swap (spoke R d 0) (reverse R d 0) * swap (spoke R d 2) (reverse R d 2) := by
  unfold joined joinFlip
  have multiply := (Perm.viaEmbeddingHom (chartEmbedding R d geometry four minimum)).map_mul
    (swap (0,0) (1,0)) (swap (0,2) (1,2))
  change Perm.viaEmbedding _ _ = _ * _ at multiply
  rw [multiply,Perm.viaEmbeddingHom_apply,Perm.viaEmbeddingHom_apply,embedded_swap,embedded_swap]
  exact (mul_assoc _ _ _).symm

omit geometry four minimum in
def firstJoin : Perm R.D := R.rho * swap (spoke R d 0) (reverse R d 0)

omit geometry four minimum in
def firstLabel (v : V) : V := if v = R.vertOf d then neighbour R d 0 else v

omit geometry four minimum in
theorem first_join_apart : ¬ R.rho.SameCycle (spoke R d 0) (reverse R d 0) := by
  intro same
  have labels := observation_sameCycle R.rho R.vertOf R.vert_rho same
  exact neighbour_away R d 0 (by simpa only [spoke_source,neighbour] using labels.symm)

omit geometry four minimum in
theorem firstLabel_constant (x : R.D) :
    firstLabel R d (R.vertOf (firstJoin R d x)) = firstLabel R d (R.vertOf x) := by
  apply PermutationCycleJoin.constant_right R.rho (spoke R d 0) (reverse R d 0)
    (fun x => firstLabel R d (R.vertOf x))
  · intro y
    rw [R.vert_rho]
  · rw [spoke_source]
    change firstLabel R d (R.vertOf d) = firstLabel R d (neighbour R d 0)
    simp [firstLabel]

include geometry four

theorem second_join_apart (legal : LegalPair R d) :
    ¬ (firstJoin R d).SameCycle (spoke R d 2) (reverse R d 2) := by
  intro same
  have labels := observation_sameCycle (firstJoin R d) (fun x => firstLabel R d (R.vertOf x))
    (firstLabel_constant R d) same
  have away := neighbour_away R d 2
  rw [spoke_source] at labels
  change firstLabel R d (R.vertOf d) = firstLabel R d (neighbour R d 2) at labels
  exact legal.distinct (by simpa [firstLabel,away] using labels)

theorem joined_lifts (legal : LegalPair R d) {x y : R.D} (same : R.rho.SameCycle x y) :
    (joined R d geometry four minimum).SameCycle x y := by
  rw [joined_native]
  exact PermutationCycleJoin.lift_right (firstJoin R d) (spoke R d 2) (reverse R d 2)
    (second_join_apart R d geometry four legal)
    (PermutationCycleJoin.lift_right R.rho (spoke R d 0) (reverse R d 0)
      (first_join_apart R d) same)

theorem joined_first (legal : LegalPair R d) :
    (joined R d geometry four minimum).SameCycle d (reverse R d 0) := by
  rw [joined_native]
  exact PermutationCycleJoin.lift_right (firstJoin R d) (spoke R d 2) (reverse R d 2)
    (second_join_apart R d geometry four legal)
    (PermutationCycleJoin.right_joined R.rho (spoke R d 0) (reverse R d 0) (first_join_apart R d))

theorem joined_third (legal : LegalPair R d) :
    (joined R d geometry four minimum).SameCycle d (reverse R d 2) := by
  have second := PermutationCycleJoin.right_joined (firstJoin R d) (spoke R d 2) (reverse R d 2)
    (second_join_apart R d geometry four legal)
  rw [firstJoin,← joined_native R d geometry four minimum] at second
  have hub := joined_lifts R d geometry four minimum legal
    (geometry.cyclic d (spoke R d 2) (spoke_source R d 2).symm)
  exact hub.trans second

theorem identified_connected (legal : LegalPair R d) (x : R.D)
    (hit : Identified R d (R.vertOf x)) :
    (joined R d geometry four minimum).SameCycle d x := by
  rcases hit with hub | first | third
  · exact joined_lifts R d geometry four minimum legal (geometry.cyclic d x hub.symm)
  · exact (joined_first R d geometry four minimum legal).trans
      (joined_lifts R d geometry four minimum legal (geometry.cyclic _ x first.symm))
  · exact (joined_third R d geometry four minimum legal).trans
      (joined_lifts R d geometry four minimum legal (geometry.cyclic _ x third.symm))

/-- No quotient vertex label hides several disjoint vertex cycles. -/
theorem cyclic_reduced (legal : LegalPair R d) :
    VertexRotationCyclic (reduced R d geometry four minimum legal) := by
  intro x y same
  change FoldDart R d at x y
  change (rotationPerm R d geometry four minimum).SameCycle x y
  rw [rotation_firstReturn]
  apply (nextHitPerm_sameCycle_iff (joined R d geometry four minimum) (keep R d) x y).mpr
  have labels : label R d (R.vertOf x.val) = label R d (R.vertOf y.val) :=
    congrArg Subtype.val same
  rcases equal_labels R d labels with old | both
  · exact joined_lifts R d geometry four minimum legal (geometry.cyclic _ _ old)
  · exact (identified_connected R d geometry four minimum legal x.val both.1).symm.trans
      (identified_connected R d geometry four minimum legal y.val both.2)

end
end FourColor.EulerianFourStar
