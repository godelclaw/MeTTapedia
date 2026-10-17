import Mettapedia.GraphTheory.FourColor.Compositional.CyclicBoundaryMatching

/-! # A closed lens forced by two alternating local wirings

The same outside matching is joined to either of two local wirings. If
both resulting networks retain the displayed four endpoint connections,
planarity forces one outside path to close against an inside arc. The
outside paths may have arbitrary length. The result supplies a component;
it does not assert that switching this component reaches an extension.
-/

namespace Mettapedia.GraphTheory.FourColor.Compositional.AlternatingLens

open _root_.SimpleGraph
open CyclicBoundaryMatching
open scoped Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev Port := Fin 8

/-- The two local arcs before and after the marked exchange. -/
def localMate (after : Bool) : Port → Port :=
  if after then ![3,2,1,0,4,5,6,7] else ![1,0,2,4,3,5,6,7]

/-- The union of the outside paths and the retained local arcs. -/
def network (mate : Port → Port) (after : Bool) : SimpleGraph Port where
  Adj a b := a ≠ b ∧
    (mate a = b ∨ mate b = a ∨ localMate after a = b ∨ localMate after b = a)
  symm := ⟨by intro a b h; exact ⟨h.1.symm,by tauto⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

instance (mate : Port → Port) (after : Bool) : DecidableRel (network mate after).Adj := by
  dsimp [network]
  infer_instance

/-- Four connections observed in the two networks over one shared outside. -/
def JointLocks (mate : Port → Port) : Prop :=
  (network mate false).Reachable 2 5 ∧
  (network mate false).Reachable 6 7 ∧
  (network mate true).Reachable 4 7 ∧
  (network mate true).Reachable 5 6

instance (mate : Port → Port) : Decidable (JointLocks mate) := by
  unfold JointLocks
  infer_instance

private instance (mate : Port → Port) : Decidable (IsNoncrossingMatching mate) := by
  unfold IsNoncrossingMatching ChordsCross
  infer_instance

def forcedMate : Port → Port := ![7,6,5,4,3,2,1,0]

private def pairWith {α : Type} [DecidableEq α]
    (a b : α) (tail : α → α) (p : α) : α :=
  if p = a then b else if p = b then a else tail p

/-- Pair the first remaining point and recurse on the remaining points.
The fuel bounds list length; a full eight-point list has 105 candidates. -/
private def candidates {α : Type} [DecidableEq α] : Nat → List α → List (α → α)
  | 0, _ => [id]
  | _+1, [] => [id]
  | n+1, a::rest => rest.flatMap fun b =>
      (candidates n (rest.filter fun p => p ≠ b)).map (pairWith a b)

private theorem candidates_complete {α : Type} [DecidableEq α]
    (mate : α → α) (involutive : Function.Involutive mate)
    (fixedFree : ∀ p, mate p ≠ p) (fuel : Nat) (points : List α)
    (short : points.length ≤ fuel) (distinct : points.Nodup)
    (closed : ∀ p ∈ points, mate p ∈ points) :
    ∃ f ∈ candidates fuel points, ∀ p ∈ points, f p = mate p := by
  induction fuel generalizing points with
  | zero =>
    have empty : points = [] := by cases points <;> simp_all
    subst points
    exact ⟨id,by simp [candidates],by simp⟩
  | succ fuel ih =>
    cases points with
    | nil => exact ⟨id,by simp [candidates],by simp⟩
    | cons a rest =>
      have aNot := (List.nodup_cons.mp distinct).1
      have restDistinct := (List.nodup_cons.mp distinct).2
      let b := mate a
      have bMem : b ∈ rest := by
        rcases List.mem_cons.mp (closed a (by simp)) with same | mem
        · exact (fixedFree a same).elim
        · exact mem
      let remaining := rest.filter fun p => p ≠ b
      have remainingShort : remaining.length ≤ fuel := by
        have bound := List.length_filter_le (fun p => decide (p ≠ b)) rest
        change rest.length + 1 ≤ fuel + 1 at short
        exact bound.trans (by omega)
      have remainingDistinct : remaining.Nodup := restDistinct.filter _
      have remainingClosed : ∀ p ∈ remaining, mate p ∈ remaining := by
        intro p hp
        have info : p ∈ rest ∧ p ≠ b := by simpa [remaining] using hp
        have pNeA : p ≠ a := fun same => aNot (same ▸ info.1)
        have mNeA : mate p ≠ a := by
          intro same
          have reverse := congrArg mate same
          rw [involutive] at reverse
          exact info.2 reverse
        have mNeB : mate p ≠ b := by
          intro same
          exact pNeA (involutive.injective same)
        have mMem : mate p ∈ rest := by
          rcases List.mem_cons.mp (closed p (by simp [info.1])) with same | mem
          · exact (mNeA same).elim
          · exact mem
        simp [remaining,mMem,mNeB]
      obtain ⟨f,member,agrees⟩ := ih remaining remainingShort remainingDistinct remainingClosed
      refine ⟨pairWith a b f,?_,?_⟩
      · exact List.mem_flatMap.mpr ⟨b,bMem,List.mem_map.mpr ⟨f,member,rfl⟩⟩
      · intro p hp
        by_cases pa : p = a
        · subst p; simp [pairWith,b]
        · by_cases pb : p = b
          · subst p
            have reverse : mate b = a := involutive a
            simp [pairWith,pa,reverse]
          · have mem : p ∈ remaining := by
              have mem := (List.mem_cons.mp hp).resolve_left pa
              simp [remaining,mem,pb]
            simpa [pairWith,pa,pb] using agrees p mem

private theorem finite_lens :
    ((candidates 8 (List.finRange 8)).all fun mate =>
      decide (IsNoncrossingMatching mate → JointLocks mate →
        ∀ p, mate p = forcedMate p)) = true := by
  decide +kernel

/-- Two simultaneous locked readings force the whole outside matching.
The matching is shared; replacing it independently in either reading is
not an admitted operation. -/
theorem joint_locks_force_matching (mate : Port → Port)
    (involutive : Function.Involutive mate) (fixedFree : ∀ p, mate p ≠ p)
    (planar : IsNoncrossingMatching mate) (locks : JointLocks mate) :
    mate = forcedMate := by
  obtain ⟨f,member,agrees⟩ := candidates_complete mate involutive fixedFree 8
    (List.finRange 8) (by simp) (List.nodup_finRange 8) (by simp)
  have same : f = mate := funext fun p => agrees p (by simp)
  subst f
  have checked := of_decide_eq_true (List.all_eq_true.mp finite_lens mate member)
  exact funext (checked planar locks)

/-- In the first network, the forced outside path closes against the
local arc from port three to port four and meets no other boundary port. -/
theorem closed_lens (mate : Port → Port)
    (involutive : Function.Involutive mate) (fixedFree : ∀ p, mate p ≠ p)
    (planar : IsNoncrossingMatching mate) (locks : JointLocks mate) :
    ∀ p, (network mate false).Reachable 3 p ↔ p = 3 ∨ p = 4 := by
  rw [joint_locks_force_matching mate involutive fixedFree planar locks]
  decide +kernel

end Mettapedia.GraphTheory.FourColor.Compositional.AlternatingLens
