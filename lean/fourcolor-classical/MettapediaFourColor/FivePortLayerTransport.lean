import MettapediaFourColor.FivePortLayerCases

/-!
# One joint support law for every ten-cycle port placement

Geometric registration transports a checked role pattern back to the
original ten-cycle. Both ordered observations come from one complete
proper field. Cyclic changes of the two port coordinates act on whole
words by global palette permutations.
-/
namespace FourColor.FivePortLayerTransport

open FivePortJointSupport (Kind rawWord)
open FivePortLayerWitness (NativeColour Proper port position)
open FivePortLayerReflection (Good reach)
open FivePortBoundaryRebase (action inverseShift typeEquiv)
open FivePortLayerRegistration

def Joint (mask : Nat) (a b : Kind) : Prop :=
  ∃ field : Fin 10 → NativeColour, Proper field ∧
    ∃ outside inside : NativeColour ≃ NativeColour,
      outside 0 = 0 ∧ inside 0 = 0 ∧
      (∀ i, port field (position mask true i) = outside (rawWord a i)) ∧
      (∀ i, port field (position mask false i) = inside (rawWord b i))

theorem registered_joint {source target : Fin 1024}
    (registration : Registration source target)
    (targetFive : FivePortLayerCode.count target.val = 5)
    (a b : Kind)
    (entry : (a.val,(action registration.insideShift registration.reverse b).val) ∈
      FivePortLayerCode.relation target.val) :
    Joint source.val
      (action (inverseShift registration.outsideShift registration.reverse)
        registration.reverse a) b := by
  obtain ⟨field,proper,outside,inside,outWord,inWord⟩ :=
    FivePortLayerWitness.entry_witness target targetFive a _ entry
  let previous := action (inverseShift registration.outsideShift registration.reverse)
    registration.reverse a
  have restored : action registration.outsideShift registration.reverse previous = a :=
    (FivePortBoundaryRebase.action_inverse _ _ a).2
  obtain ⟨outChange,outTransport⟩ := FivePortBoundaryRebase.canonical_transport
    registration.outsideShift registration.reverse previous
  obtain ⟨inChange,inTransport⟩ := FivePortBoundaryRebase.canonical_transport
    registration.insideShift registration.reverse b
  refine ⟨pull registration.shift registration.reverse field,
    pull_proper _ _ field proper,
    (PhysicalKempeBoundary.perm outChange).trans (PhysicalKempeBoundary.perm outside),
    (PhysicalKempeBoundary.perm inChange).trans (PhysicalKempeBoundary.perm inside),
    ?_,?_,?_,?_⟩
  · simp only [Equiv.trans_apply,PhysicalKempeBoundary.perm_zero]
  · simp only [Equiv.trans_apply,PhysicalKempeBoundary.perm_zero]
  · intro i
    rw [(registered_ports registration field).1 i,outWord]
    change PhysicalKempeBoundary.perm outside
      (rawWord a (FivePortBoundaryRebase.coordinate
        registration.outsideShift registration.reverse i)) = _
    have actual := outTransport i
    rw [restored] at actual
    rw [actual]
    rfl
  · intro i
    rw [(registered_ports registration field).2 i,inWord,inTransport]
    rfl

theorem uniform (source : Fin 1024) (five : FivePortLayerCode.count source.val = 5)
    (support : Finset Kind) (good : Good support) :
    ∃ output : Finset Kind, Good output ∧
      ∀ a ∈ output, ∃ b ∈ support, Joint source.val a b := by
  obtain ⟨target,member,⟨registration⟩⟩ := supplied source five
  have targetFive := forms_five target.val member
  let changed := support.map
    (typeEquiv registration.insideShift registration.reverse).toEmbedding
  have changedGood : Good changed :=
    FivePortBoundaryRebase.good_image _ _ support good
  let reached := reach target.val changed
  have reachedGood : Good reached := FivePortLayerReflection.check_sound target.val
    (FivePortLayerCases.checked_of_form target.val member) changed changedGood
  let inverse := typeEquiv (inverseShift registration.outsideShift registration.reverse)
    registration.reverse
  refine ⟨reached.map inverse.toEmbedding,
    FivePortBoundaryRebase.good_image _ _ reached reachedGood,?_⟩
  intro a onOutput
  obtain ⟨old,onReached,rfl⟩ := Finset.mem_map.mp onOutput
  obtain ⟨middle,onChanged,entry⟩ :=
    (FivePortLayerReflection.mem_reach _ _ old).mp onReached
  obtain ⟨original,onSupport,rfl⟩ := Finset.mem_map.mp onChanged
  exact ⟨original,onSupport,registered_joint registration targetFive old original entry⟩

end FourColor.FivePortLayerTransport
