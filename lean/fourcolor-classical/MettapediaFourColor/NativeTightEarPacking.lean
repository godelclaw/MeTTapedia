import MettapediaFourColor.NativeJointEarGeometry
import MettapediaFourColor.NativeSharedEarContinuation

/-!
# Tight native ear packing supplies the whole cyclic core interface

Euler curvature fixes the core degree at three times the ear count.
With no two ears two rotations apart, the three disjoint translates
of the marked darts exhaust the actual core fibre. Every third rotation
is therefore another ear, with two six-valent connectors in between.
This is native geometric recognition, not a colouring or wheel quotient.
-/
namespace FourColor.NativeTightEarPacking

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeJointEarSupply

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (core : V) (geometry : Geometry R)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
    (rotationPrimalGraph R).Adj v w → degree R w = 6)
  (noPair : ∀ d ∈ marked R core, R.rho (R.rho d) ∉ marked R core)
  (tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6)

local notation "A" => marked R core
local notation "B" => Finset.image R.rho (marked R core)
local notation "C" => Finset.image R.rho (Finset.image R.rho (marked R core))

include remote in
theorem near (v : V) (away : v ≠ core) (three : degree R v = 3) :
    (rotationPrimalGraph R).Adj core v := by
  by_contra far
  have bound := remote v away far
  omega

include geometry remote in
theorem marked_card : (marked R core).card = (threes R core).card := by
  apply Finset.card_bij (fun d _ => target R d)
  · intro d member
    obtain ⟨source,three⟩ := marked_data R core d member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      have away := (R.no_self_loops d).symm
      rwa [source] at away,three⟩
  · intro d hd e he same
    exact marked_target_injective R core geometry d e hd he same
  · intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨d,source,label⟩ := near R core remote v away three
    exact ⟨d,Finset.mem_filter.mpr ⟨by simp [RotationSystem.dartsAt,source],
      by rwa [label]⟩,label⟩

include geometry degrees tight in
theorem core_degree : degree R core = 3 * (threes R core).card := by
  have balance := curvature_balance R core geometry degrees
  omega

include geometry isolated in
theorem first_disjoint : Disjoint (A) (B) := by
  apply Finset.disjoint_left.mpr
  intro d hd image
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp image
  have six := next_six R core geometry isolated e he
  have three := (marked_data R core (R.rho e) hd).2
  omega

include noPair in
theorem second_disjoint : Disjoint (A) (C) := by
  apply Finset.disjoint_left.mpr
  intro d hd image
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp image
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  exact noPair f hf hd

include geometry isolated in
theorem shifted_disjoint : Disjoint (B) (C) := by
  apply Finset.disjoint_left.mpr
  intro d hd image
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp image
  obtain ⟨f,hf,same⟩ := Finset.mem_image.mp hd
  have equal : f = e := R.rho.injective same
  exact Finset.disjoint_left.mp (first_disjoint R core geometry isolated) (equal ▸ hf) he

theorem triple_subset : ((A) ∪ (B)) ∪ (C) ⊆ R.dartsAt core := by
  intro d member
  rcases Finset.mem_union.mp member with left | right
  · rcases Finset.mem_union.mp left with first | second
    · exact (Finset.mem_filter.mp first).1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp second
      simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,R.vert_rho]
      exact (marked_data R core e he).1
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp right
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,true_and,R.vert_rho]
    exact (marked_data R core f hf).1

include geometry degrees remote isolated noPair tight in
theorem partition : ((A) ∪ (B)) ∪ (C) = R.dartsAt core := by
  have disjoint : Disjoint ((A) ∪ (B)) (C) :=
    Finset.disjoint_union_left.mpr ⟨second_disjoint R core noPair,
      shifted_disjoint R core geometry isolated⟩
  apply Finset.eq_of_subset_of_card_le (triple_subset R core)
  rw [Finset.card_union_of_disjoint disjoint,
    Finset.card_union_of_disjoint (first_disjoint R core geometry isolated),
    Finset.card_image_of_injective _ R.rho.injective,
    Finset.card_image_of_injective _ R.rho.injective,
    Finset.card_image_of_injective _ R.rho.injective,
    marked_card R core geometry remote]
  change degree R core ≤ _
  rw [core_degree R core geometry degrees tight]
  omega

include geometry degrees remote isolated noPair tight in
theorem third_marked (d : R.D) (member : d ∈ marked R core) :
    R.rho (R.rho (R.rho d)) ∈ marked R core := by
  have source := (marked_data R core d member).1
  have inside : R.rho (R.rho (R.rho d)) ∈ ((A) ∪ (B)) ∪ (C) := by
    rw [partition R core geometry degrees remote isolated noPair tight]
    simp [RotationSystem.dartsAt,R.vert_rho,source]
  rcases Finset.mem_union.mp inside with left | right
  · rcases Finset.mem_union.mp left with done | image
    · exact done
    · obtain ⟨e,he,same⟩ := Finset.mem_image.mp image
      have equal : e = R.rho (R.rho d) := R.rho.injective same
      exact (noPair d member (equal ▸ he)).elim
  · obtain ⟨e,he,same⟩ := Finset.mem_image.mp right
    obtain ⟨f,hf,label⟩ := Finset.mem_image.mp he
    have equal : f = R.rho d :=
      R.rho.injective (R.rho.injective ((congrArg R.rho label).trans same))
    exact (Finset.disjoint_left.mp (first_disjoint R core geometry isolated)
      (equal ▸ hf) (Finset.mem_image.mpr ⟨d,member,rfl⟩)).elim

include geometry degrees remote isolated noPair tight in
theorem second_six (d : R.D) (member : d ∈ marked R core) :
    degree R (target R (R.rho (R.rho d))) = 6 := by
  have next := third_marked R core geometry degrees remote isolated noPair tight d member
  obtain ⟨source,three⟩ := marked_data R core _ next
  have away : target R (R.rho (R.rho (R.rho d))) ≠ core := by
    have notLoop := (R.no_self_loops (R.rho (R.rho (R.rho d)))).symm
    rwa [source] at notLoop
  have secondAway : target R (R.rho (R.rho d)) ≠ core := by
    have notLoop := (R.no_self_loops (R.rho (R.rho d))).symm
    have original := (marked_data R core d member).1
    simpa only [target,R.vert_rho,original] using notLoop
  exact isolated _ away three _ secondAway
    (EulerianFourStar.consecutive_neighbour_edge R geometry (R.rho (R.rho d))).symm

end
end FourColor.NativeTightEarPacking
