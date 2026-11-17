import MettapediaFourColor.NativeThreeFringeSupply
import MettapediaFourColor.NativeThreeStar

/-!
# Two three-valent ears at the same native core edge

Three disjoint translates of the ear darts would occupy three core
incidences per ear. Euler curvature forces an overlap when the number
of ears plus six exceeds the total odd noncore count. The overlap is
in the actual cyclic order: the two ears flank one core-edge occurrence.
Parallel edges are retained. Legality of the subsequent opposite fold
is a separate geometric obligation.
-/
namespace FourColor.NativeJointEarSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (core : V)

def target (d : R.D) : V := R.vertOf (R.alpha d)

theorem marked_data (d : R.D) (member : d ∈ marked R core) :
    R.vertOf d = core ∧ degree R (target R d) = 3 := by
  obtain ⟨source,three⟩ := Finset.mem_filter.mp member
  exact ⟨(Finset.mem_filter.mp source).2,three⟩

theorem marked_target_injective (geometry : Geometry R)
    (a b : R.D) (ha : a ∈ marked R core) (hb : b ∈ marked R core)
    (same : target R a = target R b) : a = b := by
  obtain ⟨asrc,athree⟩ := marked_data R core a ha
  obtain ⟨bsrc,_⟩ := marked_data R core b hb
  have three : degree R (R.vertOf (R.alpha a)) = 3 := athree
  obtain ⟨i,hit⟩ := NativeThreeStar.hub_dart R (R.alpha a) geometry three
    (R.alpha b) same.symm
  have ni : NativeThreeStar.neighbour R (R.alpha a) i = core := by
    exact (congrArg (fun d => R.vertOf (R.alpha d)) hit).trans
      (by simpa only [R.alpha_involutive] using bsrc)
  have n0 : NativeThreeStar.neighbour R (R.alpha a) 0 = core := by
    simpa only [NativeThreeStar.neighbour,NativeThreeStar.reverse,
      NativeThreeStar.spoke,Fin.val_zero,pow_zero,Equiv.Perm.one_apply,
      R.alpha_involutive] using asrc
  have zero := NativeThreeStar.neighbour_injective R (R.alpha a) geometry three
    (ni.trans n0.symm)
  subst i
  apply R.alpha.injective
  simpa only [NativeThreeStar.spoke,Fin.val_zero,pow_zero,Equiv.Perm.one_apply] using hit

theorem next_six (geometry : Geometry R)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (d : R.D) (member : d ∈ marked R core) : degree R (target R (R.rho d)) = 6 := by
  obtain ⟨source,three⟩ := marked_data R core d member
  have away : target R d ≠ core := by
    rw [target,← source]
    exact (R.no_self_loops d).symm
  have nextAway : target R (R.rho d) ≠ core := by
    have different := (R.no_self_loops (R.rho d)).symm
    rwa [R.vert_rho,source] at different
  exact isolated _ away three _ nextAway
    (EulerianFourStar.consecutive_neighbour_edge R geometry d)

theorem triple_packing (geometry : Geometry R)
    (near : ∀ v, v ≠ core → degree R v = 3 → (rotationPrimalGraph R).Adj core v)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (noPair : ∀ d ∈ marked R core, R.rho (R.rho d) ∉ marked R core) :
    3 * (threes R core).card ≤ degree R core := by
  let A := marked R core
  let B := A.image R.rho
  let C := B.image R.rho
  have covers : Set.SurjOn (target R) (A : Set R.D) (threes R core : Set V) := by
    intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨d,source,dest⟩ := near v away three
    exact ⟨d,Finset.mem_filter.mpr
      ⟨by simp [RotationSystem.dartsAt,source],by rwa [dest]⟩,dest⟩
  have vertices := Finset.card_le_card_of_surjOn _ covers
  have ab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro d hd image
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp image
    have six := next_six R core geometry isolated e he
    have three := (marked_data R core (R.rho e) hd).2
    omega
  have ac : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro d hd image
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp image
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact noPair f hf hd
  have bc : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro d hd image
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp image
    obtain ⟨f,hf,same⟩ := Finset.mem_image.mp hd
    have equal : f = e := R.rho.injective same
    exact Finset.disjoint_left.mp ab (equal ▸ hf) he
  have abc : Disjoint (A ∪ B) C := by
    exact Finset.disjoint_union_left.mpr ⟨ac,bc⟩
  have subset : (A ∪ B) ∪ C ⊆ R.dartsAt core := by
    intro d member
    rcases Finset.mem_union.mp member with left | right
    · rcases Finset.mem_union.mp left with first | second
      · exact (Finset.mem_filter.mp first).1
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp second
        simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,
          true_and,R.vert_rho]
        exact (marked_data R core e he).1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp right
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
      simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,
        true_and,R.vert_rho]
      exact (marked_data R core f hf).1
  have count := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint abc,Finset.card_union_of_disjoint ab] at count
  have bcard : B.card = A.card := Finset.card_image_of_injective _ R.rho.injective
  have ccard : C.card = B.card := Finset.card_image_of_injective _ R.rho.injective
  change A.card + B.card + C.card ≤ degree R core at count
  omega

theorem supplied_darts (geometry : Geometry R)
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (pressure : (NativeCoreParity.oddOutside R core).card < (threes R core).card + 6) :
    ∃ d ∈ marked R core, R.rho (R.rho d) ∈ marked R core := by
  have near (v : V) (away : v ≠ core) (three : degree R v = 3) :
      (rotationPrimalGraph R).Adj core v := by
    by_contra absent
    have lower := remote v away absent
    omega
  by_contra absent
  have noPair : ∀ d ∈ marked R core, R.rho (R.rho d) ∉ marked R core := by
    intro d first second
    exact absent ⟨d,first,second⟩
  have packing := triple_packing R core geometry near isolated noPair
  have balance := curvature_balance R core geometry degrees
  omega

theorem supplied_pair (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (pressure : (NativeCoreParity.oddOutside R core).card < (threes R core).card + 6) :
    ∃ d : R.D, R.vertOf d = core ∧
      degree R (target R d) = 3 ∧ degree R (target R (R.rho (R.rho d))) = 3 ∧
      target R d ≠ target R (R.rho (R.rho d)) ∧
      degree R (target R (R.rho d)) = 6 := by
  obtain ⟨d,first,second⟩ := supplied_darts R core geometry degrees remote isolated pressure
  obtain ⟨source,three⟩ := marked_data R core d first
  refine ⟨d,source,three,(marked_data R core _ second).2,?_,
    next_six R core geometry isolated d first⟩
  intro same
  have equal := marked_target_injective R core geometry d _ first second same
  exact EulerianFourStar.no_two_return R geometry minimum d equal.symm

end
end FourColor.NativeJointEarSupply
