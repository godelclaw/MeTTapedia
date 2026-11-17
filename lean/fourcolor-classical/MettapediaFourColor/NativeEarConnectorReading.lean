import MettapediaFourColor.NativeTightEarInterface

/-!
# Every noncore neighbour of an actual ear is a retained connector

The two connector labels come from the original cyclic core rotation.
The three-star geometry identifies them with the ear's two noncore
neighbours. Thus two different ears incident to the same noncore vertex
give the actual shared-connector obstruction, independent of tightness.
-/
namespace FourColor.NativeEarConnectorReading

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open NativeJointEarSupply NativeTightEarInterface

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)

include geometry

theorem other_connector (d : R.D) (member : d ∈ marked R core) (v : V)
    (away : v ≠ core) (edge : (rotationPrimalGraph R).Adj (target R d) v) :
    ∃ right : Bool, target R (connector R d right) = v := by
  obtain ⟨source,three⟩ := marked_data R core d member
  let a := R.alpha d
  have nativeThree : degree R (R.vertOf a) = 3 := three
  have zero : NativeThreeStar.neighbour R a 0 = core := by
    simpa only [NativeThreeStar.neighbour,NativeThreeStar.reverse,NativeThreeStar.spoke,
      Fin.val_zero,pow_zero,Equiv.Perm.one_apply,a,R.alpha_involutive] using source
  have one : NativeThreeStar.neighbour R a 1 = target R (connector R d false) := by
    have turn := NativeJointEarGeometry.face_turn R geometry (R.rho.symm d)
    simpa only [NativeThreeStar.neighbour,NativeThreeStar.reverse,NativeThreeStar.spoke,
      Fin.val_one,pow_one,a,connector,Bool.false_eq_true,ite_false,R.rho.apply_symm_apply,target]
      using turn
  have two : NativeThreeStar.neighbour R a 2 = target R (connector R d true) := by
    have turn := NativeThreeStar.rim_target R a geometry nativeThree 0
    have index : (0 : Fin 3) - 1 = 2 := by decide
    rw [index] at turn
    simpa only [NativeThreeStar.rim,NativeThreeStar.reverse,NativeThreeStar.spoke,
      Fin.val_zero,pow_zero,Equiv.Perm.one_apply,a,R.alpha_involutive,connector,ite_true,target]
      using turn.symm
  obtain ⟨e,src,dst⟩ := edge
  obtain ⟨i,same⟩ := NativeThreeStar.hub_dart R a geometry nativeThree e src
  have value : NativeThreeStar.neighbour R a i = v :=
    (congrArg (fun x => R.vertOf (R.alpha x)) same).trans dst
  fin_cases i
  · exact (away (value.symm.trans zero)).elim
  · exact ⟨false,one.symm.trans value⟩
  · exact ⟨true,two.symm.trans value⟩

theorem shared_of_two
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (u w v : V) (first : u ∈ threes R core) (second : w ∈ threes R core)
    (different : u ≠ w) (away : v ≠ core)
    (firstEdge : (rotationPrimalGraph R).Adj u v)
    (secondEdge : (rotationPrimalGraph R).Adj w v) : Shared R core := by
  obtain ⟨firstAway,firstThree⟩ := (Finset.mem_filter.mp first).2
  obtain ⟨secondAway,secondThree⟩ := (Finset.mem_filter.mp second).2
  obtain ⟨a,sourceA,labelA⟩ := NativeTightEarPacking.near R core remote u firstAway firstThree
  obtain ⟨b,sourceB,labelB⟩ := NativeTightEarPacking.near R core remote w secondAway secondThree
  have aMember : a ∈ marked R core := Finset.mem_filter.mpr
    ⟨by simp [RotationSystem.dartsAt,sourceA],by rwa [labelA]⟩
  have bMember : b ∈ marked R core := Finset.mem_filter.mpr
    ⟨by simp [RotationSystem.dartsAt,sourceB],by rwa [labelB]⟩
  obtain ⟨s,firstValue⟩ := other_connector R core geometry a aMember v away
    (by simpa only [target,labelA] using firstEdge)
  obtain ⟨t,secondValue⟩ := other_connector R core geometry b bMember v away
    (by simpa only [target,labelB] using secondEdge)
  have distinct : a ≠ b := by
    intro same
    exact different (labelA.symm.trans ((congrArg (target R) same).trans labelB))
  exact ⟨a,aMember,b,bMember,distinct,s,t,firstValue.trans secondValue.symm⟩

theorem neighbour_count
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (noShared : ¬ Shared R core) (v : V) (away : v ≠ core) :
    ((threes R core).filter (fun u => (rotationPrimalGraph R).Adj u v)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u first w second
  obtain ⟨firstMember,firstEdge⟩ := Finset.mem_filter.mp first
  obtain ⟨secondMember,secondEdge⟩ := Finset.mem_filter.mp second
  by_contra different
  exact noShared (shared_of_two R core geometry remote u w v firstMember secondMember
    different away firstEdge secondEdge)

end
end FourColor.NativeEarConnectorReading
