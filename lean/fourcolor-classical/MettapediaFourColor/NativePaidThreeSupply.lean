import MettapediaFourColor.NativePaidThreeReduction
import MettapediaFourColor.NativeThreeFringeSupply

/-!
# Actual paid deletion supplied by native geometry

When the minimum-three, upper-six core domain has no four-valent fringe
and at most five total odd noncore vertices, the dart-packing supplier
constructs an actual three-star with an odd neighbour. Its native deletion
preserves spherical geometry, gives strict dart descent, reduces the odd
budget and reconstructs every complete smaller colouring.

This closes one supplied continuation branch. It does not supply the
stronger odd hypothesis from the original twelve-remote-five entry or
handle the blocked core-fold branch.
-/
namespace FourColor.NativePaidThreeSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R) (core : V)
include geometry

theorem supplied_star
    (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (noFour : ∀ v, v ≠ core → degree R v ≠ 4)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (few : (NativeCoreParity.oddOutside R core).card ≤ 5) :
    ∃ d : R.D, degree R (R.vertOf d) = 3 ∧
      NativeThreeStar.neighbour R d 0 = core ∧
      ∃ i : Fin 3, i ≠ 0 ∧ Odd (degree R (NativeThreeStar.neighbour R d i)) := by
  have degrees (v : V) (away : v ≠ core) :
      degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6 := by
    have lower := minimum v
    have higher := upper v away
    have different := noFour v away
    omega
  obtain ⟨v,_,three,near,w,away,edge,odd⟩ :=
    NativeThreeFringeSupply.supplied R core geometry degrees remote few
  obtain ⟨e,source,target⟩ := near
  let d := R.alpha e
  have hub : R.vertOf d = v := target
  have atCore : NativeThreeStar.neighbour R d 0 = core := by
    change R.vertOf (R.alpha (R.alpha e)) = core
    simpa only [R.alpha_involutive] using source
  have nativeThree : degree R (R.vertOf d) = 3 := by rw [hub]; exact three
  obtain ⟨x,src,dst⟩ := edge
  obtain ⟨i,same⟩ := NativeThreeStar.hub_dart R d geometry nativeThree x (src.trans hub.symm)
  have value : NativeThreeStar.neighbour R d i = w :=
    (congrArg (fun x => R.vertOf (R.alpha x)) same).trans dst
  have notZero : i ≠ 0 := by
    intro first
    rw [first,atCore] at value
    exact away value.symm
  exact ⟨d,nativeThree,atCore,i,notZero,by rw [value]; exact odd⟩

theorem supplied_reduction
    (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (noFour : ∀ v, v ≠ core → degree R v ≠ 4)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (few : (NativeCoreParity.oddOutside R core).card ≤ 5) :
    ∃ d : R.D, ∃ three : degree R (R.vertOf d) = 3,
      NativeThreeStar.neighbour R d 0 = core ∧
      let S := NativeThreeStar.reduced R d geometry three
      let C := NativeThreeStar.project R d geometry three core
      Geometry S ∧ Fintype.card S.D + 6 = Fintype.card R.D ∧
        (∀ v, 2 ≤ degree S v) ∧
        (∀ v, v ≠ C → degree S v ≤ 6) ∧
        (∀ v, v ≠ C → ¬ (rotationPrimalGraph S).Adj C v → 5 ≤ degree S v) ∧
        (NativeCoreCurvature.remoteFive S C).card ≤ 12 ∧
        (NativeCoreParity.oddOutside S C).card + 1 ≤ (NativeCoreParity.oddOutside R core).card ∧
        (NativeCoreParity.oddOutside S C).card ≤ 4 ∧
        (∃ v, (rotationPrimalGraph S).Adj C v ∧ degree S v ≤ 4) ∧
        (∀ colour : (rotationPrimalGraph S).Coloring (Fin 4),
          ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
            ∀ v : EulerianDartDeletion.Vertex R (NativeThreeStar.keep R d),
              full v.val = colour v) := by
  obtain ⟨d,three,atCore,odd⟩ := supplied_star R geometry core minimum upper noFour remote few
  have subset : NativeCoreCurvature.remoteFive R core ⊆ NativeCoreParity.oddOutside R core := by
    intro v member
    obtain ⟨away,_,five⟩ := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,by rw [five]; decide⟩
  have budget : (NativeCoreCurvature.remoteFive R (NativeThreeStar.neighbour R d 0)).card ≤ 12 := by
    rw [atCore]
    have bound := (Finset.card_le_card subset).trans few
    omega
  have upper' : ∀ v, v ≠ NativeThreeStar.neighbour R d 0 → degree R v ≤ 6 := by
    simpa only [atCore] using upper
  have remote' : ∀ v, v ≠ NativeThreeStar.neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (NativeThreeStar.neighbour R d 0) v → 5 ≤ degree R v := by
    simpa only [atCore] using remote
  have result := NativePaidThreeReduction.reduction R d geometry three upper' remote' budget odd
  rw [atCore] at result
  obtain ⟨sphere,strict,higher,lower,fives,paid,low,reconstruct⟩ := result
  refine ⟨d,three,atCore,?_⟩
  dsimp only
  exact ⟨sphere,strict,NativeCoreThreeStar.minimum_two R d geometry three minimum,
    higher,lower,fives,paid,by omega,low,reconstruct⟩

end
end FourColor.NativePaidThreeSupply
