import MettapediaFourColor.NativeSmallTightContinuation

/-!
# Exact geometric frontier of the native low-fringe continuation

All noncore four-valent vertices, paid ears, shared connectors and tight
packings with one or two ears close under strict smaller-map induction.
An unresolved map therefore has isolated ears with distinct connectors.
Its tight case has three to six ears and an injective core interface;
its sparse case has one to five ears and core degree at most sixteen.
These are necessary residual conditions, not solved terminal classes.
-/
namespace FourColor.NativeContinuationFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere
open NativeThreeFringeSupply NativeJointEarSupply

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)

structure Residual : Prop where
  degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6
  isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
    (rotationPrimalGraph R).Adj v w → degree R w = 6
  noPair : ∀ d ∈ marked R core, R.rho (R.rho d) ∉ marked R core
  noShared : ¬ NativeTightEarInterface.Shared R core
  regime :
    (3 ≤ (threes R core).card ∧ (threes R core).card ≤ 6 ∧
      (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6 ∧
      degree R core = 3 * (threes R core).card ∧
      Set.InjOn (target R) {d | R.vertOf d = core}) ∨
    (1 ≤ (threes R core).card ∧ (threes R core).card ≤ 5 ∧
      (threes R core).card + 7 ≤ (NativeCoreParity.oddOutside R core).card ∧
      degree R core ≤ 16)

theorem pair_colourable (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (smaller : NativeTwoSeamContinuation.Smaller R)
    (d : R.D) (first : d ∈ marked R core) (second : R.rho (R.rho d) ∈ marked R core) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨source,three⟩ := marked_data R core d first
  have last := (marked_data R core _ second).2
  have different : target R d ≠ target R (R.rho (R.rho d)) := by
    intro same
    have equal := marked_target_injective R core geometry d _ first second same
    exact EulerianFourStar.no_two_return R geometry minimum d equal.symm
  have firstAway : target R d ≠ core := by
    have ne := (R.no_self_loops d).symm
    rwa [source] at ne
  have secondAway : target R (R.rho (R.rho d)) ≠ core := by
    have ne := (R.no_self_loops (R.rho (R.rho d))).symm
    simpa only [target,R.vert_rho,source] using ne
  exact NativeSharedEarContinuation.supplied R geometry core upper remote odd isolated
    (target R d) (target R (R.rho (R.rho d))) (target R (R.rho d))
    firstAway secondAway three last different (next_six R core geometry isolated d first)
    (EulerianFourStar.consecutive_neighbour_edge R geometry d)
    (EulerianFourStar.consecutive_neighbour_edge R geometry (R.rho d)).symm
    ⟨R.rho d,(R.vert_rho d).trans source,rfl⟩ smaller

theorem supplied (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    (rotationPrimalGraph R).Colorable 4 ∨ Residual R core := by
  by_cases four : ∃ v, v ≠ core ∧ degree R v = 4
  · exact Or.inl (NativeFourContinuation.supplied R geometry minimum smaller core
      upper remote odd four)
  have noFour : ∀ v, v ≠ core → degree R v ≠ 4 := by
    intro v away equal
    exact four ⟨v,away,equal⟩
  have degrees := NativeTwelveOddSupply.degrees R core minimum upper noFour
  rcases NativeTwelveOddSupply.paid_or_isolated R core geometry degrees remote with paid | isolated
  · have result := NativeTwelveOddReduction.paid R core geometry minimum upper remote odd paid
    rcases NativeHighCoreContinuation.paid_normalized R core geometry result with solved | pending
    · exact Or.inl solved
    · obtain ⟨F,positive⟩ := pending
      have strict : Nat.card F.map.D < Nat.card R.D := by
        simpa only [Nat.card_eq_fintype_card] using
          NativeTwoNormalization.strict_of_steps R F positive
      have colour := smaller F.map F.core F.geometry F.minimum F.upper F.remote F.odd F.low strict
      obtain ⟨full,_⟩ := F.reconstruct colour.some
      exact Or.inl ⟨full⟩
  by_cases pair : ∃ d ∈ marked R core, R.rho (R.rho d) ∈ marked R core
  · obtain ⟨d,first,second⟩ := pair
    exact Or.inl (pair_colourable R core geometry minimum upper remote odd isolated smaller
      d first second)
  have noPair : ∀ d ∈ marked R core, R.rho (R.rho d) ∉ marked R core := by
    intro d first second
    exact pair ⟨d,first,second⟩
  by_cases shared : NativeTightEarInterface.Shared R core
  · exact Or.inl (NativeTightEarInterface.shared_colourable R core geometry isolated remote
      upper odd smaller shared)
  have near : ∀ v, v ≠ core → degree R v = 3 → (rotationPrimalGraph R).Adj core v :=
    NativeTightEarPacking.near R core remote
  have packing := NativeJointEarSupply.triple_packing R core geometry near isolated noPair
  have balance := NativeThreeFringeSupply.curvature_balance R core geometry degrees
  have positive : 1 ≤ (threes R core).card := by
    obtain ⟨v,edge,bound⟩ := low
    have away : v ≠ core := edge.ne.symm
    have three : degree R v = 3 := by
      have lower := minimum v
      have notFour := noFour v away
      omega
    exact Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,three⟩⟩
  by_cases tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6
  · by_cases one : (threes R core).card = 1
    · exact Or.inl (NativeSmallTightContinuation.one R core geometry degrees remote isolated tight
        smaller one)
    by_cases two : (threes R core).card = 2
    · exact Or.inl (NativeSmallTightContinuation.two R core geometry degrees remote isolated tight
        smaller two)
    have simple : Set.InjOn (target R) {d | R.vertOf d = core} := by
      rcases NativeTightEarInterface.supplied R core geometry isolated degrees remote noPair tight
        with bad | done
      · exact (shared bad).elim
      · exact done
    exact Or.inr ⟨degrees,isolated,noPair,shared,Or.inl ⟨by omega,by omega,tight,by omega,simple⟩⟩
  · exact Or.inr ⟨degrees,isolated,noPair,shared,Or.inr ⟨positive,by omega,by omega,by omega⟩⟩

end
end FourColor.NativeContinuationFrontier
