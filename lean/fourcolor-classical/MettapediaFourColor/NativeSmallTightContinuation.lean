import MettapediaFourColor.NativeSmallTwoEarContinuation

/-!
# Geometry closes tight native packing with one or two ears

Euler supplies core degree three or six. One ear allows a marker change
to a shared six-valent neighbour and a paid deletion of the old core.
Two ears either share a connector or leave one unique four-valent vertex
after their joint deletion. Both cases supply strict smaller native calls
and restore complete shared colourings. Larger tight packings remain separate.
-/
namespace FourColor.NativeSmallTightContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar
open NativeThreeFringeSupply NativeJointEarSupply

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
    (rotationPrimalGraph R).Adj v w → degree R w = 6)
  (tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6)
  (smaller : NativeTwoSeamContinuation.Smaller R)

include geometry degrees remote isolated tight smaller in
theorem one (count : (threes R core).card = 1) : (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨u,earset⟩ := Finset.card_eq_one.mp count
  have member : u ∈ threes R core := by rw [earset]; simp
  obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
  have unique (v : V) (different : v ≠ core) (three : degree R v = 3) : v = u := by
    have mem : v ∈ threes R core := Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,three⟩
    rwa [earset,Finset.mem_singleton] at mem
  have coreThree : degree R core = 3 := by
    have balance := NativeThreeFringeSupply.curvature_balance R core geometry degrees
    omega
  have minimum : ∀ v, 3 ≤ degree R v := by
    intro v
    by_cases same : v = core
    · rw [same,coreThree]
    · rcases degrees v same with h | h | h <;> omega
  have upper : ∀ v, degree R v ≤ 6 := by
    intro v
    by_cases same : v = core
    · rw [same,coreThree]; decide
    · rcases degrees v same with h | h | h <;> omega
  obtain ⟨a,source,label⟩ := NativeTightEarPacking.near R core remote u away three
  have marked : a ∈ NativeThreeFringeSupply.marked R core := Finset.mem_filter.mpr
    ⟨by simp [RotationSystem.dartsAt,source],by rwa [label]⟩
  let e := R.rho a
  let next := target R e
  have nextSix : degree R next = 6 := next_six R core geometry isolated a marked
  have coreEdge : (rotationPrimalGraph R).Adj core next := ⟨e,(R.vert_rho a).trans source,rfl⟩
  have earEdge : (rotationPrimalGraph R).Adj u next := by
    have edge := EulerianFourStar.consecutive_neighbour_edge R geometry a
    simpa only [next,e,target,label] using edge
  have lower : ∀ v, v ≠ next → ¬ (rotationPrimalGraph R).Adj next v → 5 ≤ degree R v := by
    intro v _ far
    by_cases same : v = core
    · exact (far (same ▸ coreEdge.symm)).elim
    · rcases degrees v same with h | h | h
      · have equal := unique v same h
        exact (far (equal ▸ earEdge.symm)).elim
      · omega
      · omega
  have budget : (NativeCoreParity.oddOutside R next).card ≤ 12 := by
    have bound := NativeMarkerBudget.change R core next
    omega
  have nativeThree : degree R (R.vertOf e) = 3 := by
    rw [R.vert_rho,source]; exact coreThree
  have neighbourZero : neighbour R e 0 = next := rfl
  obtain ⟨i,same⟩ := NativeThreeStar.hub_dart R e geometry nativeThree a
    (source.trans ((R.vert_rho a).trans source).symm)
  have value : neighbour R e i = u :=
    (congrArg (fun x => R.vertOf (R.alpha x)) same).trans label
  have notZero : i ≠ 0 := by
    intro zero
    have bad : degree R u = 6 := by rw [← value,zero,neighbourZero]; exact nextSix
    omega
  have paid : NativeTwelveOddReduction.Paid R next geometry :=
    NativeTwelveOddReduction.paid R next geometry minimum (fun v _ => upper v) lower budget
      ⟨e,nativeThree,neighbourZero,i,notZero,by rw [value,three]; decide⟩
  rcases NativeHighCoreContinuation.paid_normalized R next geometry paid with solved | pending
  · exact solved
  · obtain ⟨F,positive⟩ := pending
    have strict : Nat.card F.map.D < Nat.card R.D := by
      simpa only [Nat.card_eq_fintype_card] using
        NativeTwoNormalization.strict_of_steps R F positive
    have colour := smaller F.map F.core F.geometry F.minimum F.upper F.remote F.odd F.low strict
    obtain ⟨full,_⟩ := F.reconstruct colour.some
    exact ⟨full⟩

include geometry degrees remote isolated tight smaller in
theorem two (count : (threes R core).card = 2) : (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨u,v,different,earset⟩ := Finset.card_eq_two.mp count
  have firstMember : u ∈ threes R core := by rw [earset]; simp
  have secondMember : v ∈ threes R core := by rw [earset]; simp
  obtain ⟨firstAway,firstThree⟩ := (Finset.mem_filter.mp firstMember).2
  obtain ⟨secondAway,secondThree⟩ := (Finset.mem_filter.mp secondMember).2
  have coreSix : degree R core = 6 := by
    have balance := NativeThreeFringeSupply.curvature_balance R core geometry degrees
    omega
  have upper (w : V) (away : w ≠ core) : degree R w ≤ 6 := by
    rcases degrees w away with h | h | h <;> omega
  obtain ⟨a,sourceA,labelA⟩ :=
    (NativeTightEarPacking.near R core remote u firstAway firstThree).symm
  obtain ⟨b,sourceB,labelB⟩ :=
    (NativeTightEarPacking.near R core remote v secondAway secondThree).symm
  have aThree : degree R (R.vertOf a) = 3 := by rw [sourceA]; exact firstThree
  have bThree : degree R (R.vertOf b) = 3 := by rw [sourceB]; exact secondThree
  have distinct : R.vertOf a ≠ R.vertOf b := by simpa only [sourceA,sourceB] using different
  have common : R.vertOf (R.alpha b) = R.vertOf (R.alpha a) := labelB.trans labelA.symm
  have apart : ¬ (rotationPrimalGraph R).Adj (R.vertOf a) (R.vertOf b) := by
    intro edge
    have bad := isolated u firstAway firstThree v secondAway
      (by simpa only [sourceA,sourceB] using edge)
    omega
  by_cases shared : ∃ x, x ≠ core ∧ (rotationPrimalGraph R).Adj u x ∧
      (rotationPrimalGraph R).Adj v x
  · obtain ⟨x,away,firstEdge,secondEdge⟩ := shared
    have six := isolated u firstAway firstThree x away firstEdge
    have edgeForDart := firstEdge
    obtain ⟨e,src,dst⟩ := edgeForDart
    obtain ⟨i,same⟩ := NativeThreeStar.hub_dart R a geometry aThree e (src.trans sourceA.symm)
    have value : neighbour R a i = x :=
      (congrArg (fun e => R.vertOf (R.alpha e)) same).trans dst
    have zero : neighbour R a 0 = core := labelA
    have notZero : i ≠ 0 := by intro h; rw [h,zero] at value; exact away value.symm
    have coreEdge : (rotationPrimalGraph R).Adj core x := by
      rw [← zero,← value]
      exact NativeThreeStar.neighbour_adj R a geometry aThree 0 i notZero.symm
    exact NativeSharedEarContinuation.supplied R geometry core upper remote (by omega)
      isolated u v x firstAway secondAway firstThree secondThree different six
      firstEdge secondEdge coreEdge smaller
  · apply NativeSmallTwoEarContinuation.separated_colourable R a b geometry aThree bThree
      distinct common apart
    · simpa only [labelA] using upper
    · intro w away notA notB
      rw [labelA] at away
      rw [sourceA] at notA
      rw [sourceB] at notB
      rcases degrees w away with h | h | h
      · have member : w ∈ threes R core := Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,h⟩
        rw [earset,Finset.mem_insert,Finset.mem_singleton] at member
        exact (member.elim notA notB).elim
      · omega
      · omega
    · rwa [labelA]
    · intro w atEar x away edge
      rw [labelA] at away
      rcases atEar with h | h
      · rw [h,sourceA] at edge
        exact isolated u firstAway firstThree x away edge
      · rw [h,sourceB] at edge
        exact isolated v secondAway secondThree x away edge
    · intro x away edges
      apply shared
      exact ⟨x,by simpa only [labelA] using away,
        by simpa only [sourceA] using edges.1,by simpa only [sourceB] using edges.2⟩
    · rw [labelA]; omega
    · exact smaller

end
end FourColor.NativeSmallTightContinuation
