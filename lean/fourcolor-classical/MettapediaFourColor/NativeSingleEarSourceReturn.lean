import MettapediaFourColor.NativeParallelFiveSixContinuation
import MettapediaFourColor.NativeSingleEarFrontier
import MettapediaFourColor.NativeSimpleRealization

/-!
# A single ear returns cores six and seven to the original source class

Deletion supplies a native five/six sphere with exact edge ancestry. If
parallel edges remain, the actual two-cap continuation reconstructs a full
source colouring under strict native induction. Otherwise the faithful
simple realization is a strictly smaller original five/six sphere. No
colouring or successful decomposition of that returned sphere is assumed.
-/
namespace FourColor.NativeSingleEarSourceReturn

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
    (rotationPrimalGraph R).Adj v w → degree R w = 6)

include geometry degrees remote isolated in
theorem supplied (one : (threes R core).card = 1)
    (coreDegree : degree R core = 6 ∨ degree R core = 7)
    (smaller : NativeTwoSeamContinuation.Smaller R) :
    (rotationPrimalGraph R).Colorable 4 ∨
      ∃ d : R.D, ∃ three : degree R (R.vertOf d) = 3,
      let S := NativeThreeStar.reduced R d geometry three
      ∃ simple : NativeSimpleCore.Simple S,
      let G := rotationPrimalGraph S
      let source := NativeSimpleRealization.data S simple
      SphericalSixStarSupply.Sphere G source ∧
        (∀ v, G.degree v = 5 ∨ G.degree v = 6) ∧
        Nat.card G.Dart < Nat.card R.D ∧
        ∀ colour : G.Coloring (Fin 4), ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
          ∀ v, full v.val = colour v := by
  obtain ⟨u,earset⟩ := Finset.card_eq_one.mp one
  have member : u ∈ threes R core := by rw [earset]; simp
  obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
  have unique (v : V) (different : v ≠ core) (three : degree R v = 3) : v = u := by
    have mem : v ∈ threes R core := Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,three⟩
    rwa [earset,Finset.mem_singleton] at mem
  obtain ⟨e,source,target⟩ := NativeTightEarPacking.near R core remote u away three
  let d := R.alpha e
  have atEar : R.vertOf d = u := target
  have nativeThree : degree R (R.vertOf d) = 3 := by rw [atEar]; exact three
  have atCore : neighbour R d 0 = core := by
    change R.vertOf (R.alpha (R.alpha e)) = core
    simpa only [R.alpha_involutive] using source
  let S := NativeThreeStar.reduced R d geometry nativeThree
  let C := project R d geometry nativeThree core
  have sphere := NativeThreeStar.sphere_reduced R d geometry nativeThree
  have coreBalance : degree S C + 1 = degree R core := by
    simpa only [atCore] using NativeThreeStar.neighbour_degree R d geometry nativeThree 0
  have profile (v : EulerianDartDeletion.Vertex R (NativeThreeStar.keep R d)) :
      degree S v = 5 ∨ degree S v = 6 := by
    by_cases same : v = C
    · rw [same]
      rcases coreDegree with h | h <;> omega
    have oldAway : v.val ≠ core := by
      have nextAway : v ≠ project R d geometry nativeThree (neighbour R d 0) := by
        simpa only [atCore] using same
      simpa only [atCore] using
        NativeCoreThreeStar.original_away R d geometry nativeThree v nextAway
    have notDeleted := (retained_vertex_iff R d geometry nativeThree v.val).mp v.property
    have balance := degree_loss R d geometry nativeThree v
    by_cases adjacent : (rotationPrimalGraph R).Adj (R.vertOf d) v.val
    · have six := isolated u away three v.val oldAway (by simpa only [atEar] using adjacent)
      have step : degree S v + 1 = 6 := by
        simpa only [ite_eq_left adjacent,six] using balance
      exact Or.inl (by omega)
    · rw [ite_eq_right adjacent,Nat.add_zero] at balance
      rcases degrees v.val oldAway with h | h | h
      · have equal := unique v.val oldAway h
        exact (notDeleted (equal.trans target.symm)).elim
      · exact Or.inl (balance.trans h)
      · exact Or.inr (balance.trans h)
  have strict : Nat.card S.D < Nat.card R.D := by
    have count := NativeThreeStar.dart_count R d geometry nativeThree
    simp only [← Nat.card_eq_fintype_card] at count
    change Nat.card S.D + 6 = Nat.card R.D at count
    omega
  have inner : NativeTwoSeamContinuation.Smaller S := by
    intro W H vertices vertexEq edges edgeEq T marker geometry' minimum upper lower odd low size
    exact smaller T marker geometry' minimum upper lower odd low (size.trans strict)
  rcases NativeParallelFiveSixContinuation.simple_or_colourable S sphere profile inner
      with simple | solved
  · refine Or.inr ⟨d,nativeThree,simple,NativeSimpleRealization.sphere S simple sphere,?_,?_,?_⟩
    · intro v
      have compare : (rotationPrimalGraph S).degree v = degree S v :=
        ((rotationPrimalGraph S).degree_instance_independent v _ _).trans
          (NativeSimpleRealization.degree S simple v)
      rw [compare]
      exact profile v
    · exact (Nat.card_congr (NativeSimpleRealization.dartEquiv S simple).symm).trans_lt strict
    · exact NativeThreeStar.reconstruct R d geometry nativeThree
  · obtain ⟨full,_⟩ := NativeThreeStar.reconstruct R d geometry nativeThree solved.some
    exact Or.inl ⟨full⟩

end
end FourColor.NativeSingleEarSourceReturn
