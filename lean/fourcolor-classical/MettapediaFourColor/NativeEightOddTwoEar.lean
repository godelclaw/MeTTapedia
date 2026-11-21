import MettapediaFourColor.NativeFourCoreEarColouring
import MettapediaFourColor.NativeBoundedSharedEarRepair
import MettapediaFourColor.NativeTightEarBatch

/-!
# Tight two-ear return through an actual four-valent centre

Joint deletion exposes a four-valent centre whose neighbours all have
degree five. Sphere geometry supplies a legal opposite pair. Replacing
the even marker by one odd neighbour pays one odd slot, and absorbing the
other pays another. The child therefore retains the eight-odd induction
domain, with strict actual dart descent and complete shared reconstruction.
-/
namespace FourColor.NativeEightOddTwoEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar
open NativeThreeFringeSupply NativeJointEarSupply NativeTightEarInterface

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)

include geometry in
theorem no_pair (minimum : ∀ v, 3 ≤ degree R v) (noShared : ¬ Shared R core) :
    ∀ d ∈ marked R core, R.rho (R.rho d) ∉ marked R core := by
  intro d first second
  apply noShared
  refine ⟨d,first,R.rho (R.rho d),second,?_,true,false,?_⟩
  · intro same
    exact EulerianFourStar.no_two_return R geometry minimum d same.symm
  · simp only [connector,ite_true,Bool.false_eq_true,ite_false,R.rho.symm_apply_apply]

include geometry in
theorem shared
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 8)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (smaller : NativeSixOdd.Smaller R 8) (hasShared : Shared R core) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨d,hd,e,he,different,s,t,same⟩ := hasShared
  obtain ⟨sourceD,threeD⟩ := marked_data R core d hd
  obtain ⟨sourceE,threeE⟩ := marked_data R core e he
  have awayD : target R d ≠ core := by
    have away := (R.no_self_loops d).symm
    rwa [sourceD] at away
  have awayE : target R e ≠ core := by
    have away := (R.no_self_loops e).symm
    rwa [sourceE] at away
  apply NativeBoundedSharedEarRepair.supplied R geometry core upper remote odd isolated
    (target R d) (target R e) (target R (connector R d s)) awayD awayE threeD threeE
    (fun values => different (marked_target_injective R core geometry d e hd he values))
    (connector_six R core geometry isolated d hd s) (connector_edge R geometry d s)
  · rw [same]
    exact connector_edge R geometry e t
  · exact ⟨connector R d s,connector_source R core d hd s,rfl⟩
  · exact smaller
  · decide

include geometry in
theorem supplied
    (minimum : ∀ v, 3 ≤ degree R v)
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (noShared : ¬ Shared R core)
    (tight : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6)
    (two : (threes R core).card = 2) (smaller : NativeSixOdd.Smaller R 8) :
    (rotationPrimalGraph R).Colorable 4 := by
  have noPair := no_pair R core geometry minimum noShared
  obtain ⟨F⟩ := NativeTightEarBatch.supplied R core geometry isolated
  let A := F.map
  let old := NativeTightEarBatch.marker R core F
  have coreFour : degree A old = 4 := by
    rw [NativeTightEarBatch.core_degree R core geometry degrees remote tight F,two]
  have outside : ∀ v, v ≠ old → degree A v = 5 ∨ degree A v = 6 :=
    NativeTightEarBatch.outside_degrees R core geometry degrees remote isolated noShared F
  have allUpper (v : F.Vertex) : degree A v ≤ 6 := by
    by_cases same : v = old
    · rw [same,coreFour]; decide
    · rcases outside v same with five | six <;> omega
  have allMinimum (v : F.Vertex) : 3 ≤ degree A v := by
    by_cases same : v = old
    · rw [same,coreFour]; decide
    · rcases outside v same with five | six <;> omega
  have allFive := NativeTightEarBatch.neighbour_degree R core geometry degrees remote isolated
    noPair tight noShared F
  obtain ⟨d,atOld⟩ := EulerianSphere.vertex_surjective A F.geometry old
  have four : degree A (A.vertOf d) = 4 := by rw [atOld]; exact coreFour
  obtain ⟨x,atCentre,nativeFour,legal⟩ :=
    EulerianFourStarSupply.supplied_fold A d F.geometry four allMinimum
  have atCore : A.vertOf x = old := atCentre.trans atOld
  let c := neighbour A x 0
  let S := reduced A x F.geometry nativeFour allMinimum legal
  let q := vertexLabel A x legal
  have near : (rotationPrimalGraph A).Adj old c := by
    simpa only [atCore] using (show (rotationPrimalGraph A).Adj (A.vertOf x) c
      from ⟨x,rfl,rfl⟩)
  have five : degree A c = 5 := allFive c near
  have opposite : degree A (neighbour A x 2) = 5 := by
    apply allFive
    exact ⟨spoke A x 2,(spoke_source A x 2).trans atCore,rfl⟩
  have ten : (NativeCoreParity.oddOutside A old).card = 10 := by
    rw [NativeTightEarBatch.odd_exact R core geometry degrees remote isolated tight noShared F,two]
  have erase : NativeCoreParity.oddOutside A c =
      (NativeCoreParity.oddOutside A old).erase c := by
    ext v
    by_cases atOld : v = old
    · subst v
      norm_num [NativeCoreParity.oddOutside,coreFour]
    by_cases atNext : v = c
    · subst v
      simp [NativeCoreParity.oddOutside]
    · simp [NativeCoreParity.oddOutside,atOld,atNext]
  have selected : c ∈ NativeCoreParity.oddOutside A old :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,near.ne.symm,by rw [five]; decide⟩
  have rebased : (NativeCoreParity.oddOutside A c).card ≤ 9 := by
    have count := Finset.card_erase_add_one selected
    rw [ten] at count
    rw [erase]
    omega
  have paid := NativeCoreParity.four_budget_exact A x F.geometry nativeFour allMinimum legal
  have oddOpposite : Odd (degree A (neighbour A x 2)) := by rw [opposite]; decide
  rw [ite_eq_left oddOpposite] at paid
  change (NativeCoreParity.oddOutside S (q c)).card + 1 =
    (NativeCoreParity.oddOutside A c).card at paid
  have budget : (NativeCoreParity.oddOutside S (q c)).card ≤ 8 := by omega
  have lower : ∀ v, v ≠ c → ¬ (rotationPrimalGraph A).Adj c v → 5 ≤ degree A v := by
    intro v _ far
    by_cases same : v = old
    · exact (far (same ▸ near.symm)).elim
    · rcases outside v same with five | six <;> omega
  have sizeA : Nat.card A.D < Nat.card R.D := NativeEarBatch.strict R (threes R core) F
    (Finset.card_pos.mp (by omega))
  have sizeS : Nat.card S.D < Nat.card A.D := by
    simpa only [Nat.card_eq_fintype_card] using
      reduced_strict_darts A x F.geometry nativeFour allMinimum legal
  have colour := NativeSixOdd.normalized_colour R S (q c)
    (sphere_reduced A x F.geometry nativeFour allMinimum legal)
    (NativeCoreFourUpper.upper A x F.geometry nativeFour allMinimum legal
      (fun v _ => allUpper v))
    (NativeCoreFourFold.remote_minimum A x F.geometry nativeFour allMinimum legal lower)
    budget (NativeCoreFourUpper.supplied_low A x F.geometry nativeFour allMinimum legal
      (fun v _ => allUpper v)) (sizeS.trans sizeA) smaller (by decide)
  obtain ⟨middle,_⟩ := FourFoldFourColouring.reconstruct A x F.geometry nativeFour allMinimum
    legal colour.some
  obtain ⟨full,_⟩ := F.reconstruct middle
  exact ⟨full⟩

end
end FourColor.NativeEightOddTwoEar
