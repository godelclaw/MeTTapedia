import MettapediaFourColor.NativeSixOddColouring

/-!
# A shared ear connector retains an arbitrary admitted odd ceiling

Joint deletion pays both parity changes through the same actual six-valent
connector. The complete smaller field restores both ears. The induction
ceiling is retained explicitly, rather than widened to twelve.
-/
namespace FourColor.NativeBoundedSharedEarRepair
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geometry : Geometry R) (core : V) {limit : ℕ}

include geometry in
theorem supplied
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ limit)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (u v x : V) (firstAway : u ≠ core) (secondAway : v ≠ core)
    (first : degree R u = 3) (second : degree R v = 3) (distinct : u ≠ v)
    (six : degree R x = 6) (firstEdge : (rotationPrimalGraph R).Adj u x)
    (secondEdge : (rotationPrimalGraph R).Adj v x)
    (coreEdge : (rotationPrimalGraph R).Adj core x)
    (smaller : NativeSixOdd.Smaller R limit) (ceiling : limit ≤ 12) :
    (rotationPrimalGraph R).Colorable 4 := by
  have near (w : V) (away : w ≠ core) (three : degree R w = 3) :
      (rotationPrimalGraph R).Adj w core := by
    by_contra far
    have bound := remote w away (fun edge => far edge.symm)
    omega
  obtain ⟨a,sourceA,targetA⟩ := near u firstAway first
  obtain ⟨b,sourceB,targetB⟩ := near v secondAway second
  have aThree : degree R (R.vertOf a) = 3 := by rw [sourceA]; exact first
  have bThree : degree R (R.vertOf b) = 3 := by rw [sourceB]; exact second
  have apart : ¬ (rotationPrimalGraph R).Adj (R.vertOf a) (R.vertOf b) := by
    intro edge
    have bad := isolated u firstAway first v secondAway (by rwa [sourceA,sourceB] at edge)
    omega
  have different : R.vertOf a ≠ R.vertOf b := by simpa only [sourceA,sourceB] using distinct
  have common : R.vertOf (R.alpha b) = R.vertOf (R.alpha a) := targetB.trans targetA.symm
  let T := NativeTwoEarDeletion.reduced R a b geometry aThree bThree different common apart
  let K := NativeTwoEarDeletion.core R a b geometry aThree bThree different common apart
  have high : ∀ w, w ≠ R.vertOf (R.alpha a) → degree R w ≤ 6 := by
    simpa only [targetA] using upper
  have lower : ∀ w, w ≠ R.vertOf (R.alpha a) →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf (R.alpha a)) w → 5 ≤ degree R w := by
    simpa only [targetA] using remote
  have count : (NativeCoreParity.oddOutside R (R.vertOf (R.alpha a))).card ≤ limit := by
    simpa only [targetA] using odd
  have ea : (rotationPrimalGraph R).Adj (R.vertOf a) x := by rwa [sourceA]
  have eb : (rotationPrimalGraph R).Adj (R.vertOf b) x := by rwa [sourceB]
  have ec : (rotationPrimalGraph R).Adj (R.vertOf (R.alpha a)) x := by rwa [targetA]
  obtain ⟨higher,lower',_⟩ := NativeTwoEarDeletion.preserves R a b geometry aThree bThree
    different common apart high lower
    (NativeTwelveOddReduction.remote_budget R _ (count.trans ceiling))
  have budget := (NativeTwoEarDeletion.odd_budget R a b geometry aThree bThree different
    common apart x six ea eb ec).trans count
  obtain ⟨y,edge,four⟩ := NativeTwoEarDeletion.supplied_connector R a b geometry aThree bThree
    different common apart x six ea eb ec
  have strict : Nat.card T.D < Nat.card R.D := by
    have drop := NativeTwoEarDeletion.dart_count R a b geometry aThree bThree different common apart
    change Fintype.card T.D + 12 = Fintype.card R.D at drop
    simp only [Nat.card_eq_fintype_card]
    omega
  have colour := NativeSixOdd.normalized_colour R T K
    (NativeTwoEarDeletion.sphere R a b geometry aThree bThree different common apart)
    higher lower' budget ⟨y,edge,le_of_eq four⟩ strict smaller ceiling
  obtain ⟨full,_⟩ := NativeTwoEarDeletion.reconstruct R a b geometry aThree bThree different
    common apart colour.some
  exact ⟨full⟩

end
end FourColor.NativeBoundedSharedEarRepair
