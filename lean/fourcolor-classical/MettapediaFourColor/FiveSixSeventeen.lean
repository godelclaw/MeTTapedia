import MettapediaFourColor.ContactBelt
import MettapediaFourColor.ContactCycle
import MettapediaFourColor.OneEarSize

/-!
# Colouring through seventeen by strict simultaneous descent

Both induction domains now close through ninety darts. A mixed ear
obstruction needs at least ninety-six darts by the heptagonal shell law.
This order of quantifiers avoids assuming the global induction premises.
-/
namespace FourColor.FiveSixSeventeen

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere
open FiveSixJointInduction FiveSixCoverage ContactSelection

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

/-- The surviving conditions apply at every order, even to disconnected contact graphs. -/
structure Remaining {H : SimpleGraph V} [DecidableRel H.Adj] (rotation : Data H) : Prop where
  previous : OriginalMatchedWheelColouring.Residual rotation
  limits : Limits H
  large : 18 ≤ Fintype.card V
  no_belt : ∀ n, IsEmpty (ContactBelt.Frame H n)
  split : Stuck H (sixes H)
  clusters : ∀ S, Cluster H S → 5 ≤ S.card
  scarce : ∀ S, Cluster H S → S.card ≤ 5 → (S.biUnion (ContactCycle.outside H S)).card ≤ 11

include sphere degrees in
theorem refine_source (native : NativeTwoSeamContinuation.Smaller rotation.toRotationSystem)
    (terminal : OriginalMatchedWheelColouring.Residual rotation)
    (limits : Limits G) : G.Colorable 4 ∨ Remaining rotation := by
  by_cases belt : ∃ n, Nonempty (ContactBelt.Frame G n)
  · obtain ⟨n,⟨frame⟩⟩ := belt
    exact Or.inl (ContactBelt.colourable frame)
  push Not at belt
  by_cases split : Stuck G (sixes G)
  · have all (S : Finset V) (cl : Cluster G S) : Stuck G S :=
      fun x hx => split x ((mem_sixes x).mpr (cl.six x hx))
    have bound := ContactCycle.threshold rotation sphere degrees limits.contact
      (fun x hx => split x ((mem_sixes x).mpr hx))
    exact Or.inr ⟨terminal,limits,bound,belt,split,
      fun S cl => five_le rotation sphere degrees cl (all S cl),
      fun S cl => ContactCycle.eleven rotation sphere degrees cl (all S cl)⟩
  unfold Stuck at split
  push Not at split
  obtain ⟨x,hx,simple⟩ := split
  exact Or.inl (ContactSelection.reduce rotation sphere degrees x
    ((mem_sixes x).mp hx) simple native)

include sphere degrees in
theorem supplied (native : NativeTwoSeamContinuation.Smaller rotation.toRotationSystem)
    (sources : NativeSourceReturnFrontier.SourceSmaller rotation.toRotationSystem) :
    G.Colorable 4 ∨ Remaining rotation := by
  by_cases base : Fintype.card V ≤ 15
  · exact Or.inl (FiveSixFifteen.colourable rotation sphere degrees base)
  rcases OriginalMatchedWheelColouring.supplied rotation sphere degrees native sources
      with solved | terminal
  · exact Or.inl solved
  have limits := FiveSixCoverage.limits rotation sphere degrees terminal (by omega)
  exact refine_source rotation sphere degrees native terminal limits

/-- Only sources with a separated pair at every centre remain.
The original terminal conditions (including no midpoint chart) are retained. -/
def Finish : Prop := ∀ {U : Type} [Fintype U] [DecidableEq U]
  (H : SimpleGraph U) [DecidableRel H.Adj] (rot : Data H),
  SphericalSixStarSupply.Sphere H rot → (∀ v, H.degree v = 5 ∨ H.degree v = 6) →
  Remaining rot → (∀ marks : U → Prop, ¬ MidpointSubdivision.Pattern rot marks) →
  TriangleFront.Stalled H →
  NativeTwoSeamContinuation.Smaller rot.toRotationSystem →
  NativeSourceReturnFrontier.SourceSmaller rot.toRotationSystem → H.Colorable 4

theorem jointly (ears : CloseFewEars) (finish : Finish) (n : ℕ) :
    NativeAt n ∧ SourceAt n := by
  apply continueJointly ears _ n
  intro U _ _ H adjacent rot sph deg terminal limits pattern front native sources
  have decision : adjacent = (fun _ _ => Classical.propDecidable _) := by
    funext a b
    exact Subsingleton.elim _ _
  subst adjacent
  rcases refine_source rot sph deg native terminal limits with solved | rest
  · exact solved
  exact finish H rot sph deg rest pattern front native sources

theorem through_ninety (n : ℕ) : (n ≤ 90 → NativeAt n) ∧ (n ≤ 90 → SourceAt n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have native {U E : Type} [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]
        (R : RotationSystem.{0, 0, 0} U E) (size : Nat.card R.D = n) (cap : n ≤ 90) :
        NativeTwoSeamContinuation.Smaller R := by
      intro _ _ _ _ _ _ S core geom minimum upper remote odd low strict
      exact (ih (Nat.card S.D) (by omega)).1 (by omega)
        S core geom minimum upper remote odd low rfl
    have sources {U E : Type} [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]
        (R : RotationSystem.{0, 0, 0} U E) (size : Nat.card R.D = n) (cap : n ≤ 90) :
        NativeSourceReturnFrontier.SourceSmaller R := by
      intro _ _ _ H _ rot sph deg strict
      exact (ih (Nat.card H.Dart) (by omega)).2 (by omega)
        H rot sph (fun v => by
          rcases deg v with five | six
          · exact Or.inl ((H.degree_instance_independent v _ _).trans five)
          · exact Or.inr ((H.degree_instance_independent v _ _).trans six)) rfl
    constructor
    · intro cap U E _ _ _ _ R core geom minimum upper remote odd low size
      rcases NativeFewEarFrontier.supplied R core geom minimum upper remote odd low
          (native R size cap) (sources R size cap) with solved | terminal
      · exact solved
      have := OneEarSize.lower R core geom remote terminal
      omega
    · intro cap U _ _ H adjacent rot sph deg size
      have decision : adjacent = (fun _ _ => Classical.propDecidable _) := by
        funext a b
        exact Subsingleton.elim _ _
      subst adjacent
      rcases supplied rot sph deg (native rot.toRotationSystem size cap)
        (sources rot.toRotationSystem size cap) with solved | terminal
      · exact solved
      have eq : Nat.card H.Dart + 12 = 6 * Fintype.card U :=
        FewEarSize.darts _ (ofSimple rot sph)
      have := terminal.large
      omega

theorem bounded (n : ℕ) : (n < 90 → NativeAt n) ∧ (n ≤ 90 → SourceAt n) :=
  ⟨fun h => (through_ninety n).1 h.le, (through_ninety n).2⟩

theorem at_contact {U : Type} [Fintype U] [DecidableEq U] {H : SimpleGraph U}
    [adj : DecidableRel H.Adj] (rot : Data H) (sph : SphericalSixStarSupply.Sphere H rot)
    (deg : ∀ v, H.degree v = 5 ∨ H.degree v = 6) (x : U) (six : H.degree x = 6)
    (simple : ¬ Split H x) (smaller : NativeTwoSeamContinuation.Smaller rot.toRotationSystem) :
    H.Colorable 4 := by
  have decision : adj = (fun _ _ => Classical.propDecidable _) := by
    funext a b
    exact Subsingleton.elim _ _
  subst adj
  exact ContactSelection.reduce rot sph deg x six simple smaller

theorem colourable {U : Type} [Fintype U] [DecidableEq U] {H : SimpleGraph U}
    [DecidableRel H.Adj] (rot : Data H) (sph : SphericalSixStarSupply.Sphere H rot)
    (deg : ∀ v, H.degree v = 5 ∨ H.degree v = 6) (small : Fintype.card U ≤ 17) :
    H.Colorable 4 := by
  have eq : Nat.card H.Dart + 12 = 6 * Fintype.card U :=
    FewEarSize.darts _ (ofSimple rot sph)
  exact (bounded (Nat.card H.Dart)).2 (by omega) H rot sph deg rfl

end
end FourColor.FiveSixSeventeen
