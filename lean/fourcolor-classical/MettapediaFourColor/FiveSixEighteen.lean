import MettapediaFourColor.SixContactRigidity

/-!
# A uniform source proof through eighteen vertices

The induction on smaller maps uses the strengthened auxiliary bound.
At order eighteen a saturated split contact graph supplies the periodic
construction from its own geometry. No rotation list is needed.
-/
namespace FourColor.FiveSixEighteen

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open FiveSixJointInduction FiveSixCoverage ContactSelection EulerianSphere
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rot : Data G) (sph : SphericalSixStarSupply.Sphere G rot)
  (deg : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

include sph deg in
theorem frame (order : Fintype.card V = 18)
    (contact : ∀ v, ∃ w, G.Adj v w ∧ G.degree w = 6)
    (split : Stuck G (sixes G))
    (unmatched : ¬ OriginalMatchedWheelColouring.HasMatchedSix rot)
    (filled : FiveRimSaturation.Filled G) : Nonempty (ContactBelt.Frame G 6) := by
  have count : (sixes G).card = 6 := by
    rw [sixes,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      SphericalSixStarSupply.defects_twelve G rot sph deg,order]
  have cl : Cluster G (sixes G) :=
    ⟨Finset.card_pos.mp (by omega),fun v => (mem_sixes v).mp,fun _ _ v _ => (mem_sixes v).mpr⟩
  obtain ⟨row⟩ := SixContactCycle.ring rot sph deg cl split count filled
  exact SixContactCycle.recognize rot sph deg unmatched filled order contact row

include sph deg in
/-- At every order a closed set of six centres either admits an earlier
move or exhausts the sphere and supplies the periodic colouring. -/
theorem component {S : Finset V} (cl : Cluster G S) (size : S.card = 6)
    (native : NativeTwoSeamContinuation.Smaller rot.toRotationSystem) : G.Colorable 4 := by
  by_cases matched : OriginalMatchedWheelColouring.HasMatchedSix rot
  · exact OriginalMatchedWheelColouring.colourable rot sph deg matched native
  rcases NativeFiveSixColouringAlternative.colourable_or_filled rot sph deg with solved | filled
  · exact solved
  by_cases split : Stuck G S
  · obtain ⟨row⟩ := SixContactCycle.ring rot sph deg cl split size filled
    obtain ⟨_,⟨piece⟩⟩ := SixContactCycle.rigid rot sph deg matched filled row
    exact ContactBelt.colourable piece
  unfold Stuck at split
  push Not at split
  obtain ⟨x,hx,simple⟩ := split
  exact ContactSelection.reduce rot sph deg x (cl.six x hx) simple native

include sph deg in
theorem no_six (rest : FiveSixSeventeen.Remaining rot) {S : Finset V} (cl : Cluster G S) :
    S.card = 5 ∨ 7 ≤ S.card := by
  have lower := rest.clusters S cl
  by_contra! h
  have all : Stuck G S := fun x hx => rest.split x ((mem_sixes x).mpr (cl.six x hx))
  obtain ⟨row⟩ := SixContactCycle.ring rot sph deg cl all (by omega) rest.previous.2.2.2
  obtain ⟨_,⟨piece⟩⟩ :=
    SixContactCycle.rigid rot sph deg rest.previous.2.2.1 rest.previous.2.2.2 row
  exact (rest.no_belt 6).false piece

include sph deg in
theorem residual_size (rest : FiveSixSeventeen.Remaining rot) :
    19 ≤ Fintype.card V := by
  have s := rest.large
  by_contra! h
  exact (rest.no_belt 6).false (frame rot sph deg (by omega) rest.limits.contact rest.split
    rest.previous.2.2.1 rest.previous.2.2.2).some

include sph deg in
theorem at_eighteen (order : Fintype.card V = 18) : G.Colorable 4 := by
  have size : Nat.card rot.toRotationSystem.D = 96 := by
    have := FewEarSize.darts _ (ofSimple rot sph)
    omega
  have native : NativeTwoSeamContinuation.Smaller rot.toRotationSystem := by
    intro _ _ _ _ _ _ S core geom minimum upper remote odd low strict
    have := FewEarSize.darts S geom
    exact (FiveSixSeventeen.through_ninety (Nat.card S.D)).1 (by omega)
      S core geom minimum upper remote odd low rfl
  have sources : NativeSourceReturnFrontier.SourceSmaller rot.toRotationSystem := by
    intro _ _ _ H _ rotation sphere degrees strict
    have eq : Nat.card H.Dart + 12 = 6 * _ := FewEarSize.darts _ (ofSimple rotation sphere)
    exact (FiveSixSeventeen.through_ninety (Nat.card H.Dart)).2 (by omega)
      H rotation sphere (fun v => by
        rcases degrees v with five | six
        · exact Or.inl ((H.degree_instance_independent v _ _).trans five)
        · exact Or.inr ((H.degree_instance_independent v _ _).trans six)) rfl
  rcases OriginalMatchedWheelColouring.supplied rot sph deg native sources with solved | terminal
  · exact solved
  by_cases split : Stuck G (sixes G)
  · have limits := FiveSixCoverage.limits rot sph deg terminal (by omega)
    obtain ⟨piece⟩ := frame rot sph deg order limits.contact split terminal.2.2.1 terminal.2.2.2
    exact ContactBelt.colourable piece
  unfold Stuck at split
  push Not at split
  obtain ⟨x,hx,simple⟩ := split
  exact ContactSelection.reduce rot sph deg x ((mem_sixes x).mp hx) simple native

theorem colourable {U : Type} [Fintype U] [DecidableEq U] {H : SimpleGraph U}
    [adj : DecidableRel H.Adj] (rotation : Data H)
    (sphere : SphericalSixStarSupply.Sphere H rotation)
    (degrees : ∀ v, H.degree v = 5 ∨ H.degree v = 6) (small : Fintype.card U ≤ 18) :
    H.Colorable 4 := by
  rcases Nat.eq_or_lt_of_le small with eq|lt
  · have decision : adj = (fun _ _ => Classical.propDecidable _) := by
      funext a b
      exact Subsingleton.elim _ _
    subst adj
    exact at_eighteen rotation sphere degrees eq
  exact FiveSixSeventeen.colourable rotation sphere degrees (by omega)

end
end FourColor.FiveSixEighteen
