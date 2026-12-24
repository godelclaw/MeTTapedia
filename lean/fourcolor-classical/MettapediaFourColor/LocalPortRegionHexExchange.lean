import MettapediaFourColor.LocalPortRegionDetour

/-!
# An actual hexagonal face at the shared edge

A split between the first and fourth internal vertices of the detour
supplies a new pair with a ready matching. In a residual geometry the
four vertices must therefore all lie on one alternating component.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceCyclicOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H P : SimpleGraph V} {d : K.Dart} {x y : V}

include sphere g in
theorem clear (p : Partner K F H x y) (sub : P ≤ K)
    (path : P.Reachable x y) (ok : Separate F H P) :
    ∃ S, Whole F H S ∧ Ready K (sew S H F) := by
  obtain ⟨S,h,off⟩ := (avoid_iff sub).mpr ok
  exact ⟨_,h,(Five.ready_iff sphere g (exchange p h)).mpr (path.mono off)⟩

abbrev fourth (D : Data K) (d : K.Dart) :=
  ((D.toRotationSystem.phi ^ 4) d).snd

include sphere g in
theorem hexagon (p : Partner K F H d.fst d.snd)
    (len : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem d) = 6)
    (split : ¬ (F ⊔ H).Reachable (Contact.arm D d) (fourth D d)) :
    ∃ S, Whole F H S ∧ Ready K (sew S H F) := by
  let R := D.toRotationSystem
  have step (u : K.Dart) : (R.phi u).fst = u.snd ∧ (R.phi u).snd = around D u.snd u.fst :=
    ⟨D.vertexRotation_fst _,(around_eq D u.adj.symm).symm⟩
  have endAt : (R.phi ^ 6) d = d := by
    have t := (phi_isCycleOn_faceOrbit R d).pow_card_apply (R.mem_faceOrbit_self d)
    unfold ShortFaces.size at len
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at len
    rwa [len] at t
  let a := R.phi d
  let b := R.phi a
  let c := R.phi b
  let e := R.phi c
  let f := R.phi e
  have edge (u : K.Dart) : K.Adj u.snd (R.phi u).snd := (step u).1 ▸ (R.phi u).adj
  have diff (u : K.Dart) : u.snd ≠ (R.phi (R.phi u)).snd := by
    have t := (step (R.phi u)).2
    rw [(step u).1] at t
    exact (around_rho D sphere g |>.away (edge u).symm).symm.trans_eq t.symm
  have z : R.phi f = d := endAt
  have w : f.snd = d.fst := (step f).1.symm.trans (congrArg (fun u : K.Dart => u.fst) z)
  have last : K.Adj d.fst e.snd := w ▸ (edge e).symm
  have ey : e.snd ≠ d.snd := (diff e).trans_eq (congrArg (fun u : K.Dart => u.snd) z)
  have ax : a.snd ≠ d.fst := (step d).2.trans_ne (around_rho D sphere g |>.away d.adj.symm)
  have gap : ¬ (F ⊔ H).Reachable a.snd e.snd := by
    change ¬ (F ⊔ H).Reachable (Contact.arm D d) e.snd at split
    rw [show a.snd = Contact.arm D d from (step d).2]
    exact split
  obtain ⟨S,h,path⟩ := detour p.rev g (edge d) (edge a) (edge b) (edge c) last
    ax ey (diff d) ((diff c).trans_eq w).symm gap
  exact ⟨_,h,(Five.ready_iff sphere g (exchange p h)).mpr path.symm⟩

variable {z : V → F2} {U : Finset V}

include sphere g in
theorem hexagon_gain (state : Narrow K z U) (p : Partner K F H d.fst d.snd)
    (len : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem d) = 6)
    (split : ¬ (F ⊔ H).Reachable (Contact.arm D d) (fourth D d)) :
    ∃ q, Better K z q := by
  obtain ⟨_,_,u,_,v,w⟩ := hexagon sphere g p len split
  exact gain_of_tait g state (duet_finish g u v w)

include sphere g in
theorem residual_hexagon (state : Residual K (around D) z U) (p : Partner K F H d.fst d.snd)
    (len : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem d) = 6) :
    (F ⊔ H).Reachable (Contact.arm D d) (fourth D d) := by
  by_contra n
  obtain ⟨_,h,u⟩ := hexagon sphere g p len n
  have t := exchange p h
  exact (state.sites t).1 ((Five.ready_iff sphere g t).mp u)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
