import MettapediaFourColor.LocalCapPentagon

/-!
# Consequences for one-pair progress and spherical supply

At a pentagon the two sets of available marks must have at least
thirteen distinct edges between them, unless an exchange succeeds or
one set spans two large faces. The marks are choices, not simultaneous
edits. The hypotheses here concern actual rotations and matchings.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24SimpleGraphTaitBridge
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

theorem facial_five (d : G.Dart) (len : ShortFaces.size D.toRotationSystem
    (dartOrbitFace D.toRotationSystem d) = 5) : Five G d.fst d.snd := by
  let R := D.toRotationSystem
  have next (u : G.Dart) : (R.phi u).fst = u.snd := D.vertexRotation_fst _
  let a := R.phi d
  let b := R.phi a
  let c := R.phi b
  let e := R.phi c
  have stop : R.phi e = d := by
    have t := (phi_isCycleOn_faceOrbit R d).pow_card_apply (R.mem_faceOrbit_self d)
    unfold ShortFaces.size at len
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at len
    rwa [len] at t
  have h := next e
  rw [stop] at h
  exact ⟨c.snd,b.snd,a.snd,h.symm ▸ ((next c) ▸ e.adj.symm),
    (next b) ▸ c.adj.symm,(next a) ▸ b.adj.symm,(next d) ▸ a.adj.symm⟩

def Broad (G F H : SimpleGraph V) (x y : V) :=
  Barrier G F x y ∧ Barrier G H x y ∧
  7 ≤ size (marks G F) ∧ 7 ≤ size (marks G H) ∧ 13 ≤ size (marks G F ⊔ marks G H)

include sphere in
theorem choices (g : Geometry G) (internal : CubicDualInternallySixConnected G)
    (d : G.Dart) (five : Five G d.fst d.snd) (p : Partner G F H d.fst d.snd) :
    Success G F ∨ Success G H ∨ Broad G F H d.fst d.snd ∨ Span D F d ∨ Span D H d := by
  rcases dichotomy D sphere g internal d p with t|b|s
  · exact .inl t
  · rcases dichotomy D sphere g internal d p.symm with t|c|s
    · exact .inr (.inl t)
    · rcases seven_or_finish sphere g p five b with t|a
      · exact .inl t
      rcases seven_or_finish sphere g p.symm five c with t|l
      · exact .inr (.inl t)
      have := Belt.shared p
      exact .inr (.inr (.inl ⟨b,c,a,l,by omega⟩))
    exact .inr (.inr (.inr (.inr s)))
  exact .inr (.inr (.inr (.inl s)))

include sphere in
theorem gain (g : Geometry G) (internal : CubicDualInternallySixConnected G)
    {q : V → F2} {U : Finset V} (state : Narrow G q U)
    (d : G.Dart) (five : Five G d.fst d.snd) (p : Partner G F H d.fst d.snd)
    (small : size (marks G F ⊔ marks G H) < 13) (f : ¬Span D F d) (h : ¬Span D H d) :
    ∃ r, Better G q r := by
  apply gain_of_tait g state
  rcases choices D sphere g internal d five p with t|t|t|t|t
  · exact t.colour g
  · exact t.colour g
  · exact (small.not_ge t.2.2.2.2).elim
  · exact (f t).elim
  exact (h t).elim

theorem of_minimal (sm : GraphBackedVertexMinimalTaitCounterexample D)
    (d : G.Dart) (five : Five G d.fst d.snd) (p : Partner G F H d.fst d.snd) :
    Broad G F H d.fst d.snd ∨ Span D F d ∨ Span D H d := by
  have g := geometry_of_minimal D sm
  have nt := graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable D sm
  have k := cubicDualInternallySixConnected_of_vertexMinimalTaitCounterexample D sm
  exact ((choices D sm.toBridgelessSphericalCubicMapData g k d five p).resolve_left
    (fun s => nt (s.colour g))).resolve_left (fun s => nt (s.colour g))

def Selected (f : OrbitFace D.toRotationSystem) :=
  ShortFaces.Good D.toRotationSystem f ∧
  ∃ d : G.Dart, dartOrbitFace D.toRotationSystem d = f ∧
    (ShortFaces.across D.toRotationSystem d = 5 ∨ ShortFaces.across D.toRotationSystem d = 6) ∧
    (∃ F H, Partner G F H d.fst d.snd) ∧
    ∀ F H, Partner G F H d.fst d.snd → Contact.FourWays D F H d ∧
      (Broad G F H d.fst d.snd ∨ Span D F d ∨ Span D H d)

theorem twelve (sm : GraphBackedVertexMinimalTaitCounterexample D) :
    12 ≤ (Finset.univ.filter (Selected D)).card := by
  apply le_trans (Contact.of_minimal D sm)
  apply Finset.card_le_card
  intro f h
  obtain ⟨good,d,e,opp,u,v⟩ := (Finset.mem_filter.mp h).2
  have five := facial_five D d (e.symm ▸ good.1)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,good,d,e,opp,u,
    fun F H p => ⟨v F H p,of_minimal D sm d five p⟩⟩

end
end FourColor.Augment.Local.Cap
