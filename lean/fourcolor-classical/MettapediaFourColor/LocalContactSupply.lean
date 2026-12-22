import MettapediaFourColor.LocalContactPivot
import MettapediaFourColor.LocalMinimalInput

/-!
# Four alternative marks at a geometrically supplied edge

An edge of contact between a pentagon and another short face admits
a choice on either face from each of the two matchings. The four
destinations are different. This gives geometric branching in a least
obstruction. It does not assert that a branch decreases deficiency.
-/

namespace FourColor.Augment.Local.Contact
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24SimpleGraphTaitBridge
open GoertzelV24FaceDualConnectedness Partner

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

abbrev edge (z : G.Dart) := s(z.fst,z.snd)

def FourWays (F H : SimpleGraph V) (d : G.Dart) : Prop :=
  ∃ a b c e, turn D F d a ∧ turn D F d.symm b ∧ turn D H d c ∧ turn D H d.symm e ∧
    edge a ≠ edge b ∧ edge a ≠ edge c ∧ edge a ≠ edge e ∧
    edge b ≠ edge c ∧ edge b ≠ edge e ∧ edge c ≠ edge e

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem different {d z w : G.Dart} (p : Partner G F H d.fst d.snd)
    (u : Site G F z.fst z.snd) (v : Site G H w.fst w.snd) (n : edge z ≠ edge d) :
    edge z ≠ edge w := by
  intro t
  apply n
  apply (p.shared _ _).mp
  have b := v.choose_spec.mark.1
  refine ⟨u.choose_spec.mark.1,?_⟩
  rcases Sym2.eq_iff.mp t with ⟨a,c⟩|⟨a,c⟩
  · rw [a,c]; exact b
  rw [a,c]; exact b.symm

include sphere in
theorem four (g : Geometry G) (d : G.Dart)
    (five : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem d) = 5)
    (other : ShortFaces.across D.toRotationSystem d = 5 ∨
      ShortFaces.across D.toRotationSystem d = 6)
    (p : Partner G F H d.fst d.snd) :
    Escape G d.fst d.snd F 1 ∨ Escape G d.fst d.snd H 1 ∨ FourWays D F H d := by
  rcases moves D sphere g d five other p with h|⟨a,b,u,v,t⟩
  · exact .inl h
  right
  rcases moves D sphere g d five other p.symm with h|⟨c,e,w,z,r⟩
  · exact .inl h
  have ne : edge b ≠ edge d := by
    intro eq
    exact v.2.2 (eq.trans (Sym2.eq_swap (a := d.fst) (b := d.snd)))
  exact .inr ⟨a,b,c,e,u,v,w,z,t,
    different p u.2.1 w.2.1 u.2.2, different p u.2.1 z.2.1 u.2.2,
    different p v.2.1 w.2.1 ne, different p v.2.1 z.2.1 ne,r⟩

include sphere in
theorem girth (g : Geometry G) (f : OrbitFace D.toRotationSystem) :
    5 ≤ ShortFaces.size D.toRotationSystem f := by
  classical
  let R := D.toRotationSystem
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq R f
  unfold ShortFaces.size
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  let n := (R.faceOrbit d).card
  change 5 ≤ n
  have pos : 0 < n := Finset.card_pos.mpr ⟨_,R.mem_faceOrbit_self d⟩
  have h : (R.phi ^ n) d = d :=
    (phi_isCycleOn_faceOrbit R d).pow_card_apply (R.mem_faceOrbit_self d)
  let a := R.phi d
  let b := R.phi a
  let c := R.phi b
  have r := around_rho D sphere g
  have e := next_corner D d
  have j := next_corner D a
  have k := next_corner D b
  have m := next_corner D c
  have s : d.fst ≠ b.fst := (r.away e.1.symm).symm.trans_eq e.2
  have t : a.fst ≠ c.fst := (r.away j.1.symm).symm.trans_eq j.2
  have z := congrArg (fun x : G.Dart => x.fst) h
  by_contra! less
  interval_cases n
  · exact e.1.ne (show a.fst = d.fst from z).symm
  · exact s (show b.fst = d.fst from z).symm
  · exact g.triangle e.1 j.1 ((show c.fst = d.fst from z) ▸ k.1)
  exact t (g.square e.1 j.1 k.1 ((show (R.phi c).fst = d.fst from z) ▸ m.1) s)

def Branching (f : OrbitFace D.toRotationSystem) : Prop :=
  ShortFaces.Good D.toRotationSystem f ∧
  ∃ d : G.Dart, dartOrbitFace D.toRotationSystem d = f ∧
    (ShortFaces.across D.toRotationSystem d = 5 ∨ ShortFaces.across D.toRotationSystem d = 6) ∧
    (∃ F H, Partner G F H d.fst d.snd) ∧
    ∀ F H, Partner G F H d.fst d.snd → FourWays D F H d

include sphere in
theorem supply (g : Geometry G) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    TaitColorable G ∨ 12 ≤ (Finset.univ.filter (Branching D)).card := by
  by_cases nt : TaitColorable G
  · exact .inl nt
  right
  let R := D.toRotationSystem
  apply le_trans (ShortFaces.twelve R sphere (girth D sphere g))
  apply Finset.card_le_card
  intro f h
  have ok := (Finset.mem_filter.mp h).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,ok,?_⟩
  obtain ⟨d,m,t⟩ : ∃ d ∈ orbitFaceDarts R f,
      ShortFaces.across R d = 5 ∨ ShortFaces.across R d = 6 := by
    rcases ok.2 with ⟨d,m,u⟩|le
    · exact ⟨d,m,.inl u⟩
    obtain ⟨d,u⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) le)
    exact ⟨d,(Finset.mem_filter.mp u).1,.inr (Finset.mem_filter.mp u).2⟩
  have e := (mem_orbitFaceDarts_iff R _ _).mp m
  have five : ShortFaces.size R (dartOrbitFace R d) = 5 := e.symm ▸ ok.1
  refine ⟨d,e,t,?_,?_⟩
  · obtain ⟨_,s⟩ := all _ _ d.adj
    obtain ⟨_,_,u⟩ := s.equalize g nt
    exact u.partners g
  intro F H p
  rcases four D sphere g d five t p with u|u|u
  · exact (nt (u.colour p g)).elim
  · exact (nt (u.colour p.symm g)).elim
  exact u

/-- Only one-zero fields are taken from smaller maps. The continuation
uses no independent configuration certificates or discharging rules. -/
theorem of_minimal (sm : GraphBackedVertexMinimalTaitCounterexample D) :
    12 ≤ (Finset.univ.filter (Branching D)).card :=
  (supply D sm.toBridgelessSphericalCubicMapData (geometry_of_minimal D sm)
    (fun _ _ h => single_of_minimal D sm h)).resolve_left
      (graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable D sm)

end
end FourColor.Augment.Local.Contact
