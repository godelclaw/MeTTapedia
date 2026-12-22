import MettapediaFourColor.LocalTwelveFaces
import MettapediaFourColor.LocalMarkTravel

/-!
# An exchange can branch at a short facial contact

For a marked edge between a pentagon and another five- or six-sided
face, either a single change of partner suffices to finish, or the same
perfect matching supports two distinct new marks. The two sides are
actual facial walks of the given rotation. Their targets cannot
coincide, by girth and the cyclic order at the ends of the edge.
-/
namespace FourColor.Augment.Local.Contact
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder Partner

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

variable {V : Type} {G F H : SimpleGraph V} {x y u v i j : V}

/-- One of the two arms or a vertex next to an arm. -/
def Near (G : SimpleGraph V) (u v i : V) :=
  i = u ∨ i = v ∨ G.Adj u i ∨ G.Adj v i

theorem Near.rev (h : Near G u v i) : Near G v u i := by
  rcases h with a|a|a|a
  · exact .inr (.inl a)
  · exact .inl a
  · exact .inr (.inr (.inr a))
  exact .inr (.inr (.inl a))

variable [Fintype V] [DecidableRel G.Adj]

theorem far (g : Geometry G) (xy : G.Adj x y) (xu : G.Adj x u) (yv : G.Adj y v)
    (vx : v ≠ x) (xi : G.Adj x i) (iy : i ≠ y) (iu : i ≠ u) : ¬Near G u v i := by
  rintro (a|rfl|e|e)
  · exact iu a
  · exact g.triangle xy yv xi.symm
  · exact g.triangle xu e xi.symm
  exact iy (g.square xy yv e xi.symm vx.symm).symm

variable [DecidableEq V] (D : Data G)
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

abbrev arm (d : G.Dart) := around D d.snd d.fst
abbrev lastArm (d : G.Dart) := back (around D) d.fst d.snd

def turn (F : SimpleGraph V) (d z : G.Dart) :=
  dartOrbitFace D.toRotationSystem z = dartOrbitFace D.toRotationSystem d ∧
  Site G F z.fst z.snd ∧ s(z.fst,z.snd) ≠ s(d.fst,d.snd)

def fork (F : SimpleGraph V) (d : G.Dart) :=
  ∃ z w, turn D F d z ∧ turn D F d.symm w ∧ s(z.fst,z.snd) ≠ s(w.fst,w.snd)

omit [DecidableEq V] in
private theorem endArm (g : Geometry G) (r : Rho G (around D))
    (xv : G.Adj x v) (e : around D x v = y) :
    v = back (around D) x y := by
  rw [← e]
  exact (r.three g xv).2.2.symm

private theorem next (d : G.Dart) :
    (D.toRotationSystem.phi d).fst = d.snd ∧
    (D.toRotationSystem.phi d).snd = around D d.snd d.fst :=
  ⟨D.vertexRotation_fst _,(around_eq D d.adj.symm).symm⟩

private theorem cycle (d : G.Dart) {n : ℕ}
    (h : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem d) = n) :
    (D.toRotationSystem.phi ^ n) d = d := by
  let R := D.toRotationSystem
  have t := (phi_isCycleOn_faceOrbit R d).pow_card_apply (R.mem_faceOrbit_self d)
  unfold ShortFaces.size at h
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at h
  rwa [h] at t

include sphere in
theorem pentagon (g : Geometry G) (d : G.Dart)
    (len : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem d) = 5)
    (p : Partner G F H d.fst d.snd) (no : ¬(G \ F).Reachable d.fst d.snd) :
    ∃ z, turn D F d z ∧ (z.fst = arm D d ∨ z.snd = lastArm D d) ∧
      Near G (arm D d) (lastArm D d) z.fst ∧ Near G (arm D d) (lastArm D d) z.snd := by
  let R := D.toRotationSystem
  let a := R.phi d
  let b := R.phi a
  let c := R.phi b
  let e := R.phi c
  have r := around_rho D sphere g
  have A : G.Adj d.snd a.snd := (next D d).1 ▸ a.adj
  have B : G.Adj a.snd b.snd := (next D a).1 ▸ b.adj
  have C : G.Adj b.snd c.snd := (next D b).1 ▸ c.adj
  have stop : R.phi e = d := cycle D d len
  have t := next D e
  rw [stop,(next D c).1] at t
  have X : G.Adj d.fst c.snd := t.1.symm ▸ ((next D c).1 ▸ e.adj.symm)
  have last : c.snd = lastArm D d :=
    endArm D g r X (by rw [t.1]; exact t.2.symm)
  have arm₀ : a.snd = arm D d := (next D d).2
  have ax : a.snd ≠ d.fst := arm₀ ▸ r.away d.adj.symm
  have cy : c.snd ≠ d.snd := last ▸ (r.three g d.adj).1
  have ac : a.snd ≠ c.snd := by
    have q := (next D b).2
    rw [(next D a).1] at q
    exact ((r.away B.symm).symm.trans_eq q.symm)
  have same (u : G.Dart) := dartOrbitFace_phi_eq R u
  rw [← arm₀,← last]
  rcases p.rev.two_steps g (fun h => no h.symm) (p.rev.off_arm A ax).reachable
    (p.off_arm X cy).reachable B C ac with w|w
  · refine ⟨b,⟨(same a).trans (same d),?_,?_⟩,.inl (next D a).1,?_,.inr (.inr (.inl B))⟩
    · rw [(next D a).1]; exact w
    · rw [(next D a).1]
      exact fun h => (Sym2.eq_iff.mp h).elim (fun e => ax e.1) (fun e => A.ne e.1.symm)
    rw [(next D a).1]; exact .inl rfl
  refine ⟨c,⟨(same b).trans ((same a).trans (same d)),?_,?_⟩,.inr rfl,?_,.inr (.inl rfl)⟩
  · rw [(next D b).1]; exact w
  · rw [(next D b).1]
    exact fun h => (Sym2.eq_iff.mp h).elim (fun e => cy e.2) (fun e => X.ne e.2.symm)
  rw [(next D b).1]; exact .inr (.inr (.inr C.symm))

include sphere in
theorem hexagon (g : Geometry G) (d : G.Dart)
    (len : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem d) = 6)
    (p : Partner G F H d.fst d.snd) (no : ¬Escape G d.fst d.snd F 1) :
    ∃ z, turn D F d z ∧ Near G (arm D d) (lastArm D d) z.fst ∧
      Near G (arm D d) (lastArm D d) z.snd := by
  let R := D.toRotationSystem
  let a := R.phi d
  let b := R.phi a
  let c := R.phi b
  let e := R.phi c
  let f := R.phi e
  have r := around_rho D sphere g
  have A : G.Adj d.snd a.snd := (next D d).1 ▸ a.adj
  have B : G.Adj a.snd b.snd := (next D a).1 ▸ b.adj
  have C : G.Adj b.snd c.snd := (next D b).1 ▸ c.adj
  have E : G.Adj c.snd e.snd := (next D c).1 ▸ e.adj
  have stop : R.phi f = d := cycle D d len
  have t := next D f
  rw [stop,(next D e).1] at t
  have X : G.Adj d.fst e.snd := t.1.symm ▸ ((next D e).1 ▸ f.adj.symm)
  have last : e.snd = lastArm D d :=
    endArm D g r X (by rw [t.1]; exact t.2.symm)
  have arm₀ : a.snd = arm D d := (next D d).2
  have ax : a.snd ≠ d.fst := arm₀ ▸ r.away d.adj.symm
  have ey : e.snd ≠ d.snd := last ▸ (r.three g d.adj).1
  have ac : a.snd ≠ c.snd := by
    have q := (next D b).2
    rw [(next D a).1] at q
    exact (r.away B.symm).symm.trans_eq q.symm
  have be : b.snd ≠ e.snd := by
    have q := (next D c).2
    rw [(next D b).1] at q
    exact (r.away C.symm).symm.trans_eq q.symm
  have by' : b.snd ≠ d.snd := by
    have q := (next D a).2
    rw [(next D d).1] at q
    exact q.trans_ne (r.away A.symm)
  have bx : b.snd ≠ d.fst := fun z => g.triangle A B (z ▸ d.adj)
  have same (u : G.Dart) := dartOrbitFace_phi_eq R u
  obtain ⟨i,j,m,l⟩ := p.rev.six_link g (fun h => no h.rev) A B C E X ax ey ac be
  have site := (p.rev.sites g (fun h => no (.here h.symm))).mpr l
  have diff := middle_ne m A X ax ey by' bx
  rw [Sym2.eq_swap (a := d.snd) (b := d.fst)] at diff
  rw [← arm₀,← last]
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨b,⟨(same a).trans (same d),?_,?_⟩,?_,.inr (.inr (.inl B))⟩
    · rw [(next D a).1]; exact site
    · rw [(next D a).1]; exact diff
    rw [(next D a).1]; exact .inl rfl
  · refine ⟨c,⟨(same b).trans ((same a).trans (same d)),?_,?_⟩,?_,.inr (.inr (.inr E.symm))⟩
    · rw [(next D b).1]; exact site
    · rw [(next D b).1]; exact diff
    rw [(next D b).1]; exact .inr (.inr (.inl B))
  refine ⟨e,⟨(same c).trans ((same b).trans ((same a).trans (same d))),?_,?_⟩,?_,.inr (.inl rfl)⟩
  · rw [(next D c).1]; exact site
  · rw [(next D c).1]; exact diff
  rw [(next D c).1]; exact .inr (.inr (.inr E.symm))

include sphere in
/-- The two incident faces supply different moves on the *same* F. -/
theorem moves (g : Geometry G) (d : G.Dart)
    (five : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem d) = 5)
    (other : ShortFaces.across D.toRotationSystem d = 5 ∨
      ShortFaces.across D.toRotationSystem d = 6)
    (p : Partner G F H d.fst d.snd) :
    Escape G d.fst d.snd F 1 ∨ fork D F d := by
  by_cases no : Escape G d.fst d.snd F 1
  · exact .inl no
  right
  obtain ⟨z,k,h,_⟩ := pentagon D sphere g d five p (fun e => no (.here e))
  obtain ⟨w,l,a,b⟩ : ∃ w, turn D F d.symm w ∧ Near G (arm D d.symm) (lastArm D d.symm) w.fst ∧
      Near G (arm D d.symm) (lastArm D d.symm) w.snd := by
    rcases other with o|o
    · obtain ⟨w,l,_,u,v⟩ := pentagon D sphere g d.symm o p.rev (fun e => no (.here e.symm))
      exact ⟨w,l,u,v⟩
    exact hexagon D sphere g d.symm o p.rev (fun e => no e.rev)
  refine ⟨z,w,k,l,?_⟩
  have r := around_rho D sphere g
  have xx := r.three g d.adj
  have yy := r.three g d.adj.symm
  have out₁ : ¬ Near G (arm D d.symm) (lastArm D d.symm) (arm D d) := fun near =>
    far g d.adj.symm (r.near (r.near d.adj.symm)) (r.near d.adj) (r.away d.adj)
      (r.near d.adj.symm) (r.away d.adj.symm) yy.2.1.symm near.rev
  have out₂ : ¬ Near G (arm D d.symm) (lastArm D d.symm) (lastArm D d) :=
    far g d.adj (r.near d.adj) (r.near (r.near d.adj.symm)) yy.1
      (r.near (r.near d.adj)) xx.1 xx.2.1
  intro eq
  rcases h with e|e <;> rcases Sym2.eq_iff.mp eq with u|u
  · exact out₁ ((e.symm.trans u.1).symm ▸ a)
  · exact out₁ ((e.symm.trans u.1).symm ▸ b)
  · exact out₂ ((e.symm.trans u.2).symm ▸ b)
  exact out₂ ((e.symm.trans u.2).symm ▸ a)

end
end FourColor.Augment.Local.Contact
