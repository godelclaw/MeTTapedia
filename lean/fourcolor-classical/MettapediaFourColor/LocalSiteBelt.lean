import MettapediaFourColor.LocalFaceSeparation

/-!
# An exchange or a separating set of marks

Fix a perfect matching F. Cut out the edges at which it can share
exactly one edge with a partner. A bypass around this set has a
geometric consequence if only short faces meet the set. We can
relocate the mark while keeping F, and finish with at most one
change of partner at the new mark.
-/
namespace FourColor.Augment.Local.Belt
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder Partner
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable

variable {V : Type} {G F H : SimpleGraph V} {x y i j : V}

def marks (G F : SimpleGraph V) : SimpleGraph V where
  Adj := Site G F
  symm := by
    constructor
    rintro u v ⟨_,p⟩
    exact ⟨_,p.rev⟩
  loopless := by
    constructor
    rintro u ⟨_,p⟩
    exact p.edge.ne rfl

def either (G F : SimpleGraph V) (x y v : V) :=
  (G \ F).Reachable x v ∨ (G \ F).Reachable y v

def Success (G F : SimpleGraph V) :=
  ∃ x y H, Partner G F H x y ∧ Escape G x y F 1

variable [Fintype V] [DecidableRel G.Adj]

theorem Success.colour (w : Success G F) (g : Geometry G) : TaitColorable G := by
  obtain ⟨_,_,_,p,t⟩ := w
  exact t.colour p g

theorem crossing (g : Geometry G) (p : Partner G F H x y)
    (apart : ¬(G \ F).Reachable x y) (e : G.Adj i j)
    (a : either G F x y i) (b : either G F x y j) :
    (marks G F).Adj i j ↔ ¬((G \ F).Reachable x i ↔ (G \ F).Reachable x j) := by
  change Site G F i j ↔ _
  rw [p.sites g apart]
  constructor
  · rintro ⟨_,⟨l,r⟩|⟨l,r⟩⟩ t
    · exact apart ((t.mp l).trans r.symm)
    exact apart ((t.mpr l).trans r.symm)
  intro n
  have f : F.Adj i j := by
    by_contra nf
    have reach : (G \ F).Reachable i j := (show (G \ F).Adj i j from ⟨e,nf⟩).reachable
    exact n ⟨fun h => h.trans reach,fun h => h.trans reach.symm⟩
  refine ⟨f,?_⟩
  by_cases l : (G \ F).Reachable x i
  · exact .inl ⟨l,b.resolve_left fun r => n (iff_of_true l r)⟩
  exact .inr ⟨Classical.byContradiction fun r => n (iff_of_false l r),a.resolve_left l⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem between {a c b : V} (p : Partner G F H x y)
    (l : either G F x y a) (r : either G F x y c)
    (u : G.Adj a b) (v : G.Adj b c) (n : a ≠ c) :
    either G F x y b := by
  by_cases t : F.Adj a b
  · have e : (G \ F).Adj c b := ⟨v.symm,fun h => n (p.first.unique t.symm h.symm)⟩
    exact r.imp (fun k => k.trans e.reachable) (fun k => k.trans e.reachable)
  have e : (G \ F).Adj a b := ⟨u,t⟩
  exact l.imp (fun k => k.trans e.reachable) (fun k => k.trans e.reachable)

private theorem middle_pair {a b c d : V} (p : Partner G F H x y)
    (g : Geometry G) (no : ¬Escape G x y F 1)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (yd : G.Adj y d) (ay : a ≠ y) (dx : d ≠ x)
    (ac : a ≠ c) (bd : b ≠ d) :
    either G F x y b ∧ either G F x y c := by
  have l : either G F x y a := .inl (p.off_arm xa ay).reachable
  have r : either G F x y d := .inr (p.rev.off_arm yd dx).reachable
  by_cases h : either G F x y b
  · exact ⟨h,between p h r bc cd bd⟩
  have k : ¬either G F x y c := fun t => h (between p l t ab bc ac)
  obtain ⟨i,j,m,_,s⟩ := p.six_link g no xa ab bc cd yd ay dx ac bd
  have u : either G F x y i ∧ either G F x y j := by
    rcases s with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨.inl a,.inr b⟩
    exact ⟨.inr b,.inl a⟩
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (h u.2).elim
  · exact (h u.1).elim
  exact (k u.1).elim

variable [DecidableEq V] (D : Data G)
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

def short (F : SimpleGraph V) :=
  ∀ d : G.Dart, Site G F d.fst d.snd →
    ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem d) ≤ 6

include sphere in
theorem covered (g : Geometry G) (d : G.Dart)
    (p : Partner G F H d.fst d.snd) (no : ¬ Escape G d.fst d.snd F 1)
    (cap : ShortFaces.size D.toRotationSystem (dartOrbitFace D.toRotationSystem d) ≤ 6)
    (z : G.Dart)
    (mem : z ∈ orbitFaceDarts D.toRotationSystem (dartOrbitFace D.toRotationSystem d)) :
    either G F d.fst d.snd z.fst := by
  let R := D.toRotationSystem
  let n := (R.faceOrbit d).card
  let v (k : ℕ) := ((R.phi ^ k) d).fst
  have low := Contact.girth D sphere g (dartOrbitFace R d)
  unfold ShortFaces.size at low cap
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at low cap mem
  have fin : v n = v 0 := congrArg (fun u : G.Dart => u.fst)
    ((phi_isCycleOn_faceOrbit R d).pow_card_apply (R.mem_faceOrbit_self d))
  have edge (k : ℕ) : G.Adj (v k) (v (k+1)) := by
    unfold v
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact (next_corner D _).1
  have skip (k : ℕ) : v k ≠ v (k+2) := by
    have h := next_corner D ((R.phi ^ k) d)
    have r := around_rho D sphere g
    unfold v
    rw [pow_succ',pow_succ' R.phi k,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    exact (r.away h.1.symm).symm.trans_eq h.2
  have one : v 1 = d.snd := D.vertexRotation_fst _
  rw [← one] at p no ⊢
  have a : either G F (v 0) (v 1) (v 0) := .inl (.refl _)
  have b : either G F (v 0) (v 1) (v 1) := .inr (.refl _)
  have c : either G F (v 0) (v 1) (v 2) :=
    .inr (p.rev.off_arm (edge 1) (skip 0).symm).reachable
  obtain ⟨⟨k,hk⟩,eq⟩ := faceOrbitDartAt_surjective R d ⟨z,mem⟩
  have eq' : v k = z.fst := congrArg (fun u : {u // u ∈ R.faceOrbit d} => u.val.fst) eq
  rw [← eq']
  change 5 ≤ n at low
  change n ≤ 6 at cap
  change k < n at hk
  by_cases l : n = 5
  · rw [l] at fin hk
    have t : v 4 ≠ v 1 := by
      intro q
      exact g.triangle (edge 1) (edge 2) (by rw [← q]; exact edge 3)
    have u := edge 4
    rw [fin] at u
    have e : either G F (v 0) (v 1) (v 4) := .inl (p.off_arm u.symm t).reachable
    have w := between p c e (edge 2) (edge 3) (skip 2)
    interval_cases k <;> first | exact a | exact b | exact c | exact w | exact e
  have l' : n = 6 := by omega
  rw [l'] at fin hk
  have u := edge 5
  rw [fin] at u
  have t : v 5 ≠ v 1 := by
    have endD : (R.phi ^ 6) d = d := l' ▸
      (phi_isCycleOn_faceOrbit R d).pow_card_apply (R.mem_faceOrbit_self d)
    have back : v 7 = v 1 := by
      unfold v
      rw [show 7 = 6+1 from rfl,pow_succ',Equiv.Perm.mul_apply,endD,pow_one]
    exact (skip 5).trans_eq back
  have e : either G F (v 0) (v 1) (v 5) := .inl (p.off_arm u.symm t).reachable
  have pair := middle_pair p.rev g (fun h => no h.rev)
    (edge 1) (edge 2) (edge 3) (edge 4) u.symm (skip 0).symm t (skip 2) (skip 3)
  have r : either G F (v 0) (v 1) (v 3) := pair.1.symm
  have s : either G F (v 0) (v 1) (v 4) := pair.2.symm
  interval_cases k <;> first | exact a | exact b | exact c | exact r | exact s | exact e

include sphere in
theorem bit_on (g : Geometry G) (no : ¬Success G F)
    (f : OrbitFace D.toRotationSystem)
    (cap : ∀ d ∈ orbitFaceDarts D.toRotationSystem f, Site G F d.fst d.snd →
      ShortFaces.size D.toRotationSystem f ≤ 6) :
    FaceCut.bitOn D (marks G F) f := by
  let R := D.toRotationSystem
  by_cases onFace : ∃ d ∈ orbitFaceDarts R f, Site G F d.fst d.snd
  · obtain ⟨d,h,H,p⟩ := onFace
    have eq := (mem_orbitFaceDarts_iff R f d).mp h
    subst f
    have stop : ¬Escape G d.fst d.snd F 1 := fun e => no ⟨_,_,_,p,e⟩
    refine ⟨(G \ F).Reachable d.fst,?_⟩
    intro z u
    have all := covered D sphere g d p stop (cap d h ⟨H,p⟩)
    have t : (R.phi z).fst = z.snd := D.vertexRotation_fst _
    refine crossing g p (fun e => stop (.here e)) z.adj (all z u) ?_
    rw [← t]
    exact all _ ((mem_orbitFaceDarts_iff R _ _).mpr
      ((dartOrbitFace_phi_eq R z).trans ((mem_orbitFaceDarts_iff R _ _).mp u)))
  refine ⟨fun _ => False,fun d h => iff_of_false (fun t => onFace ⟨d,h,t⟩) ?_⟩
  exact fun q => q Iff.rfl

include sphere in
theorem bits (g : Geometry G) (cap : short D F) (no : ¬Success G F) :
    FaceCut.LocalBits D (marks G F) := by
  intro f
  apply bit_on D sphere g no f
  intro d u t
  rw [← (mem_orbitFaceDarts_iff _ _ _).mp u]
  exact cap d t

include sphere in
/-- Only the faces incident to possible marks need be short. There is
no restriction on the lengths of any other faces or of the bypass. -/
theorem bypass (g : Geometry G) (cap : short D F)
    (p : Partner G F H x y) (path : (G \ marks G F).Reachable x y) :
    Success G F := by
  by_contra no
  exact FaceCut.separates D _ sphere g (bits D sphere g cap no)
    p.edge (show Site G F x y from ⟨H,p⟩) path

end
end FourColor.Augment.Local.Belt
