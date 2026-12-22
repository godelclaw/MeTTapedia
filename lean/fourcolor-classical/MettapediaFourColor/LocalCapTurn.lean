import MettapediaFourColor.LocalCapMeeting

/-!
# The order of the two cuts at a short face

At a face containing the original common edge, the ends and the
next vertices on either side agree on the two shore bits. On a
pentagon or a hexagon that leaves at most two consecutive places
for disagreement. The two opposite disagreements cannot be adjacent.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality FaceCut
open GoertzelV24OrbitFaceCyclicOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) {x y : V}

def Sector (F H : SimpleGraph V) (x : V) (f : OrbitFace D.toRotationSystem) :=
  ∃ d ∈ orbitFaceDarts D.toRotationSystem f, shore G F x d.fst ∧ ¬shore G H x d.fst

theorem Crossing.sector {f : OrbitFace D.toRotationSystem} (p : Partner G F H x y)
    (a : ¬shore G F x y) (c : Crossing D F H x f) : Sector D F H x f := by
  obtain ⟨d,u,e,l,r⟩ := c.2.2.1
  by_cases t : shore G F x d.fst
  · exact ⟨d,u,t,l⟩
  have v := ((mem_orbitFaceDarts_iff D.toRotationSystem f _).mpr
    ((dartOrbitFace_phi_eq D.toRotationSystem d).trans
      ((mem_orbitFaceDarts_iff D.toRotationSystem f d).mp u)))
  refine ⟨_,v,?_⟩
  have z : (D.toRotationSystem.phi d).fst = d.snd := D.vertexRotation_fst _
  rw [z]
  exact ⟨Classical.byContradiction fun n => (cut p a d.adj).mp e (iff_of_false t n),r⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem agree_near [Finite V] (p : Partner G F H x y) (a : ¬shore G F x y) (b : ¬shore G H x y)
    {i : V} (near : i = x ∨ G.Adj x i ∨ G.Adj y i) : shore G F x i ↔ shore G H x i := by
  rcases near with rfl|e|e
  · exact iff_of_true (.refl _) (.refl _)
  · by_cases eq : y = i
    · subst i; exact iff_of_false a b
    exact iff_of_true (arm p e eq).reachable (arm p.symm e eq).reachable
  by_cases eq : x = i
  · subst i; exact iff_of_true (.refl _) (.refl _)
  exact iff_of_false (fun z => a (z.trans (arm p.rev e eq).symm.reachable))
    (fun z => b (z.trans (arm p.rev.symm e eq).symm.reachable))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem nonadjacent [Finite V] (p : Partner G F H x y) (a : ¬shore G F x y) (b : ¬shore G H x y)
    {i j : V} (l : shore G F x i ∧ ¬shore G H x i)
    (r : shore G H x j ∧ ¬shore G F x j) : i ≠ j ∧ ¬G.Adj i j := by
  refine ⟨fun h => l.2 (h.symm ▸ r.1),fun e => ?_⟩
  have f := (cut p a e).mpr (fun t => r.2 (t.mp l.1))
  have h := (cut p.symm b e).mpr (fun t => l.2 (t.mpr r.1))
  have w := (p.shared i j).mp ⟨Belt.sub f,Belt.sub h⟩
  rcases Sym2.eq_iff.mp w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact l.2 (.refl _)
  exact r.2 (.refl _)

theorem far_index (d : G.Dart) {i : V} (z : G.Dart)
    (inc : z ∈ orbitFaceDarts D.toRotationSystem (face D d)) (first : z.fst = i)
    (far : ∀ u, u = d.fst ∨ u = d.snd → ¬G.Adj u i) :
    ∃ k : ℕ, 3 ≤ k ∧ k+1 < ShortFaces.size D.toRotationSystem (face D d) ∧
      ((D.toRotationSystem.phi ^ k) d).fst = i := by
  let R := D.toRotationSystem
  let v (k : ℕ) := ((R.phi ^ k) d).fst
  let n := (R.faceOrbit d).card
  unfold ShortFaces.size
  unfold face at inc ⊢
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit] at inc ⊢
  obtain ⟨⟨k,hk⟩,eq⟩ := faceOrbitDartAt_surjective R d ⟨z,inc⟩
  have at_i : v k = i :=
    (congrArg (fun u : {u // u ∈ R.faceOrbit d} => u.val.fst) eq).trans first
  have fin : v n = d.fst := congrArg (fun u : G.Dart => u.fst)
    ((phi_isCycleOn_faceOrbit R d).pow_card_apply (R.mem_faceOrbit_self d))
  have edge (t : ℕ) : G.Adj (v t) (v (t+1)) := by
    unfold v
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact (next_corner D _).1
  have one : v 1 = d.snd := D.vertexRotation_fst _
  have begin' : 3 ≤ k := by
    by_contra! h
    interval_cases k
    · exact far _ (.inr rfl) (at_i ▸ d.adj.symm)
    · rw [one] at at_i
      exact far _ (.inl rfl) (at_i ▸ d.adj)
    have t := edge 1
    rw [one,at_i] at t
    exact far _ (.inr rfl) t
  have last : k+1 ≠ n := by
    intro t
    have e := edge k
    rw [t,fin,at_i] at e
    exact far _ (.inl rfl) e.symm
  exact ⟨k,begin',lt_of_le_of_ne hk last,at_i⟩

theorem middle (d : G.Dart) {i : V} (p : Partner G F H x y)
    (a : ¬shore G F x y) (b : ¬shore G H x y)
    (orientation : (d.fst = x ∧ d.snd = y) ∨ (d.fst = y ∧ d.snd = x))
    (short : ShortFaces.size D.toRotationSystem (face D d) ≤ 6)
    (z : G.Dart) (inc : z ∈ orbitFaceDarts D.toRotationSystem (face D d))
    (first : z.fst = i) (off : ¬(shore G F x i ↔ shore G H x i)) :
    i = ((D.toRotationSystem.phi ^ 3) d).fst ∨
    i = ((D.toRotationSystem.phi ^ 4) d).fst := by
  have far (u : V) (e : u = d.fst ∨ u = d.snd) : ¬ G.Adj u i := by
    intro w
    apply off
    apply agree_near p a b
    rcases orientation with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases e with rfl|rfl <;> tauto
  obtain ⟨k,_,_,at_i⟩ := far_index D d z inc first far
  rcases (show k = 3 ∨ k = 4 by omega) with rfl|rfl
  · exact .inl at_i.symm
  exact .inr at_i.symm

theorem one_sector (d : G.Dart) (p : Partner G F H x y)
    (a : ¬shore G F x y) (b : ¬shore G H x y)
    (orientation : (d.fst = x ∧ d.snd = y) ∨ (d.fst = y ∧ d.snd = x))
    (short : ShortFaces.size D.toRotationSystem (face D d) ≤ 6)
    (s : Sector D F H x (face D d)) (t : Sector D H F x (face D d)) : False := by
  obtain ⟨i,u,l⟩ := s
  obtain ⟨j,w,r⟩ := t
  obtain ⟨ne,off⟩ := nonadjacent p a b l r
  have adj : G.Adj ((D.toRotationSystem.phi ^ 3) d).fst
      ((D.toRotationSystem.phi ^ 4) d).fst := by
    rw [show 4 = 3+1 from rfl, pow_succ',Equiv.Perm.mul_apply]
    exact (next_corner D _).1
  rcases middle D d p a b orientation short i u rfl (fun h => l.2 (h.mp l.1)) with e|e <;>
    rcases middle D d p a b orientation short j w rfl (fun h => r.2 (h.mpr r.1)) with v|v
  · exact ne (e.trans v.symm)
  · exact off (by rw [e,v]; exact adj)
  · exact off (by rw [e,v]; exact adj.symm)
  exact ne (e.trans v.symm)

/-- A face distinct from both incident faces must meet both cuts.
There each cut contributes edges on both sides of the other cut. -/
def Return (F H : SimpleGraph V) (d : G.Dart) :=
  ∃ f, f ≠ face D d ∧ f ≠ face D d.symm ∧
    (Crossing D F H d.fst f ∨ Crossing D H F d.fst f)

variable (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
theorem return_of_failure (g : Geometry G) (d : G.Dart) (p : Partner G F H d.fst d.snd)
    (short : ShortFaces.size D.toRotationSystem (face D d) = 5)
    (nf : ¬Success G F) (nh : ¬Success G H)
    (a : ¬shore G F d.fst d.snd) (b : ¬shore G H d.fst d.snd) :
    Return D F H d := by
  have five := facial_five D d short
  obtain ⟨f,fe,s⟩ := crossing_face D sphere g p five nf a b (face D d.symm)
  obtain ⟨h,he,t⟩ := crossing_face D sphere g p.symm five nh b a (face D d.symm)
  by_cases i : f = face D d
  · subst f
    by_cases j : h = face D d
    · subst h
      exact (one_sector D d p a b (.inl ⟨rfl,rfl⟩) (by omega)
        (s.sector D p a) (t.sector D p.symm b)).elim
    exact ⟨h,j,he,.inr t⟩
  exact ⟨f,i,fe,.inl s⟩

def Obstruction (F H : SimpleGraph V) (d : G.Dart) :=
  (Broad G F H d.fst d.snd ∧ Return D F H d) ∨ Span D F d ∨ Span D H d

include sphere in
theorem exchange_or_return (g : Geometry G) (internal : CubicDualInternallySixConnected G)
    (d : G.Dart) (p : Partner G F H d.fst d.snd)
    (short : ShortFaces.size D.toRotationSystem (face D d) = 5) :
    Success G F ∨ Success G H ∨ Obstruction D F H d := by
  by_cases nf : Success G F
  · exact .inl nf
  by_cases nh : Success G H
  · exact .inr (.inl nh)
  refine .inr (.inr ?_)
  rcases choices D sphere g internal d (facial_five D d short) p with t|t|u|s
  · exact (nf t).elim
  · exact (nh t).elim
  · exact .inl ⟨u,return_of_failure D sphere g d p short nf nh u.1.stop u.2.1.stop⟩
  exact .inr s

def Constrained (f : OrbitFace D.toRotationSystem) :=
  ShortFaces.Good D.toRotationSystem f ∧
  ∃ d : G.Dart, face D d = f ∧ ShortFaces.size D.toRotationSystem (face D d.symm) ≤ 6 ∧
    (∃ F H, Partner G F H d.fst d.snd) ∧
    ∀ F H, Partner G F H d.fst d.snd → Contact.FourWays D F H d ∧ Obstruction D F H d

open GoertzelV24SimpleGraphTaitBridge in
theorem constrained_twelve (sm : GraphBackedVertexMinimalTaitCounterexample D) :
    12 ≤ (Finset.univ.filter (Constrained D)).card := by
  have g := geometry_of_minimal D sm
  have nt := graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable D sm
  have k := cubicDualInternallySixConnected_of_vertexMinimalTaitCounterexample D sm
  apply le_trans (Contact.of_minimal D sm)
  apply Finset.card_le_card
  intro f h
  obtain ⟨good,d,e,opp,u,v⟩ := (Finset.mem_filter.mp h).2
  have other : ShortFaces.size D.toRotationSystem (face D d.symm) ≤ 6 := by
    change ShortFaces.size D.toRotationSystem (face D d.symm) = 5 ∨
      ShortFaces.size D.toRotationSystem (face D d.symm) = 6 at opp
    omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,good,d,e,other,u,fun F H p => ⟨v F H p,?_⟩⟩
  have h := exchange_or_return D sm.toBridgelessSphericalCubicMapData g k d p
    (by unfold face; rw [e]; exact good.1)
  exact (h.resolve_left (fun s => nt (s.colour g))).resolve_left fun s => nt (s.colour g)

end
end FourColor.Augment.Local.Cap
