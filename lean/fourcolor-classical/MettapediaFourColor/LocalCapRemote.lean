import MettapediaFourColor.LocalCapTurn

/-!
# Four distinct edges of a third face

On a face away from the single common mark, a mark of the first
matching lies entirely on one side of the second cut. At the face
supplied by the two-cut argument there are marks on both sides, in
both directions. Thus the four incidences belong to distinct edges.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality FaceCut
open GoertzelV24SimpleGraphTaitBridge
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) {d : G.Dart} {f : OrbitFace D.toRotationSystem}

def Straddles (F H : SimpleGraph V) (x : V) (f : OrbitFace D.toRotationSystem) :=
  Meets D (lower G F H x) f ∧ Meets D (upper G H F x) f

def Remote (F H : SimpleGraph V) (d : G.Dart) :=
  ∃ f, f ≠ face D d ∧ f ≠ face D d.symm ∧
    Straddles D F H d.fst f ∧ Straddles D H F d.fst f

theorem constant_other (p : Partner G F H d.fst d.snd) (b : ¬shore G H d.fst d.snd)
    (l : f ≠ face D d) (r : f ≠ face D d.symm)
    (u : G.Dart) (inc : u ∈ orbitFaceDarts D.toRotationSystem f)
    (m : (marks G F).Adj u.fst u.snd) :
    shore G H d.fst u.fst ↔ shore G H d.fst u.snd := by
  by_contra n
  have v := (cut p.symm b u.adj).mpr n
  have eq : u.edge = d.edge := (p.shared _ _).mp ⟨Belt.sub m,Belt.sub v⟩
  have w := ((mem_orbitFaceDarts_iff D.toRotationSystem _ _).mp inc).symm
  rcases (dart_edge_eq_iff _ _).mp eq with t|t
  · exact l (w.trans (congrArg (face D) t))
  exact r (w.trans (congrArg (face D) t))

theorem Crossing.both (p : Partner G F H d.fst d.snd)
    (a : ¬shore G F d.fst d.snd) (b : ¬shore G H d.fst d.snd)
    (l : f ≠ face D d) (r : f ≠ face D d.symm) (c : Crossing D F H d.fst f) :
    Straddles D F H d.fst f ∧ Straddles D H F d.fst f := by
  refine ⟨⟨c.2.2.1,?_⟩,⟨?_,c.2.2.2.1⟩⟩
  · obtain ⟨u,i,t,v⟩ := c.2.2.2.2.1
    have same := constant_other D p b l r u i t
    have h : shore G H d.fst u.fst :=
      Classical.byContradiction fun n => v ⟨t,n,fun k => n (same.mpr k)⟩
    exact ⟨u,i,t,h,same.mp h⟩
  obtain ⟨u,i,t,v⟩ := c.2.2.2.2.2
  have same := constant_other D p.symm a l r u i t
  have h : ¬shore G F d.fst u.fst := fun k => v ⟨t,k,same.mp k⟩
  exact ⟨u,i,t,h,fun k => h (same.mpr k)⟩

theorem Return.remote (p : Partner G F H d.fst d.snd)
    (a : ¬shore G F d.fst d.snd) (b : ¬shore G H d.fst d.snd)
    (t : Return D F H d) : Remote D F H d := by
  obtain ⟨f,l,r,c⟩ := t
  refine ⟨f,l,r,?_⟩
  rcases c with c|c
  · exact c.both D p a b l r
  exact (c.both D p.symm b a l r).symm

variable (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
/-- No connectivity assumption on the cuts and no bound on the size
of the other incident face are needed for this test. -/
theorem finish_or_remote (g : Geometry G)
    (p : Partner G F H d.fst d.snd)
    (short : ShortFaces.size D.toRotationSystem (face D d) = 5)
    (a : ¬Span D F d) (b : ¬Span D H d) :
    Success G F ∨ Success G H ∨ Remote D F H d := by
  by_cases nf : Success G F
  · exact .inl nf
  by_cases nh : Success G H
  · exact .inr (.inl nh)
  have f : ¬shore G F d.fst d.snd := fun h =>
    a (span D sphere g d (show Site G F d.fst d.snd from ⟨_,p⟩) h nf)
  have h : ¬shore G H d.fst d.snd := fun v =>
    b (span D sphere g d (show Site G H d.fst d.snd from ⟨_,p.symm⟩) v nh)
  exact .inr (.inr ((return_of_failure D sphere g d p short nf nh f h).remote D p f h))

include sphere in
theorem improve (g : Geometry G) {q : V → F2} {U : Finset V}
    (state : Narrow G q U) (p : Partner G F H d.fst d.snd)
    (short : ShortFaces.size D.toRotationSystem (face D d) = 5)
    (large : ∀ a b, 7 ≤ ShortFaces.size D.toRotationSystem a →
      7 ≤ ShortFaces.size D.toRotationSystem b → a = b)
    (disjoint : ¬Remote D F H d) :
    ∃ r, Better G q r := by
  have no (K : SimpleGraph V) : ¬Span D K d := by
    rintro ⟨_,a,b,n,u,v,_⟩
    exact n (large a b u v)
  apply gain_of_tait g state
  rcases finish_or_remote D sphere g p short (no _) (no _) with t|t|t
  · exact t.colour g
  · exact t.colour g
  exact (disjoint t).elim

end
end FourColor.Augment.Local.Cap
