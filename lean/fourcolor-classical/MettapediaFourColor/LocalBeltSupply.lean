import MettapediaFourColor.LocalBeltCount

/-!
# Two overlapping cuts or an exchange that finishes

A pair of perfect matchings with one common edge gives two choices
of which matching to retain. The two sets of possible marks meet
in exactly the original edge. If only short faces meet these sets,
failure forces two odd cuts with at least nine distinct marks between
them. The condition on faces is local to the two sets of marks.
-/
namespace FourColor.Augment.Local.Belt
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24SimpleGraphTaitBridge
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G F H : SimpleGraph V} {x y : V}

theorem shared (p : Partner G F H x y) :
    size (marks G F ⊔ marks G H) + 1 = size (marks G F) + size (marks G H) := by
  classical
  have t : (marks G F).edgeFinset ∩ (marks G H).edgeFinset = {s(x,y)} := by
    ext ⟨i,j⟩
    rw [Finset.mem_inter,mem_edgeFinset,mem_edgeFinset,Finset.mem_singleton]
    constructor
    · exact fun ⟨a,b⟩ => (p.shared i j).mp ⟨sub a,sub b⟩
    intro w
    rcases Sym2.eq_iff.mp w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨⟨_,p⟩,⟨_,p.symm⟩⟩
    exact ⟨⟨_,p.rev⟩,⟨_,p.symm.rev⟩⟩
  have eq := Finset.card_union_add_card_inter (marks G F).edgeFinset (marks G H).edgeFinset
  rw [t,Finset.card_singleton,← edgeFinset_sup] at eq
  unfold size
  convert eq using 4

omit [Fintype V] in
theorem travel {i j : V} (p : Partner G F H x y) (m : (marks G F ⊔ marks G H).Adj i j) :
    Visits G F i j := by
  rcases m with m|m
  · exact Travel.start.visit m
  exact (Travel.start.step p).visit m

variable [DecidableEq V] [DecidableRel G.Adj]
  (D : Data G) (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

structure Barrier (G F : SimpleGraph V) (x y : V) : Prop where
  stop : ¬shore G F x y
  oddCount : (size (marks G F) : F2) = 1
  many : 5 ≤ size (marks G F)
  shape : 7 ≤ size (marks G F) ∨ (size (marks G F) = 5 ∧
    ((Finset.univ.filter (shore G F x)).card ≤ 5 ∨
     (Finset.univ.filter (fun i => ¬shore G F x i)).card ≤ 5))

include sphere in
theorem test (g : Geometry G) (internal : CubicDualInternallySixConnected G)
    (p : Partner G F H x y) (cap : short D F) :
    Success G F ∨ Barrier G F x y := by
  by_cases path : shore G F x y
  · exact .inl (bypass D sphere g cap p path)
  exact .inr ⟨path,count_marks p path,five g internal.1 p path,alternatives g internal p path⟩

include sphere in
theorem paired (g : Geometry G) (internal : CubicDualInternallySixConnected G)
    (p : Partner G F H x y) (a : short D F) (b : short D H) :
    Success G F ∨ Success G H ∨
      (Barrier G F x y ∧ Barrier G H x y ∧ 9 ≤ size (marks G F ⊔ marks G H)) := by
  rcases test D sphere g internal p a with u|u
  · exact .inl u
  rcases test D sphere g internal p.symm b with v|v
  · exact .inr (.inl v)
  have := shared p
  have := u.many
  have := v.many
  exact .inr (.inr ⟨u,v,by omega⟩)

include sphere in
theorem gain (g : Geometry G) (internal : CubicDualInternallySixConnected G)
    {q : V → F2} {U : Finset V} (state : Narrow G q U)
    (p : Partner G F H x y) (a : short D F) (b : short D H)
    (small : size (marks G F ⊔ marks G H) < 9) :
    ∃ r, Better G q r := by
  apply gain_of_tait g state
  rcases paired D sphere g internal p a b with u|u|u
  · exact u.colour g
  · exact u.colour g
  exact (small.not_ge u.2.2).elim

/-- Any edge in the five/six geometry admits a starting pair.
The two cuts are forced for *every* such pair. -/
theorem of_minimal (sm : GraphBackedVertexMinimalTaitCounterexample D)
    (cap : ∀ f, ShortFaces.size D.toRotationSystem f ≤ 6) (e : G.Adj x y) :
    (∃ F H, Partner G F H x y) ∧
    ∀ F H, Partner G F H x y →
      Barrier G F x y ∧ Barrier G H x y ∧ 9 ≤ size (marks G F ⊔ marks G H) := by
  have g := geometry_of_minimal D sm
  have nt := graphBackedVertexMinimalTaitCounterexample_not_graphTaitColorable D sm
  obtain ⟨_,s⟩ := single_of_minimal D sm e
  obtain ⟨_,_,u⟩ := s.equalize g nt
  refine ⟨u.partners g,?_⟩
  intro F H p
  have k := cubicDualInternallySixConnected_of_vertexMinimalTaitCounterexample D sm
  rcases paired D sm.toBridgelessSphericalCubicMapData g k p
      (fun _ _ => cap _) (fun _ _ => cap _) with v|v|v
  · exact (nt (v.colour g)).elim
  · exact (nt (v.colour g)).elim
  exact v

end
end FourColor.Augment.Local.Belt
