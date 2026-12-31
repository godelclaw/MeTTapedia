import MettapediaFourColor.LocalSignIntegrate

/-!
# A ternary row is exactly a solution of the face equations
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24TwoDefectParity Port Port.Vertex.Tally.Triad
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (g : Geometry G) {A : Chart G} {f : Sym2 V → Trit} {i j k : V}

variable {R : V → V → V} (D : Data G)
  (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  {x : V → Trit}

def localName (A : Chart G) (x : V → Trit) (i j : V) : Trit :=
  if j = A.a i then 0 else if j = A.b i then x i else -x i

omit [Fintype V] [DecidableRel G.Adj] in
theorem zero_site (A : Chart G) (x : V → Trit) (i : V) : localName A x i (A.a i) = 0 :=
  ite_eq_left rfl

omit [Fintype V] [DecidableRel G.Adj] in
theorem one_site (A : Chart G) (x : V → Trit) (i : V) : localName A x i (A.b i) = x i := by
  simp [localName,(A.ne i).symm]

theorem minus_twice : ∀ a : Trit, -a - a = a := by decide +kernel

include g in
theorem read_next (r : Rho G R) (order : ∀ i, R i (A.a i) = A.b i)
    (x : V → Trit) (e : G.Adj i j) :
    localName A x i (R i j) - localName A x i j = x i := by
  obtain ⟨l,la,lb,m⟩ := last_neighbor g (A.left i) (A.right i) (A.ne i)
  have il := (m l).mpr (.inr (.inl rfl))
  obtain ⟨u,v⟩ := r.cycle (A.left i) (A.right i) il (A.ne i) la.symm lb.symm (order i)
  have t : localName A x i l = -x i := by simp [localName,la,lb]
  rcases (m _).mp e with h|h|h
  · rw [h,order,one_site,zero_site,sub_zero]
  · rw [h,v,zero_site,t,zero_sub,neg_neg]
  rw [h,u,t,one_site,minus_twice]

include g in
theorem install (A : Chart G) (x : V → Trit) (w : V → Trit)
    (h : ∀ i j, G.Adj i j → f s(i, j) = w i + localName A x i j) :
    Balanced G f ∧ A.row f = x := by
  classical
  constructor
  · intro i j k l ij ik il jk jl kl
    obtain ⟨v,va,vb,m⟩ := last_neighbor g (A.left i) (A.right i) (A.ne i)
    have t : localName A x i v = -x i := by simp [localName,va,vb]
    rw [h _ _ ij,h _ _ ik,h _ _ il,add_add_add_comm (w i),add_add_add_comm,tint_triple]
    have p := (m j).mp ij
    have q := (m k).mp ik
    have r := (m l).mp il
    rcases p with a|a|a <;> rcases q with b|b|b <;> rcases r with c|c|c
    all_goals
      subst j; subst k; subst l
      first | contradiction | simp only [zero_site,one_site,t]; abel
  funext i
  rw [Chart.row,h _ _ (A.left i),h _ _ (A.right i),zero_site,one_site]
  abel

include sph g in
theorem face_data (order : ∀ i, around D i (A.a i) = A.b i) (x : V → Trit) :
    Net.Reads D.toRotationSystem (fun d => localName A x d.fst d.snd) x := by
  intro d
  change localName A x (D.vertexRotation d).fst (D.vertexRotation d).snd -
    localName A x d.fst d.snd = x d.fst
  rw [D.vertexRotation_fst]
  have r := read_next g (around_rho D sph g) order x d.adj
  rw [around_eq _ d.adj] at r
  exact r

include sph g in
theorem face_image (order : ∀ i, around D i (A.a i) = A.b i) :
    A.image x ↔ Net.FaceLaw D.toRotationSystem x := by
  let R := D.toRotationSystem
  constructor
  · rintro ⟨f,s,rfl⟩
    let p : V ⊕ G.edgeSet → Trit := Sum.elim (fun _ => 0) (fun e => f e.val)
    apply Net.read_face R p
    intro d
    change (f (D.vertexRotation d).edge - 0) - (f d.edge - 0) = A.row f d.fst
    have t := aligned g (around_rho D sph g) order s d.adj
    rw [around_eq _ d.adj] at t
    rw [sub_zero,sub_zero,SimpleGraph.Dart.edge,D.vertexRotation_fst]
    exact t.symm
  intro law
  obtain ⟨p,hp⟩ := Net.lift R sph _ _ (face_data g D sph order x) law
  let f (e : Sym2 V) := if h : e ∈ G.edgeSet then p (.inr ⟨e,h⟩) else 0
  refine ⟨f,install g A x (p ∘ Sum.inl) ?_⟩
  intro i j ij
  have read := congrFun hp (⟨(i,j),ij⟩ : G.Dart)
  change p (.inr ⟨s(i,j),ij⟩) - p (.inl i) = localName A x i j at read
  rw [show f s(i,j) = p (.inr ⟨s(i,j),ij⟩) from dite_eq_left ij,← read,Function.comp_apply]
  abel

end
end FourColor.Augment.Local.Sign
