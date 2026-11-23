import MettapediaFourColor.MidpointSubdivision
import MettapediaFourColor.NativeFourCycleChord
import MettapediaFourColor.NativeSimpleRealization

/-!
# The recognized coarse graph is a smaller spherical triangulation

The fine midpoint link supplies connectedness. An attempted parallel
coarse edge would give a fine four-cycle whose only possible chord
joins two midpoints of the same coarse edge. Middle-triangle geometry
excludes that chord. The actual corner darts and midpoint incidences
give the Euler identity and the exact change in size.
-/
namespace FourColor.MidpointSubdivision

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence EulerianSphere
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) {marks : V → Prop} (P : Pattern rotation marks)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (root : Dart (G := G) marks)

local notation "R" => coarse rotation P sphere root
local notation "K" => rotationPrimalGraph (coarse rotation P sphere root)

theorem coarse_edge (d : Dart (G := G) marks) : (K).Adj (source d) (source (other rotation P d)) :=
  ⟨d,rfl,rfl⟩

def endPair (d : Dart (G := G) marks) : Sym2 (Vertex marks) :=
  s(source d,source (other rotation P d))

include sphere in
theorem endPair_other (d : Dart (G := G) marks) :
    endPair rotation P (other rotation P d) = endPair rotation P d := by
  rw [endPair,other_other rotation P sphere,endPair,Sym2.eq_swap]

include sphere in
theorem endPair_eq_of_near (d e : Dart (G := G) marks) (same : near d = near e) :
    endPair rotation P d = endPair rotation P e := by
  rcases contact_cases rotation P sphere d e same with rfl | opposite
  · rfl
  · rw [← opposite,endPair_other rotation P sphere]

include sphere in
theorem third_source_ne (d : Dart (G := G) marks) :
    source (next rotation P (next rotation P d)) ≠ source d := by
  have noLoop := source_other_ne rotation P sphere (next rotation P (next rotation P d))
  rw [← next_source rotation P,next_cube rotation P sphere] at noLoop
  exact noLoop

include sphere in
theorem endPair_next_ne (d : Dart (G := G) marks) :
    endPair rotation P d ≠ endPair rotation P (next rotation P d) := by
  intro same
  rcases Sym2.eq_iff.mp same with ⟨first,_⟩ | ⟨second,_⟩
  · rw [next_source rotation P] at first
    exact source_other_ne rotation P sphere d first
  · rw [← next_source rotation P] at second
    exact third_source_ne rotation P sphere d second.symm

include sphere in
theorem simple : NativeSimpleCore.Simple (R) := by
  intro d e first second
  change Dart (G := G) marks at d e
  change source d = source e at first
  change source (other rotation P d) = source (other rotation P e) at second
  have noLoop : d.val.fst ≠ (other rotation P d).val.fst := fun same =>
    source_other_ne rotation P sphere d (Subtype.ext same)
  by_cases contact : near d = near e
  · rcases contact_cases rotation P sphere d e contact with equal | reverse
    · exact equal
    · rw [← reverse] at first
      exact (source_other_ne rotation P sphere d first).elim
  have a : G.Adj d.val.fst (near d) := d.val.adj
  have b : G.Adj (near d) (other rotation P d).val.fst := by
    rw [← other_near rotation P d]
    exact (other rotation P d).val.adj.symm
  have c : G.Adj (other rotation P d).val.fst (near e) := by
    have equal : (other rotation P d).val.fst = (other rotation P e).val.fst :=
      congrArg Subtype.val second
    rw [equal,← other_near rotation P e]
    exact (other rotation P e).val.adj
  have f : G.Adj (near e) d.val.fst := by
    have equal : d.val.fst = e.val.fst := congrArg Subtype.val first
    rw [equal]
    exact e.val.adj.symm
  rcases NativeFourCycleChord.four_cycle_chord rotation sphere P.degrees a b c f noLoop contact
      with corners | midpoints
  · exact (P.separate corners d.property (other rotation P d).property).elim
  have samePair : endPair rotation P d = endPair rotation P e := by
    rw [endPair,endPair,first,second]
  let t : G.Dart := ⟨(near d,near e),midpoints⟩
  obtain ⟨p,sides⟩ := midpoint_edge rotation P sphere t
    (near_midpoint rotation P d) (near_midpoint rotation P e)
  have twoSides (l r : Dart (G := G) marks) (field : endPair rotation P l = endPair rotation P r)
      (left : near p = near l) (right : near (next rotation P p) = near r) : False := by
    apply endPair_next_ne rotation P sphere p
    exact (endPair_eq_of_near rotation P sphere p l left).trans
      (field.trans (endPair_eq_of_near rotation P sphere (next rotation P p) r right).symm)
  rcases sides with h | h
  · have left : (middle rotation p).fst = t.fst := congrArg (fun x : G.Dart => x.fst) h
    have right : (middle rotation p).snd = t.snd := congrArg (fun x : G.Dart => x.snd) h
    exact (twoSides d e samePair ((middle_source rotation p).symm.trans left)
      ((middle_target rotation P sphere p).symm.trans right)).elim
  · have left : (middle rotation p).fst = t.symm.fst := congrArg (fun x : G.Dart => x.fst) h
    have right : (middle rotation p).snd = t.symm.snd := congrArg (fun x : G.Dart => x.snd) h
    exact (twoSides e d samePair.symm ((middle_source rotation p).symm.trans left)
      ((middle_target rotation P sphere p).symm.trans right)).elim

private def project (v : V) : Vertex marks :=
  if h : marks v then ⟨v,h⟩ else
    source (near_contact rotation P v h).choose

omit [DecidableEq V] in
private theorem project_source (d : Dart (G := G) marks) :
    project rotation P d.val.fst = source d := by
  rw [project,dite_eq_left d.property]
  rfl

include sphere in
private theorem project_near (d : Dart (G := G) marks) :
    (K).Reachable (project rotation P (near d)) (source d) := by
  have absent := near_midpoint rotation P d
  rw [project,dite_eq_right absent]
  let witness := near_contact rotation P (near d) absent
  change (K).Reachable (source witness.choose) (source d)
  rcases contact_cases rotation P sphere d witness.choose witness.choose_spec.symm with h | h
  · rw [← h]
  · rw [← h]
    exact (coarse_edge rotation P sphere root d).symm.reachable

include sphere in
private theorem project_mid_edge (d : Dart (G := G) marks) :
    (K).Reachable (project rotation P (middle rotation d).fst)
      (project rotation P (middle rotation d).snd) := by
  rw [middle_source rotation,middle_target rotation P sphere]
  exact (project_near rotation P sphere root d).trans <|
    ((coarse_edge rotation P sphere root d).reachable.trans
      (by simpa only [next_source rotation P] using
        (project_near rotation P sphere root (next rotation P d)).symm))

include sphere in
private theorem project_edge {v w : V} (edge : G.Adj v w) :
    (K).Reachable (project rotation P v) (project rotation P w) := by
  by_cases first : marks v
  · let d : Dart (G := G) marks := ⟨⟨(v,w),edge⟩,first⟩
    exact (project_source rotation P d).symm ▸ (project_near rotation P sphere root d).symm
  by_cases second : marks w
  · let d : Dart (G := G) marks := ⟨⟨(w,v),edge.symm⟩,second⟩
    exact (project_source rotation P d).symm ▸ project_near rotation P sphere root d
  let a : G.Dart := ⟨(v,w),edge⟩
  obtain ⟨d,read⟩ := midpoint_edge rotation P sphere a first second
  rcases read with read | read
  · have found := project_mid_edge rotation P sphere root d
    rw [read] at found
    exact found
  · have found := project_mid_edge rotation P sphere root d
    rw [read] at found
    exact found.symm

include sphere in
private theorem connected : (K).Connected := by
  let : Nonempty (Vertex marks) := ⟨source root⟩
  refine ⟨?_⟩
  intro v w
  obtain ⟨walk⟩ := sphere.connected v.val w.val
  have lift {a b : V} (walk : G.Walk a b) :
      (K).Reachable (project rotation P a) (project rotation P b) := by
    induction walk with
    | nil => exact .rfl
    | cons edge _ ih => exact (project_edge rotation P sphere root edge).trans ih
  simpa only [project,dite_eq_left v.property,dite_eq_left w.property] using lift walk

theorem coarse_degree (v : Vertex marks) : degree (R) v = G.degree v.val := by
  let A := {d : Dart (G := G) marks // source d = v}
  let B := {d : G.Dart // d.fst = v.val}
  let e : A ≃ B :=
    { toFun := fun d => ⟨d.val.val,congrArg Subtype.val d.property⟩
      invFun := fun d => ⟨⟨d.val,by rw [d.property]; exact v.property⟩,Subtype.ext d.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have first : Fintype.card A = degree (R) v :=
    Fintype.card_of_subtype _ (fun d => by simp [RotationSystem.dartsAt]; rfl)
  have second : Fintype.card B = G.degree v.val := by
    rw [← G.card_neighborSet_eq_degree]
    let n : B ≃ G.neighborSet v.val :=
      { toFun := fun d => ⟨d.val.snd,by
          have edge := d.val.adj
          rw [d.property] at edge
          exact edge⟩
        invFun := fun w => ⟨⟨(v.val,w.val),w.property⟩,rfl⟩
        left_inv := by
          intro d
          apply Subtype.ext
          apply SimpleGraph.Dart.ext
          exact Prod.ext d.property.symm rfl
        right_inv := fun _ => rfl }
    exact Fintype.card_congr n
  exact first.symm.trans ((Fintype.card_congr e).trans second)

include P sphere in
theorem dart_exists : Nonempty (Dart (G := G) marks) := by
  have twelve := SphericalSixStarSupply.defects_twelve G rotation sphere P.degrees
  obtain ⟨v,hit⟩ := Finset.card_pos.mp (show 0 < (SixStarCounting.defects G).card by omega)
  have five : G.degree v = 5 := by
    rcases P.degrees v with h | h
    · exact h
    · simp [SixStarCounting.defects,h] at hit
  have marked : marks v := by
    by_contra outside
    have six := P.midpoint_six v outside
    omega
  obtain ⟨w,edge⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
  exact ⟨⟨⟨(v,w),edge⟩,marked⟩⟩

/-- Euler's identity gives the actual dart count in every spherical triangulation. -/
theorem spherical_darts {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (T : RotationSystem.{0, 0, 0} X Y) (sphere : Geometry T) :
    Fintype.card T.D + 12 = 6 * Fintype.card X := by
  have edges := T.card_darts_eq_twice_card_edges
  have faces := EulerianSphere.dart_count T sphere
  have euler := sphere.euler
  omega

include P sphere in
theorem counts :
    Fintype.card V + 6 = 4 * Fintype.card (Vertex marks) ∧
    Fintype.card (R).D + 12 = 6 * Fintype.card (Vertex marks) ∧
    Fintype.card G.Dart = 4 * Fintype.card (R).D := by
  let Mid := {v : V // ¬ marks v}
  let pick (v : Mid) : Dart (G := G) marks := (near_contact rotation P v.val v.property).choose
  have picked (v : Mid) : near (pick v) = v.val :=
    (near_contact rotation P v.val v.property).choose_spec
  let f (a : Mid × Bool) : Dart (G := G) marks :=
    if a.2 then pick a.1 else other rotation P (pick a.1)
  have fibre (a : Mid × Bool) : near (f a) = a.1.val := by
    rcases a with ⟨v,b⟩
    cases b
    · exact (other_near rotation P (pick v)).trans (picked v)
    · exact picked v
  have injective : Function.Injective f := by
    rintro ⟨v,b⟩ ⟨w,c⟩ same
    have centers : v = w := Subtype.ext (by
      rw [← fibre (v,b),← fibre (w,c),same])
    subst w
    cases b <;> cases c
    · rfl
    · exact (source_other_ne rotation P sphere (pick v) (congrArg source same).symm).elim
    · exact (source_other_ne rotation P sphere (pick v) (congrArg source same)).elim
    · rfl
  have surjective : Function.Surjective f := by
    intro d
    let v : Mid := ⟨near d,near_midpoint rotation P d⟩
    rcases contact_cases rotation P sphere (pick v) d (picked v) with first | second
    · exact ⟨(v,true),first⟩
    · exact ⟨(v,false),second⟩
  have midway : Fintype.card Mid * 2 = Fintype.card (R).D := by
    change Fintype.card Mid * 2 = Fintype.card (Dart (G := G) marks)
    simpa only [Fintype.card_prod,Fintype.card_bool] using
      Fintype.card_congr (Equiv.ofBijective f ⟨injective,surjective⟩)
  let partition : Vertex marks ⊕ Mid ≃ V := Equiv.sumCompl marks
  have vertices := Fintype.card_congr partition
  simp only [Fintype.card_sum] at vertices
  have sums := Fintype.sum_equiv partition
    (fun v => G.degree (partition v)) (fun v => G.degree v) (fun _ => rfl)
  have steps (v : Mid) : G.degree v.val = 6 := P.midpoint_six _ v.property
  have old : (∑ v, G.degree v) = Fintype.card G.Dart := G.dart_card_eq_sum_degrees.symm
  have marked : (∑ v : Vertex marks, G.degree v.val) = Fintype.card (R).D := by
    simpa only [coarse_degree rotation P sphere root] using EulerianSphere.sum_degrees (R)
  change (∑ v : Vertex marks ⊕ Mid, G.degree (Sum.elim Subtype.val Subtype.val v)) =
    ∑ v, G.degree v at sums
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,steps,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,marked,old] at sums
  have euler := spherical_darts rotation.toRotationSystem (EulerianSphere.ofSimple rotation sphere)
  change Fintype.card G.Dart + 12 = 6 * Fintype.card V at euler
  omega

include P sphere in
theorem vertex_count :
    Fintype.card V + 6 = 4 * Fintype.card (Vertex marks) := by
  obtain ⟨root⟩ := dart_exists rotation P sphere
  exact (counts rotation P sphere root).1

theorem strict : Nat.card (R).D < Nat.card G.Dart := by
  change Nat.card (Dart (G := G) marks) < Nat.card G.Dart
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_injective_not_surjective
      (fun d : Dart (G := G) marks => d.val) Subtype.val_injective (by
        intro h
        obtain ⟨d,same⟩ := h root.val.symm
        change d.val = root.val.symm at same
        have marked := d.property
        rw [same] at marked
        exact near_midpoint rotation P root marked)

include sphere in
theorem geometry : Geometry (R) := by
  have triangles : ∀ f : OrbitFace (R), (orbitFaceDarts (R) f).card = 3 :=
    EulerianDartGeometry.triangles_of_cube (R) (next_cube rotation P sphere)
  refine ⟨connected rotation P sphere root,coarse_cyclic rotation P sphere root,?_,triangles⟩
  have faces := sum_card_orbitFaceDarts_eq_card_darts (R)
  simp only [triangles,Finset.sum_const,Finset.card_univ,smul_eq_mul] at faces
  have edges := (R).card_darts_eq_twice_card_edges
  have count := (counts rotation P sphere root).2.1
  omega

end
end FourColor.MidpointSubdivision
