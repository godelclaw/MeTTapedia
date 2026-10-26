import MettapediaFourColor.PortedSphereAssembly

/-! # Facial triangles survive independent disk insertion -/

namespace FourColor.PortedSphereAssembly

open SimpleGraph AnnularCapData PortedSphereData
set_option backward.isDefEq.respectTransparency false

variable (M : PortedSphereData.Certified) (T : Port → CapData)

theorem marked_member (p : Port) (c : Column) (b : Bool) :
    .inl b ∈ localStar M.toRaw (M.ring p c) := by
  rw [local_mark]
  simp only [M.ringHole,Option.isSome_some]

theorem half_next (p : Port) (u v : HalfVertex (T p).toRaw)
    (admitted : halfAdmitted (T p).toRaw false v u) :
    (rows M T).next (lift M T p u) (lift M T p v) =
      lift M T p (halfNext (T p).toRaw false u v) := by
  rcases u with u | c
  · rcases v with v | d
    · exact child_next M T p u (.inl v)
        (((T p).templateCaps false u v).mpr admitted.symm)
    · exact child_next M T p u (.inr d)
        (((T p).templateRow false u d).mpr admitted)
  · rcases v with v | d
    · rcases ((T p).boundaryAdjacent false v c).mpr admitted with rfl | rfl
      · have reading := core_next M T (M.ring p c) (.inl false) (marked_member M p c false)
        rw [(M.boundaryNext p c).1,mark_at_ring,mark_at_ring] at reading
        simpa [lift,halfNext] using reading
      · have reading := core_next M T (M.ring p c) (.inl true) (marked_member M p c true)
        rw [(M.boundaryNext p c).2.1,mark_at_ring] at reading
        have different := ((T p).boundaryDistinct false c).symm
        simpa [lift,markLift,halfNext,different] using reading
    · have forward : d = c+1 := (CappedAnnulus.column_step d c).mpr admitted
      subst d
      have member : .inr (M.ring p (c+1)) ∈ localStar M.toRaw (M.ring p c) :=
        (local_core M _ _).mpr (M.boundaryEdges p c).2
      have reading := core_next M T (M.ring p c) _ member
      rw [(M.boundaryNext p c).2.2,mark_at_ring] at reading
      simpa [lift,markLift,halfNext] using reading

def facePair (e : Vertex M T × Vertex M T) : Vertex M T × Vertex M T :=
  (e.2,(rows M T).next e.2 e.1)
def liftPair (p : Port) (e : HalfVertex (T p).toRaw × HalfVertex (T p).toRaw) :
    Vertex M T × Vertex M T := (lift M T p e.1,lift M T p e.2)

theorem half_face_commutes (p : Port) (e : HalfVertex (T p).toRaw × HalfVertex (T p).toRaw)
    (admitted : halfAdmitted (T p).toRaw false e.1 e.2) :
    facePair M T (liftPair M T p e) =
      liftPair M T p (halfFace (T p).toRaw false e) :=
  Prod.ext rfl (half_next M T p e.2 e.1 admitted)

theorem half_cube (p : Port) (e : HalfVertex (T p).toRaw × HalfVertex (T p).toRaw)
    (admitted : halfAdmitted (T p).toRaw false e.1 e.2) :
    facePair M T (facePair M T (facePair M T (liftPair M T p e))) = liftPair M T p e := by
  have first := (T p).halfClosed false e.1 e.2 admitted
  have second := (T p).halfClosed false _ _ first
  rw [half_face_commutes M T p e admitted,
    half_face_commutes M T p (halfFace (T p).toRaw false e) first,
    half_face_commutes M T p (halfFace (T p).toRaw false (halfFace (T p).toRaw false e)) second]
  exact congrArg (liftPair M T p) ((T p).halfTriangles false e.1 e.2 admitted)

theorem core_turn (u v w : Core M.toRaw) (edge : v ∈ M.inner u)
    (turn : next M.toRaw u (.inr v) = .inr w) :
    (rows M T).next (.inl u) (.inl v) = .inl w := by
  have reading := core_next M T u (.inr v) ((local_core M u v).mpr edge)
  simpa only [turn,markLift] using reading

theorem core_face_cube (u v : Core M.toRaw) (edge : v ∈ M.inner u) :
    facePair M T (facePair M T (facePair M T (.inl u,.inl v))) = (.inl u,.inl v) := by
  have checked : faceCheck M.toRaw u v :=
    of_decide_eq_true ((List.all_eq_true.mp (M.faces u)) v edge)
  cases turn : next M.toRaw v (.inr u) with
  | inl b =>
    cases b
    · simp only [faceCheck,turn] at checked
      cases at_hole : M.hole v with
      | none => simp only [at_hole,Option.isSome_none,Bool.false_eq_true,false_and] at checked
      | some pc =>
        rcases pc with ⟨p,c⟩
        have at_ring := M.holeRing v p c at_hole
        subst v
        have same : u = M.ring p (c+1) := by
          simpa only [location_ring] using checked.2
        subst u
        have admitted : halfAdmitted (T p).toRaw false (.inr (c+1)) (.inr c) := by
          change c = (c+1)+15
          exact (by decide +kernel : ∀ c : Column, c = (c+1)+15) c
        exact half_cube M T p (.inr (c+1),.inr c) admitted
    · simp only [faceCheck,turn] at checked
  | inr w =>
    simp only [faceCheck,turn] at checked
    have first := core_turn M T v u w (M.innerSymm u v edge) turn
    have member_w : .inr w ∈ localStar M.toRaw v := by
      rw [← turn]
      exact List.formPerm_apply_mem_of_mem ((local_core M v u).mpr (M.innerSymm u v edge))
    have w_edge : v ∈ M.inner w := M.innerSymm v w ((local_core M v w).mp member_w)
    have second := core_turn M T w v u w_edge checked.1
    have third := core_turn M T u w v (M.innerSymm w u (by
      apply (local_core M w u).mp
      rw [← checked.1]
      exact List.formPerm_apply_mem_of_mem ((local_core M w v).mpr w_edge))) checked.2
    simp only [facePair,first,second,third]

theorem face_cube (u v : Vertex M T) (edge : (graph M T).Adj u v) :
    facePair M T (facePair M T (facePair M T (u,v))) = (u,v) := by
  rcases u with u | ⟨p,u⟩
  · rcases v with v | ⟨q,v⟩
    · exact core_face_cube M T u v edge
    · obtain ⟨c,rfl,attached⟩ := edge
      exact half_cube M T q (.inr c,.inl v) attached
  · rcases v with v | ⟨q,v⟩
    · obtain ⟨c,rfl,attached⟩ := edge
      exact half_cube M T p (.inl u,.inr c) attached
    · by_cases same : p = q
      · subst q
        apply half_cube M T p (.inl u,.inl v)
        exact (child_adj M T p u v).mp edge
      · simp only [graph,adjacent,dite_eq_right same] at edge

end FourColor.PortedSphereAssembly
