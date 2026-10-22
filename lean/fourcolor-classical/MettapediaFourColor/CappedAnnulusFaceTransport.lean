import MettapediaFourColor.CappedAnnulusHalfFaces

/-! Interpret the same local facial certificates at both actual annular ends. -/

namespace FourColor.CappedAnnulus
open SimpleGraph
set_option backward.isDefEq.respectTransparency false

section RowTurns

variable (left right : CapData) (n : ℕ) (i : Row n) (c : Column)

theorem next_prev : (rows left right n).next (.inr (i,c)) (.inr (i,c + 15)) =
    (front left right n i c).1 := by
  simpa [rowNeighbor] using row_next left right n i c 0

theorem next_front_first : (rows left right n).next (.inr (i,c)) (front left right n i c).1 =
    (front left right n i c).2 := by
  simpa [rowNeighbor] using row_next left right n i c 1

theorem next_front_second : (rows left right n).next (.inr (i,c)) (front left right n i c).2 =
    .inr (i,c + 1) := by
  simpa [rowNeighbor] using row_next left right n i c 2

theorem next_succ : (rows left right n).next (.inr (i,c)) (.inr (i,c + 1)) =
    (back left right n i c).1 := by
  simpa [rowNeighbor] using row_next left right n i c 3

theorem next_back_first : (rows left right n).next (.inr (i,c)) (back left right n i c).1 =
    (back left right n i c).2 := by
  simpa [rowNeighbor] using row_next left right n i c 4

theorem next_back_second : (rows left right n).next (.inr (i,c)) (back left right n i c).2 =
    .inr (i,c + 15) := by
  simpa [rowNeighbor] using row_next left right n i c 5

end RowTurns

theorem left_half_next (left right : CapData) (n : ℕ) (u v : HalfVertex left)
    (admitted : halfAdmitted left false v u) :
    (rows left right n).next (liftLeft left right n u) (liftLeft left right n v) =
      liftLeft left right n (halfNext left false u v) := by
  rcases u with u | c
  · rcases v with v | d
    · exact left_cap_next left right n u (.inl v)
        ((cap_template_caps left false u v).mpr (cap_symm left v u admitted))
    · exact left_cap_next left right n u (.inr d) ((cap_template_row left false u d).mpr admitted)
  · rcases v with v | d
    · rcases (boundary_adjacent left false v c).mpr admitted with rfl | rfl
      · simpa [liftLeft,halfNext,AnnularCapData.halfNext,back,boundary] using next_back_first left right n 0 c
      · have different := (boundary_distinct left false c).symm
        dsimp only [boundary] at different
        simpa [liftLeft,halfNext,AnnularCapData.halfNext,back,boundary,different] using next_back_second left right n 0 c
    · have forward : d = c + 1 := (column_step d c).mpr admitted
      subst d
      simpa [liftLeft,halfNext,AnnularCapData.halfNext,back,boundary] using next_succ left right n 0 c

theorem right_half_next (left right : CapData) (n : ℕ) (u v : HalfVertex right)
    (admitted : halfAdmitted right true v u) :
    (rows left right n).next (liftRight left right n u) (liftRight left right n v) =
      liftRight left right n (halfNext right true u v) := by
  rcases u with u | c
  · rcases v with v | d
    · exact right_cap_next left right n u (.inl v)
        ((cap_template_caps right true u v).mpr (cap_symm right v u admitted))
    · exact right_cap_next left right n u (.inr d) ((cap_template_row right true u d).mpr admitted)
  · rcases v with v | d
    · rcases (boundary_adjacent right true v c).mpr admitted with rfl | rfl
      · simpa [liftRight,halfNext,AnnularCapData.halfNext,front,boundary] using next_front_first left right n ⟨n,by omega⟩ c
      · have different := (boundary_distinct right true c).symm
        dsimp only [boundary] at different
        simpa [liftRight,halfNext,AnnularCapData.halfNext,front,boundary,different] using
          next_front_second left right n ⟨n,by omega⟩ c
    · have backward : d = c + 15 := (column_step c d).mp admitted
      subst d
      simpa [liftRight,halfNext,AnnularCapData.halfNext,front,boundary] using next_prev left right n ⟨n,by omega⟩ c

def facePair (left right : CapData) (n : ℕ) (e : Vertex left right n × Vertex left right n) :
    Vertex left right n × Vertex left right n := (e.2,(rows left right n).next e.2 e.1)

def liftPair {V W : Type*} (f : V → W) (e : V × V) : W × W := (f e.1,f e.2)

theorem left_face_commutes (left right : CapData) (n : ℕ) (e : HalfVertex left × HalfVertex left)
    (admitted : halfAdmitted left false e.1 e.2) :
    facePair left right n (liftPair (liftLeft left right n) e) =
      liftPair (liftLeft left right n) (halfFace left false e) :=
  Prod.ext rfl (left_half_next left right n e.2 e.1 admitted)

theorem right_face_commutes (left right : CapData) (n : ℕ) (e : HalfVertex right × HalfVertex right)
    (admitted : halfAdmitted right true e.1 e.2) :
    facePair left right n (liftPair (liftRight left right n) e) =
      liftPair (liftRight left right n) (halfFace right true e) :=
  Prod.ext rfl (right_half_next left right n e.2 e.1 admitted)

theorem left_half_cube (left right : CapData) (n : ℕ) (e : HalfVertex left × HalfVertex left)
    (admitted : halfAdmitted left false e.1 e.2) :
    facePair left right n (facePair left right n (facePair left right n
      (liftPair (liftLeft left right n) e))) = liftPair (liftLeft left right n) e := by
  have first := half_closed left false e.1 e.2 admitted
  have second := half_closed left false _ _ first
  rw [left_face_commutes left right n e admitted,
    left_face_commutes left right n (halfFace left false e) first,
    left_face_commutes left right n (halfFace left false (halfFace left false e)) second]
  exact congrArg (liftPair (liftLeft left right n)) (half_triangles left false e.1 e.2 admitted)

theorem right_half_cube (left right : CapData) (n : ℕ) (e : HalfVertex right × HalfVertex right)
    (admitted : halfAdmitted right true e.1 e.2) :
    facePair left right n (facePair left right n (facePair left right n
      (liftPair (liftRight left right n) e))) = liftPair (liftRight left right n) e := by
  have first := half_closed right true e.1 e.2 admitted
  have second := half_closed right true _ _ first
  rw [right_face_commutes left right n e admitted,
    right_face_commutes left right n (halfFace right true e) first,
    right_face_commutes left right n (halfFace right true (halfFace right true e)) second]
  exact congrArg (liftPair (liftRight left right n)) (half_triangles right true e.1 e.2 admitted)

end FourColor.CappedAnnulus
