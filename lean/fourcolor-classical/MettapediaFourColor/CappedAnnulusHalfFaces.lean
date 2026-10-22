import MettapediaFourColor.CappedAnnulusStars

/-! The two certified open-cap face rotations transport along the annulus. -/

namespace FourColor.CappedAnnulus
open SimpleGraph
set_option backward.isDefEq.respectTransparency false

abbrev HalfVertex (T : CapData) := AnnularCapData.HalfVertex T.toRaw
abbrev halfAdmitted (T : CapData) := AnnularCapData.halfAdmitted T.toRaw
abbrev halfNext (T : CapData) := AnnularCapData.halfNext T.toRaw
abbrev halfFace (T : CapData) := AnnularCapData.halfFace T.toRaw
theorem half_closed (T : CapData) (side : Bool) (u v : HalfVertex T)
    (h : halfAdmitted T side u v) :
    halfAdmitted T side (halfFace T side (u,v)).1 (halfFace T side (u,v)).2 := T.halfClosed side u v h
theorem half_triangles (T : CapData) (side : Bool) (u v : HalfVertex T)
    (h : halfAdmitted T side u v) :
    halfFace T side (halfFace T side (halfFace T side (u,v))) = (u,v) := T.halfTriangles side u v h

def rowNeighbor (left right : CapData) (n : ℕ) (i : Row n) (c : Column) :
    Fin 6 → Vertex left right n :=
  ![.inr (i,c + 15),(front left right n i c).1,(front left right n i c).2,
    .inr (i,c + 1),(back left right n i c).1,(back left right n i c).2]

theorem row_next (left right : CapData) (n : ℕ) (i : Row n) (c : Column) (k : Fin 6) :
    (rows left right n).next (.inr (i,c)) (rowNeighbor left right n i c k) =
      rowNeighbor left right n i c ⟨(k.val + 1) % 6,Nat.mod_lt _ (by decide +kernel)⟩ := by
  have fact := List.formPerm_apply_getElem (annularStar left right n i c)
    (annular_star_nodup left right n i c) k.val (show k.val < _ from k.isLt)
  fin_cases k <;>
    simpa only [rows,GraphRotationRows.Rows.next,star,annularStar,rowNeighbor,
      List.length_cons,List.length_nil,Nat.reduceMod,Nat.reduceAdd,
      List.getElem_cons_zero,List.getElem_cons_succ,
      Matrix.cons_val_zero',Matrix.cons_val_succ',Matrix.cons_val_fin_one] using fact

theorem left_cap_next (left right : CapData) (n : ℕ) (u : Cap left)
    (v : HalfVertex left) (member : v ∈ capTemplate left false u) :
    (rows left right n).next (.inl (.inl u)) (liftLeft left right n v) =
      liftLeft left right n ((capTemplate left false u).formPerm v) :=
  ListRotationTransport.next_map (liftLeft left right n) (liftLeft_injective left right n)
    (capTemplate left false u) (cap_template_nodup left false u) v member

theorem right_cap_next (left right : CapData) (n : ℕ) (u : Cap right)
    (v : HalfVertex right) (member : v ∈ capTemplate right true u) :
    (rows left right n).next (.inl (.inr u)) (liftRight left right n v) =
      liftRight left right n ((capTemplate right true u).formPerm v) :=
  ListRotationTransport.next_map (liftRight left right n) (liftRight_injective left right n)
    (capTemplate right true u) (cap_template_nodup right true u) v member

end FourColor.CappedAnnulus
