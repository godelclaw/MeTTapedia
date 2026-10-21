import MettapediaFourColor.ThetaCappedBandStars
import MettapediaFourColor.ListRotationTransport

/-!
# Local oriented faces of the fixed cap templates

The open-cap face calculation includes exactly one orientation of its
boundary row. The other orientation belongs to the annulus. A finite
geometric check is reused at either end and every annular length.
-/

namespace FourColor.ThetaCappedBand

open SimpleGraph

set_option backward.isDefEq.respectTransparency false

abbrev HalfVertex (full : Bool) := Cap full ⊕ Column

def halfAdmitted (full side : Bool) : HalfVertex full → HalfVertex full → Prop
  | .inl u,.inl v => capAdj full u v
  | .inl u,.inr c => attach full side u c
  | .inr c,.inl u => attach full side u c
  | .inr c,.inr d => d = c + if side then 1 else 15

instance (full side : Bool) : DecidableRel (halfAdmitted full side) := by
  rintro (u | c) (v | d) <;> dsimp only [halfAdmitted] <;> infer_instance

def halfNext (full side : Bool) : HalfVertex full → HalfVertex full → HalfVertex full
  | .inl u,v => (capTemplate full side u).formPerm v
  | .inr c,.inl u => if u = (boundary full side c).1
      then .inl (boundary full side c).2 else .inr (c + if side then 1 else 15)
  | .inr c,.inr _ => .inl (boundary full side c).1

def halfFace (full side : Bool) (e : HalfVertex full × HalfVertex full) :
    HalfVertex full × HalfVertex full := (e.2,halfNext full side e.2 e.1)

theorem half_closed : ∀ full side : Bool, ∀ u v : HalfVertex full,
    halfAdmitted full side u v → halfAdmitted full side
      (halfFace full side (u,v)).1 (halfFace full side (u,v)).2 := by
  decide +kernel

theorem half_triangles : ∀ full side : Bool, ∀ u v : HalfVertex full,
    halfAdmitted full side u v →
      halfFace full side (halfFace full side (halfFace full side (u,v))) = (u,v) := by
  decide +kernel

def rowNeighbor (left right : Bool) (n : ℕ) (i : Row n) (c : Column) :
    Fin 6 → Vertex left right n :=
  ![.inr (i,c + 15),(front left right n i c).1,(front left right n i c).2,
    .inr (i,c + 1),(back left right n i c).1,(back left right n i c).2]

theorem row_next (left right : Bool) (n : ℕ) (i : Row n) (c : Column) (k : Fin 6) :
    (rows left right n).next (.inr (i,c)) (rowNeighbor left right n i c k) =
      rowNeighbor left right n i c ⟨(k.val + 1) % 6,Nat.mod_lt _ (by decide +kernel)⟩ := by
  have fact := List.formPerm_apply_getElem (annularStar left right n i c)
    (annular_star_nodup left right n i c) k.val (show k.val < _ from k.isLt)
  fin_cases k <;>
    simpa only [rows,GraphRotationRows.Rows.next,star,annularStar,rowNeighbor,
      List.length_cons,List.length_nil,Nat.reduceMod,Nat.reduceAdd,
      List.getElem_cons_zero,List.getElem_cons_succ,
      Matrix.cons_val_zero',Matrix.cons_val_succ',Matrix.cons_val_fin_one] using fact

theorem left_cap_next (left right : Bool) (n : ℕ) (u : Cap left)
    (v : HalfVertex left) (member : v ∈ capTemplate left false u) :
    (rows left right n).next (.inl (.inl u)) (liftLeft left right n v) =
      liftLeft left right n ((capTemplate left false u).formPerm v) :=
  ListRotationTransport.next_map (liftLeft left right n) (liftLeft_injective left right n)
    (capTemplate left false u) (cap_template_nodup left false u) v member

theorem right_cap_next (left right : Bool) (n : ℕ) (u : Cap right)
    (v : HalfVertex right) (member : v ∈ capTemplate right true u) :
    (rows left right n).next (.inl (.inr u)) (liftRight left right n v) =
      liftRight left right n ((capTemplate right true u).formPerm v) :=
  ListRotationTransport.next_map (liftRight left right n) (liftRight_injective left right n)
    (capTemplate right true u) (cap_template_nodup right true u) v member

end FourColor.ThetaCappedBand
