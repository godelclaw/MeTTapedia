import MettapediaFourColor.StraightRefold

/-!
# All four tips return and the other three sites change
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {H : SimpleGraph V} {p q : V → Ink} {d : Ink}

namespace Window
variable {s : Window H}

variable {c : Names}
open Names

structure Turned (s : Window H) (p q : V → Ink) : Prop where
  paired : s.Paired q
  left : q s.u = p s.u
  front : q s.j = p s.j
  right : q s.v = p s.v
  next : q s.k = p s.k
  back : q s.b ≠ p s.b
  low : q s.z ≠ p s.z
  high : q s.w ≠ p s.w
  change : ¬ (q s.b = q s.z ↔ p s.b = p s.z)

theorem change_side (disk : s.Disk) (ok : Vertex.Proper H p) (e : s.Paired p)
    (no : ¬s.Short p) :
    ∃ q, Travel H p 5 q ∧ Vertex.Proper H q ∧ s.Turned p q := by
  have bad : ¬s.Fill p := fun f => no ⟨0,p,by decide,.start,f⟩
  rcases obstruction ok e bad with a|a
  · obtain ⟨c,r⟩ := name_row ok e a
    obtain ⟨move,t⟩ := five_moves disk ok r no
    refine ⟨_,move,Vertex.route_proper ok move.route,
      ⟨⟨t.left.trans t.right.symm,t.front.trans t.next.symm⟩,
      t.left.trans r.left.symm,t.front.trans r.front.symm,
      t.right.trans r.right.symm,t.next.trans r.next.symm,?_,?_,?_,?_⟩⟩
    · rw [t.back,r.back]; exact diff c (by decide)
    · rw [t.base,r.base]; exact diff c (by decide)
    · rw [t.top,r.top]; exact diff c (by decide)
    exact fun h => diff c (show (3 : Fin 4) ≠ 2 by decide)
      (t.back.symm.trans ((h.mpr a.1).trans t.base))
  obtain ⟨c,r⟩ := name_row ok (mirror_paired e) a
  obtain ⟨move,t⟩ := five_moves disk.reverse ok r (fun h => no (Short.mirror_iff.mp h))
  refine ⟨_,move,Vertex.route_proper ok move.route,
    ⟨⟨t.right.trans t.left.symm,t.next.trans t.front.symm⟩,
    t.right.trans r.right.symm,t.next.trans r.next.symm,
    t.left.trans r.left.symm,t.front.trans r.front.symm,?_,?_,?_,?_⟩⟩
  · exact fun h => diff c (show (3 : Fin 4) ≠ 1 by decide) (t.back.symm.trans (h.trans r.back))
  · exact fun h => diff c (show (3 : Fin 4) ≠ 2 by decide) (t.top.symm.trans (h.trans r.top))
  · exact fun h => diff c (show (2 : Fin 4) ≠ 1 by decide) (t.base.symm.trans (h.trans r.base))
  exact fun h => diff c (show (1 : Fin 4) ≠ 2 by decide)
    (r.back.symm.trans ((h.mp (t.back.trans t.top.symm)).trans r.top))

end Window

end
end FourColor.Augment.Local.Straight
