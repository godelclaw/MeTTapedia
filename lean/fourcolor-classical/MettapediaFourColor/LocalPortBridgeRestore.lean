import MettapediaFourColor.LocalPortBridgeDistinct

/-!
# Refilling both sixes and both fives

The exterior graph keeps all edges off the four centres. Any filling
of its eight boundary locations consequently extends to the original
graph. The only coordinates written in this last step are isolated in
the exterior.
-/
namespace FourColor.Augment.Local.Port.Dual.PlanarCuts.Bridge
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord Moment
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {h j x y : V} {z : Fin 8 → V}
namespace Rows

variable [G.LocallyFinite] [Finite V] (f : Rows R h j x y z) (geo : WheelGeometricDomain.Data R)
  {p : V → Ink}
include f geo

theorem restore (ok : Vertex.Proper (erase G (inside h j x y)) p)
    (paintable : fill (p ∘ z)) :
    ∃ q, Vertex.Route (erase G (inside h j x y)) p q ∧ Vertex.Proper G q ∧
      ∀ v, ¬inside h j x y v → q v = p v := by
  obtain ⟨a,a0,a1,a2,b,ba,b4,b5,b6,⟨c,ca,cb,c2,c3,c4⟩,d,da,db,d6,d7,d0⟩ := paintable
  let q (v : V) := if v = h then a else if v = j then b else
    if v = x then c else if v = y then d else p v
  have keep (v) (l : ¬inside h j x y v) : q v = p v := by
    simp only [inside,not_or] at l
    simp only [q,ite_eq_right l.1,ite_eq_right l.2.1,ite_eq_right l.2.2.1,ite_eq_right l.2.2.2]
  have rim (i) := keep _ (f.far geo i)
  have ah : q h = a := by simp only [q,ite_true]
  have bj : q j = b := by
    have ne : j ≠ h := (f.hub.spoke 1).symm.ne
    simp only [q,ite_eq_right ne,ite_true]
  have cx : q x = c := by
    have ne : x ≠ h := (f.hub.spoke 0).symm.ne
    have nx : x ≠ j := (f.mate.spoke 2).symm.ne
    simp only [q,ite_eq_right ne,ite_eq_right nx,ite_true]
  have dy : q y = d := by
    have ne : y ≠ x := f.hub.dist.ne (by decide : (2 : Fin 6) ≠ 0)
    have ny : y ≠ h := (f.hub.spoke 2).symm.ne
    have nj : y ≠ j := (f.mate.spoke 0).symm.ne
    simp only [q,ite_eq_right ny,ite_eq_right nj,ite_eq_right ne,ite_true]
  rw [← ah] at a0 a1 a2 ba ca da
  rw [← bj] at b4 b5 b6 ba cb db
  rw [← cx] at c2 c3 c4 ca cb
  rw [← dy] at d6 d7 d0 da db
  have fix_rim (i) : p (z i) = q (z i) := (rim i).symm
  simp only [Function.comp_apply,fix_rim] at a0 a1 a2 b4 b5 b6 c2 c3 c4 d6 d7 d0
  have centre {u v} (s : inside h j x y u) (e : G.Adj u v) : q u ≠ q v := by
    rcases s with rfl|rfl|rfl|rfl
    · obtain ⟨i,rfl⟩ := f.hub.covers e
      fin_cases i
      exacts [ca.symm,ba.symm,da.symm,a0,a1,a2]
    · obtain ⟨i,rfl⟩ := f.mate.covers e
      fin_cases i
      exacts [db.symm,ba,cb.symm,b4,b5,b6]
    · obtain ⟨i,rfl⟩ := f.top.covers e
      fin_cases i
      exacts [cb,ca,c2,c3,c4]
    obtain ⟨i,rfl⟩ := f.bottom.covers e
    fin_cases i
    exacts [da,db,d6,d7,d0]
  have full : Vertex.Proper G q := by
    intro u v e
    by_cases au : inside h j x y u
    · exact centre au e
    by_cases av : inside h j x y v
    · exact (centre av e.symm).symm
    rw [keep _ au,keep _ av]
    exact ok ⟨au,av,e⟩
  refine ⟨q,Vertex.from_support ok (fun _ _ e => full e.2.2) (a := A) (by decide) ?_,full,keep⟩
  intro u v e
  rw [keep _ e.1,keep _ e.2.1]

end Rows
end
end FourColor.Augment.Local.Port.Dual.PlanarCuts.Bridge
