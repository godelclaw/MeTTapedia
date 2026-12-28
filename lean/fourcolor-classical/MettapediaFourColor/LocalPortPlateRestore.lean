import MettapediaFourColor.LocalPortFloodDivide
import MettapediaFourColor.LocalPortPlateDivide
import MettapediaFourColor.StraightEraseFill

/-!
# Filling connected charts from a single exterior colouring
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
variable {P : Plate}

def Fits (P : Plate) (m : P.Label → Ink) := ∀ c i, m (P.base c) ≠ m (P.tip c i)

def Possible (P : Plate) (w : Word P.k) :=
  ∃ m : P.Label → Ink, (∀ j, m (P.rim j) = w j) ∧ P.Fits m

theorem split (i : P.Label) : (∃ c, i = P.base c) ∨ ∃ j, i = P.rim j := by
  by_cases a : i.val < P.n
  · exact .inl ⟨⟨i.val,a⟩,rfl⟩
  right
  refine ⟨⟨i.val-P.n,by have := i.isLt; omega⟩,Fin.ext ?_⟩
  exact (Nat.add_sub_of_le (Nat.le_of_not_gt a)).symm

variable [Finite W] {z : P.Label → W} (geo : WheelGeometricDomain.Data R)
    (h : Chart P R z) (room : P.Boundary)
include geo h room

theorem Chart.restore {q : W → Ink} (ok : Vertex.Proper (P.chartGraph G z) q)
    (ready : P.Possible (q ∘ z ∘ P.rim)) :
    ∃ f : W → Ink, Vertex.Proper G f ∧ ∀ v, ¬P.support z v → f v = q v := by
  classical
  obtain ⟨m,matchR,proper⟩ := ready
  let f := fun v => if t : P.support z v then m (P.base t.choose) else q v
  have keep (v) (o : ¬P.support z v) : f v = q v := dif_neg o
  have read (i : P.Label) : f (z i) = m i := by
    rcases split i with ⟨c,rfl⟩|⟨j,rfl⟩
    · have t : P.support z (z (P.base c)) := ⟨c,rfl⟩
      exact (dif_pos t).trans (congrArg m (congrArg P.base (h.centres geo room t.choose_spec)))
    exact (keep _ (h.outside geo room j)).trans (matchR j).symm
  have edge {v u : W} (s : P.support z v) (e : G.Adj v u) : f v ≠ f u := by
    obtain ⟨c,rfl⟩ := s
    obtain ⟨i,rfl⟩ := h.cover geo e
    rw [read,read]
    exact proper c i
  refine ⟨f,?_,keep⟩
  intro v u e
  by_cases a : P.support z v
  · exact edge a e
  by_cases b : P.support z u
  · exact (edge b e.symm).symm
  rw [keep _ a,keep _ b]
  exact ok ⟨a,b,e⟩

theorem Chart.route (disk : Divides (P.chartGraph G z) (z ∘ P.rim))
    {p : W → Ink} (ok : Vertex.Proper (P.chartGraph G z) p)
    {Goal : Word P.k → Prop} (paint : ∀ w, Goal w → P.Possible w)
    (solve : Reaches Goal (p ∘ z ∘ P.rim)) :
    ∃ f, Vertex.Route (P.chartGraph G z) p f ∧ Vertex.Proper G f := by
  obtain ⟨q,r,ready⟩ := solve disk p ok rfl
  obtain ⟨f,t,keep⟩ := h.restore geo room (Vertex.route_proper ok r) (paint _ ready)
  exact ⟨f,r.trans (Straight.Surround.fill_erased (G := G) (I := P.support z) keep),t⟩

end Plate
end
end FourColor.Augment.Local.Port.Wheel.Parallel
