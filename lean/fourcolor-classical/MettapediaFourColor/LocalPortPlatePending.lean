import MettapediaFourColor.LocalPortPlateContract

/-!
# Reading and filling a disk with other vacancies still open
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Height.Flood
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : Plate} {z : P.Label → W} {j : P.Cell} {entry exit : List (Pick P.k)}
  {s t : Finset W} {p q : W → Ink}

/-- The only required colours are the rim and the cells actually consulted
by the entrance rule. A vacant interior vertex may lie in either disk. -/
def Available (P : Plate) (z : P.Label → W) (s : Finset W) (l : List (Pick P.k)) :=
  (∀ i, z (P.rim i) ∉ s) ∧ ∀ a ∈ l, ∀ c : P.Cell, a.cell = c.val ∨ c.val ∈ a.prior →
    z (P.base c) ∉ s

/-- All occupied cells remain occupied. Every pending cell belonging
to this disk is coloured, including those omitted by the entrance. -/
def Leaves (P : Plate) (z : P.Label → W) (s t : Finset W) :=
  ∀ x, x ∈ t ↔ x ∈ s ∧ ¬ P.support z x

variable [Finite W] (geo : WheelGeometricDomain.Data R) (h : Chart P R z) (room : P.Boundary)

omit [Finite W] in
include h in
theorem Chart.read_available (read : P.Reads j entry) (m : P.Available z s entry)
    (ok : Vertex.Proper (Moment.erase G (· ∈ s)) p) :
    Pick.Fills entry (p ∘ z ∘ P.rim) := by
  let f := fun i => if hi : i < P.n then p (z (P.base ⟨i,hi⟩)) else (0 : Ink)
  have pick (i : P.Cell) : f i.val = p (z (P.base i)) := dite_eq_left i.isLt
  refine ⟨f,?_⟩
  intro a ha
  obtain ⟨c,eq,_,earlier,outer⟩ := read a ha
  have kept := m.2 a ha c (.inl eq.symm)
  rw [← eq,pick]
  constructor
  · intro i hi
    obtain ⟨d,rfl,_,link⟩ := earlier i hi
    rw [pick]
    exact ok ⟨kept,m.2 a ha d (.inr hi),h.adj link⟩
  intro i hi
  exact ok ⟨kept,m.1 i,h.adj (outer i hi)⟩

include geo h room
theorem Chart.write_available (leaves : P.Leaves z s t)
    (ok : Vertex.Proper (P.chartGraph (Moment.erase G (· ∈ s)) z) q)
    (ready : P.Possible (q ∘ z ∘ P.rim)) :
    ∃ f, Vertex.Proper (Moment.erase G (· ∈ t)) f ∧ ∀ v, ¬ P.support z v → f v = q v := by
  classical
  obtain ⟨m,matchR,proper⟩ := ready
  let f := fun v => if t : P.support z v then m (P.base t.choose) else q v
  have keep (v) (o : ¬P.support z v) : f v = q v := dite_eq_right o
  have read (i : P.Label) : f (z i) = m i := by
    rcases split i with ⟨c,rfl⟩|⟨j,rfl⟩
    · have t : P.support z (z (P.base c)) := ⟨c,rfl⟩
      exact (dite_eq_left t).trans (congrArg m (congrArg P.base (h.centres geo room t.choose_spec)))
    exact (keep _ (h.outside geo room j)).trans (matchR j).symm
  have edge {v u : W} (s : P.support z v) (e : G.Adj v u) : f v ≠ f u := by
    obtain ⟨c,rfl⟩ := s
    obtain ⟨i,rfl⟩ := h.cover geo e
    rw [read,read]
    exact proper c i
  refine ⟨f,?_,keep⟩
  intro v u e
  by_cases a : P.support z v
  · exact edge a e.2.2
  by_cases b : P.support z u
  · exact (edge b e.2.2.symm).symm
  rw [keep _ a,keep _ b]
  exact ok ⟨a,b,fun m => e.1 ((leaves v).mpr ⟨m,a⟩),
    fun m => e.2.1 ((leaves u).mpr ⟨m,b⟩),e.2.2⟩

theorem Chart.patch (cut : Divides (P.chartGraph G z) (z ∘ P.rim))
    (read : P.Reads j entry) (cover : P.Covers exit)
    (repair : ∀ w, Proper w → Pick.Fills entry w → Reaches (Pick.Fills exit) w)
    (m : P.Available z s entry) (leaves : P.Leaves z s t)
    (ok : Vertex.Proper (Moment.erase G (· ∈ s)) p) :
    ∃ q, Vertex.Route (P.chartGraph (Moment.erase G (· ∈ s)) z) p q ∧
      Vertex.Proper (Moment.erase G (· ∈ t)) q := by
  let E := Moment.erase G (· ∈ s)
  have disk : Divides (P.chartGraph E z) (z ∘ P.rim) := by
    intro w a i turn
    obtain ⟨k,n,u,b,f,l⟩ := cut w a i turn
    exact ⟨k,n,u,b,fun _ _ e same => f ⟨e.1,e.2.1,e.2.2.2.2⟩ same,l⟩
  have rim : Proper (p ∘ z ∘ P.rim) :=
    fun i => ok ⟨m.1 _,m.1 _,(h.sides geo room i).2.2⟩
  have exterior : Vertex.Proper (P.chartGraph E z) p := fun _ _ e => ok e.2.2
  obtain ⟨q,r,ready⟩ := repair _ rim (h.read_available read m ok) disk p exterior rfl
  obtain ⟨f,a,keep⟩ := h.write_available geo room leaves
    (Vertex.route_proper exterior r) (possible _ _ cover _ ready)
  exact ⟨f,r.trans (Straight.Surround.fill_erased (G := E) (I := P.support z) keep),a⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
