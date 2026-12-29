import MettapediaFourColor.LocalPortVacancySheet

/-!
# One vacancy suffices throughout a region containing a five

Use the edge from the five to any one of its neighbours in the
region. Both endpoints can deliver to the neighbour. From any
exterior class we can reach every such destination, or fill the
entire region. Any edge in the region can receive a vacancy.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

variable [G.LocallyFinite] [DecidableEq W] {v w : W}

theorem Spanned.anchor (sp : Spanned G s x y) (low : Low G s)
    (mx : x ∈ s) (my : y ∈ s) (xy : G.Adj x y)
    (e : Sheet G s x y v w) (five : G.degree v = 5) :
    ∀ i ∈ s, Pull G s {w} i := by
  obtain ⟨mv,mw,vw⟩ := e.valid mx my xy
  intro i mi
  refine ((sp.change e mx my xy).pulls low mv mw vw i mi).bind ?_
  intro j mj
  rcases Finset.mem_insert.mp mj with rfl|m
  · exact .five five vw mw (.root (Finset.mem_singleton_self _))
  exact .root m

variable [Finite W]

theorem Best.only_one (b : Best G s p t q) (d : Triple.Atlas R)
    (plans : ∀ i ∈ t, Pull G s {v} i) :
    t.card ≤ 1 ∧ ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧
      Vertex.Proper (erase G (· ∈ ({v} : Finset W))) r := by
  obtain ⟨a,m,r,l,c⟩ := b.place d {v} plans
  have n := Finset.card_le_card m
  rw [Finset.card_singleton] at n
  exact ⟨(b.same_size c).le.trans n,r,l,reopen m c.ok⟩

theorem Spanned.two (sp : Spanned G s x y) (low : Low G s)
    (mx : x ∈ s) (my : y ∈ s) (xy : G.Adj x y)
    (d : Triple.Atlas R) (ok : Vertex.Proper (erase G (· ∈ s)) p) :
    ∃ t q, Best G s p t q ∧ t.card ≤ 2 ∧
    ∀ v w, Sheet G s x y v w →
      ∃ u ⊆ ({v,w} : Finset W), ∃ r,
        Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p u r := by
  obtain ⟨t,m,q,b⟩ := settle d ok {x,y} (sp.pulls low mx my xy)
  have bd := Finset.card_le_card m
  rw [Finset.card_pair xy.ne] at bd
  refine ⟨t,q,b,bd,?_⟩
  intro v w e
  obtain ⟨mv,mw,vw⟩ := e.valid mx my xy
  have f := (sp.change e mx my xy).pulls low mv mw vw
  exact b.place d {v,w} fun i mi => f i (b.sub mi)

theorem Spanned.one (sp : Spanned G s x y) (low : Low G s)
    (mx : x ∈ s) (my : y ∈ s) (xy : G.Adj x y)
    (pent : ∃ v ∈ s, G.degree v = 5)
    (d : Triple.Atlas R) (ok : Vertex.Proper (erase G (· ∈ s)) p) :
    ∃ t q, Best G s p t q ∧ t.card ≤ 1 ∧
      (∀ v w, Sheet G s x y v w → ∃ u ⊆ ({v,w} : Finset W), ∃ r,
        Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p u r) ∧
      ∀ v w, Sheet G s x y v w → G.degree v = 5 →
        ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧
          Vertex.Proper (erase G (· ∈ ({w} : Finset W))) r := by
  obtain ⟨t,q,b,_,each⟩ := sp.two low mx my xy d ok
  have key (v w) (e : Sheet G s x y v w) (five : G.degree v = 5) :=
    b.only_one (v := w) d fun i mi => sp.anchor low mx my xy e five i (b.sub mi)
  obtain ⟨v,mv,dv⟩ := pent
  obtain ⟨w,e⟩ := sp v mv
  exact ⟨t,q,b,(key v w e dv).1,each,fun i j a f => (key i j a f).2⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
