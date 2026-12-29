import MettapediaFourColor.LocalPortFiveOdd

/-!
# After as many reinsertions as possible in one Kempe class

The outer class uses the original set of holes. At a minimum we work
in a smaller orbit, swapping on the graph with the other centres
already restored. Every such swap restricts to a sequence of outer
swaps. This keeps all earlier restorations while giving the product
law on the holes still present.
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
  {s t : Finset W} {z : W → Fin 5 → W} {x : W} {p q : W → Ink}

structure Best (G : SimpleGraph W) (s : Finset W) (p : W → Ink) (t : Finset W)
    (q : W → Ink) : Prop where
  sub : t ⊆ s
  reach : Vertex.Route (erase G (· ∈ s)) p q
  ok : Vertex.Proper (erase G (· ∈ t)) q
  least : ∀ u ⊆ s, ∀ r, Vertex.Route (erase G (· ∈ s)) p r →
    Vertex.Proper (erase G (· ∈ u)) r → t.card ≤ u.card

theorem best (ok : Vertex.Proper (erase G (· ∈ s)) p) : ∃ t q, Best G s p t q := by
  classical
  let choices := s.powerset.filter fun u => ∃ r, Vertex.Route (erase G (· ∈ s)) p r ∧
    Vertex.Proper (erase G (· ∈ u)) r
  have yes : s ∈ choices := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),p,.refl,ok⟩
  obtain ⟨t,mt,least⟩ := Finset.exists_min_image choices Finset.card ⟨s,yes⟩
  obtain ⟨sub,q,reach,proper⟩ := Finset.mem_filter.mp mt
  exact ⟨t,q,Finset.mem_powerset.mp sub,reach,proper,fun u hu r a b =>
    least u (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu,r,a,b⟩)⟩

variable [Finite W]

theorem Best.keep (b : Best G s p t q) {r} (walk : Vertex.Route (erase G (· ∈ t)) q r) :
    Vertex.Route (erase G (· ∈ s)) p r :=
  b.reach.trans (Vertex.restrict (G := erase G (· ∈ s)) (H := erase G (· ∈ t)) id
    (fun _ _ e => ⟨fun a => e.1 (b.sub a),fun a => e.2.1 (b.sub a),e.2.2⟩) b.ok walk)

theorem Best.stop [DecidableEq W] (b : Best G s p t q) : ¬Fill G t q := by
  rintro ⟨x,hx,r,w,h⟩
  exact (Finset.card_erase_lt_of_mem hx).not_ge
    (b.least _ ((Finset.erase_subset _ _).trans b.sub) r (b.keep w) h)

variable [G.LocallyFinite]

theorem Best.choose (b : Best G s p t q) (f : Family R t z) (d : Triple.Atlas R) :
    ∃ r, Vertex.Route (erase G (· ∈ s)) p r ∧ Vertex.Route (erase G (· ∈ t)) q r ∧
      Vertex.Proper (erase G (· ∈ t)) r ∧ ∀ x ∈ t, r (z x 0) = r (z x 2) := by
  classical
  obtain ⟨r,h,a⟩ := (f.select d b.ok).resolve_left b.stop
  exact ⟨r,b.keep h,h,a⟩

theorem Best.separate (b : Best G s p t q) (f : Family R t z) (d : Triple.Atlas R)
    {u v} (e : (erase G (· ∈ t)).Adj u v) : ¬Tied t z u v := by
  obtain ⟨r,_,_,ok,agree⟩ := b.choose f d
  exact fun eq => ok e (eq.agree agree)

omit [Finite W] in
theorem Best.fraction [Fintype W] [DecidableEq W] (b : Best G s p t q)
    (f : Family R t z) (d : Triple.Atlas R) :
    let E := erase G (· ∈ t)
    let Z := slice E (Vertex.Route E q)
    5 ^ t.card * (hit Z z t).card = Z.card := by
  refine f.product d (.orbit _ q) ?_
  intro r mr x hx
  obtain ⟨ok,w⟩ := (Finset.mem_filter.mp mr).2
  by_contra miss
  obtain ⟨a,u,v⟩ := f.put hx ok miss
  exact b.stop ⟨x,hx,a,w.trans u,v⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
