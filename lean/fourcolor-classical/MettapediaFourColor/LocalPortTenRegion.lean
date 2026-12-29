import MettapediaFourColor.LocalPortTenArrival

/-!
# Spacing and chains at all unreachable sites

Fix the starting exterior once. Within a low region, unreachable
sites have disjoint closed neighbourhoods. Every neighbour in the
region has degree six and carries both the path and the ten choices.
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
  {s : Finset W} {x y u : W} {p q : W → Ink}

def Visits (G : SimpleGraph W) (s : Finset W) (p : W → Ink) :=
  ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → Arrives G s p x ∨ Arrives G s p y

variable [G.LocallyFinite] [Finite W]

theorem OneOutside.visits (o : OneOutside G s) (low : Low G s)
    (conn : (G.induce (↑s : Set W)).Preconnected)
    (pent : ∃ v ∈ s, G.degree v = 5)
    (d : Triple.Atlas R) (ok : Vertex.Proper (erase G (· ∈ s)) p) : Visits G s p := by
  classical
  obtain ⟨t,q,best,bound,h⟩ := o.region low conn pent d ok
  intro x mx y my e
  obtain ⟨u,sub,r,_,b⟩ := (h x mx y my e).1
  by_cases a : x ∈ u
  · have no : y ∉ u := by
      intro c
      have le := Finset.card_le_card (show ({x,y} : Finset W) ⊆ u from by
        exact Finset.insert_subset a (Finset.singleton_subset_iff.mpr c))
      rw [Finset.card_pair e.ne] at le
      have ub := b.least t best.sub q best.reach best.ok
      exact (by omega)
    exact .inl ⟨r,b.reach,reopen (by
      intro i mi
      exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp (sub mi)).resolve_right
        (fun h => no ((Finset.mem_singleton.mp h) ▸ mi)))) b.ok⟩
  exact .inr ⟨r,b.reach,reopen (by
    intro i mi
    exact (Finset.mem_insert.mp (sub mi)).resolve_left (fun h => a (h ▸ mi))) b.ok⟩

theorem Visits.neighbour (h : Visits G s p) (low : Low G s)
    (d : Triple.Atlas R) (mx : x ∈ s) (my : y ∈ s) (e : G.Adj x y)
    (miss : ¬Arrives G s p y) :
    Arrives G s p x ∧ G.degree x = 6 := by
  classical
  have a := (h _ mx _ my e).resolve_right miss
  exact ⟨a,(low _ mx).resolve_left fun b => miss (a.push d mx my e b)⟩

theorem Visits.spacing (h : Visits G s p) (low : Low G s)
    (d : Triple.Atlas R) (my : y ∈ s) (mu : u ∈ s) (ne : y ≠ u)
    (a : ¬Arrives G s p y) (b : ¬Arrives G s p u) :
    ¬ G.Adj y u ∧ ∀ x ∈ s, G.Adj x y → ¬G.Adj x u := by
  classical
  refine ⟨fun e => b ((h _ my _ mu e).resolve_left a),?_⟩
  intro x mx xy xu
  obtain ⟨v,f⟩ := h.neighbour low d mx my xy a
  exact b ((v.fork d mx my mu xy xu ne f).resolve_left a)

def Flank (R : Data G) (s : Finset W) (p : W → Ink) (x y : W) :=
  G.degree x = 6 ∧ ∃ z : Fin 6 → W, RimAt R x z ∧ z 0 = y ∧
  (∃ q, Vertex.Route (erase G (· ∈ s)) p q ∧
    Vertex.Proper (erase G (· ∈ ({x} : Finset W))) q ∧
    ∀ i : Fin 13, i < 10 → ∃ r, Vertex.Route (erase G (· ∈ ({x} : Finset W))) q r ∧
      Hex.tag (r ∘ z) = i) ∧
  (let E := erase G (· ∈ ({y,x} : Finset W))
   ∀ q, Vertex.Route (erase G (· ∈ s)) p q → Vertex.Proper E q →
    (Vertex.forced E q).Adj (z 1) (z 5) ∧
    ∀ r, Vertex.Route E q r →
      (Vertex.chains E r (r (z 1) + r (z 5))).Reachable (z 1) (z 5))

theorem Visits.flank (h : Visits G s p) (low : Low G s)
    (d : Triple.Atlas R) (mx : x ∈ s) (my : y ∈ s) (e : G.Adj x y)
    (miss : ¬ Arrives G s p y) : Flank R s p x y := by
  classical
  obtain ⟨a,f⟩ := h.neighbour low d mx my e miss
  obtain ⟨z,row,start⟩ := RimAt.around d.geo f e
  exact ⟨f,z,row,start,ten_routes d mx my f row start a miss,fun _ => held d mx my row start miss⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
