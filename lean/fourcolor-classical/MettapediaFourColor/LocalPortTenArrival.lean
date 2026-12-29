import MettapediaFourColor.LocalPortTenGate
import MettapediaFourColor.LocalPortVacancyRegion

/-!
# Consequences of an unreachable destination in a fixed exterior class

A destination is reachable when the entire graph away from that
one vertex is properly coloured. Reopening its neighbour permits
more exchanges, all in the original class.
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
  {t s : Finset W} {x y u : W} {p q : W → Ink} {z : Fin 6 → W}

def Arrives (G : SimpleGraph W) (s : Finset W) (p : W → Ink) (x : W) :=
  ∃ q, Vertex.Route (erase G (· ∈ s)) p q ∧
    Vertex.Proper (erase G (· ∈ ({x} : Finset W))) q

variable [Finite W]

theorem arrival [DecidableEq W] (mx : x ∈ s) (my : y ∈ s) (ne : x ≠ y)
    (w : Vertex.Route (erase G (· ∈ s)) p q)
    (ok : Vertex.Proper (erase G (· ∈ ({x} : Finset W))) q)
    (go : Transfer G {x} q x y) : Arrives G s p y := by
  obtain ⟨r,l,h⟩ := go
  have sub : insert y ({x} : Finset W) ⊆ s :=
    Finset.insert_subset my (Finset.singleton_subset_iff.mpr mx)
  refine ⟨r,w.trans (reopen_route sub (reopen (Finset.subset_insert y _) ok) l),?_⟩
  rw [show ({y,x} : Finset W).erase x = {y} by ext j; simp; grind] at h
  exact h

variable [G.LocallyFinite]

theorem ten_routes (d : Triple.Atlas R) (mx : x ∈ s) (my : y ∈ s)
    (six : G.degree x = 6) (f : RimAt R x z) (zero : z 0 = y)
    (start : Arrives G s p x) (stop : ¬Arrives G s p y) :
    ∃ q, Vertex.Route (erase G (· ∈ s)) p q ∧
      Vertex.Proper (erase G (· ∈ ({x} : Finset W))) q ∧
      ∀ i : Fin 13, i < 10 → ∃ r, Vertex.Route (erase G (· ∈ ({x} : Finset W))) q r ∧
        Hex.tag (r ∘ z) = i := by
  classical
  subst y
  obtain ⟨q,w,ok⟩ := start
  exact ⟨q,w,ok,ten_at d f (Finset.mem_singleton_self _) six ok
    (by simpa using (f.spoke 0).symm.ne)
    (fun go => stop (arrival mx my (f.spoke 0).ne w ok go))⟩

theorem held [DecidableEq W] (d : Triple.Atlas R) (mx : x ∈ s) (my : y ∈ s)
    (f : RimAt R x z) (zero : z 0 = y) (stop : ¬Arrives G s p y)
    (w : Vertex.Route (erase G (· ∈ s)) p q)
    (ok : Vertex.Proper (erase G (· ∈ ({y,x} : Finset W))) q) :
    let E := erase G (· ∈ ({y,x} : Finset W))
    (Vertex.forced E q).Adj (z 1) (z 5) ∧
      ∀ r, Vertex.Route E q r →
        (Vertex.chains E r (r (z 1) + r (z 5))).Reachable (z 1) (z 5) := by
  subst y
  have sub : ({z 0,x} : Finset W) ⊆ s :=
    Finset.insert_subset my (Finset.singleton_subset_iff.mpr mx)
  have no : ¬Transfer G {z 0,x} q x (z 0) := by
    rintro ⟨r,l,h⟩
    rw [Finset.insert_eq_of_mem (by simp : z 0 ∈ ({z 0,x} : Finset W))] at l h
    have ne := (f.spoke 0).ne
    rw [show ({z 0,x} : Finset W).erase x = {z 0} by ext j; simp; grind] at h
    exact stop ⟨r,w.trans (reopen_route sub ok l),h⟩
  have e := across d f (by simp) ok no
  rw [Finset.insert_eq_of_mem (by simp : z 0 ∈ ({z 0,x} : Finset W))] at e
  exact e

theorem Arrives.push (start : Arrives G s p x) (d : Triple.Atlas R)
    (mx : x ∈ s) (my : y ∈ s) (e : G.Adj x y) (five : G.degree x = 5) :
    Arrives G s p y := by
  classical
  obtain ⟨q,w,ok⟩ := start
  obtain ⟨r,l,h⟩ := send d five e (Finset.mem_singleton_self _) ok
  exact arrival mx my e.ne w ok ⟨r,reopen_route (Finset.subset_insert y _) ok l,h⟩

theorem Arrives.fork (start : Arrives G s p x) (d : Triple.Atlas R)
    (mx : x ∈ s) (my : y ∈ s) (mu : u ∈ s) (e : G.Adj x y) (a : G.Adj x u)
    (ne : y ≠ u) (six : G.degree x = 6) : Arrives G s p y ∨ Arrives G s p u := by
  classical
  obtain ⟨q,w,ok⟩ := start
  obtain ⟨r,rfl|rfl,v,l,h⟩ := six_send d six e a ne (Finset.mem_singleton_self _) ok
  · exact .inl (arrival mx my e.ne w ok ⟨v,reopen_route (Finset.subset_insert _ _) ok l,h⟩)
  exact .inr (arrival mx mu a.ne w ok ⟨v,reopen_route (Finset.subset_insert _ _) ok l,h⟩)

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
