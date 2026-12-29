import MettapediaFourColor.LocalPortVacancySupply

/-!
# From a vacancy to an actual edge conflict

Once a field fails only at x, send that vacancy along one of the
specified spokes. With every other edge proper, either the whole
graph has been coloured or exactly the selected spoke fails.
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

variable {v : W} [DecidableEq W]

def Available (G : SimpleGraph W) (s : Finset W) (p : W → Ink) (x y : W) :=
  ∃ q, Vertex.Route (erase G (· ∈ s)) p q ∧ Defect G x y q

def Finishes (G : SimpleGraph W) (s : Finset W) (p : W → Ink) :=
  ∃ q, Vertex.Route (erase G (· ∈ s)) p q ∧ Vertex.Proper G q

theorem point_conflict (e : G.Adj x y)
    (ok : Vertex.Proper (erase G (· ∈ ({x} : Finset W))) p)
    (l : Vertex.Route (erase G (· ∈ ({x} : Finset W))) p q)
    (good : Vertex.Proper (erase G (· ∈ (insert y ({x} : Finset W)).erase x)) q) :
    Vertex.Proper G q ∨ Defect G x y q := by
  by_cases a : Vertex.Proper G q
  · exact .inl a
  have b := Vertex.route_proper ok l
  have both {i j} (ij : G.Adj i j) (same : q i = q j) :
      (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
    have cx : i = x ∨ j = x := Classical.byContradiction fun h =>
      b ⟨fun u => h (.inl (Finset.mem_singleton.mp u)),
         fun u => h (.inr (Finset.mem_singleton.mp u)),ij⟩ same
    have cy : i = y ∨ j = y := by
      by_contra n
      simp only [not_or] at n
      exact good ⟨by simp [n.1],by simp [n.2],ij⟩ same
    have diff := ij.ne
    rcases cx with rfl|rfl <;> rcases cy with rfl|rfl <;> simp_all
  refine .inr ⟨?_,fun _ _ i j => both i j⟩
  by_contra ne
  exact a fun _ _ i j => (both i j).elim
    (by rintro ⟨rfl,rfl⟩; exact ne j) (by rintro ⟨rfl,rfl⟩; exact ne j.symm)

variable [G.LocallyFinite] [Finite W]

theorem realise (mx : x ∈ s) (e : G.Adj x y)
    (q0 : Vertex.Route (erase G (· ∈ s)) p q)
    (ok : Vertex.Proper (erase G (· ∈ ({x} : Finset W))) q)
    (l : Vertex.Route (erase G (· ∈ ({x} : Finset W))) q r)
    (good : Vertex.Proper (erase G (· ∈ (insert y ({x} : Finset W)).erase x)) r)
    (stop : ¬Finishes G s p) : Available G s p x y := by
  have w := q0.trans (reopen_route (Finset.singleton_subset_iff.mpr mx) ok l)
  exact ⟨r,w,(point_conflict e ok l good).resolve_left (fun h => stop ⟨r,w,h⟩)⟩

theorem openings_at (d : Triple.Atlas R) (mx : x ∈ s)
    (q0 : Vertex.Route (erase G (· ∈ s)) p q)
    (ok : Vertex.Proper (erase G (· ∈ ({x} : Finset W))) q)
    (stop : ¬Finishes G s p) :
    (G.degree x = 5 → ∀ y, G.Adj x y → Available G s p x y) ∧
    (G.degree x = 6 → ∀ y v, G.Adj x y → G.Adj x v → y ≠ v →
      Available G s p x y ∨ Available G s p x v) := by
  constructor
  · intro five y e
    obtain ⟨_,l,h⟩ := send d five e (Finset.mem_singleton_self x) ok
    exact realise mx e q0 ok l h stop
  intro six y v e a ne
  obtain ⟨_,rfl|rfl,_,l,h⟩ := six_send d six e a ne (Finset.mem_singleton_self x) ok
  · exact .inl (realise mx e q0 ok l h stop)
  exact .inr (realise mx a q0 ok l h stop)

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
