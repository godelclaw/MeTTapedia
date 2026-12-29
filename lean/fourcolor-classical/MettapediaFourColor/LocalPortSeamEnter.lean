import MettapediaFourColor.LocalPortSeamSpokes

/-!
# Entering a pentagon in the presence of arbitrary other vacancies

An extra vacancy on the boundary can be used as an exit. Otherwise
open the five spokes, use the decagon, and restore every spoke in
the original class. All other vacancies retain their positions.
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
  {t s u : Finset W} {h x y v z : W} {p q r : W → Ink}
variable [G.LocallyFinite] [Finite W] [DecidableEq W]
open FourColor.Augment.Local.Port.Wheel Height.Flood

def StarCuts (geo : WheelGeometricDomain.Data R) :=
  ∀ (d : G.Dart) (five : G.degree d.fst = 5)
    (six : ∀ i : Index 0, G.degree (petal R d (-i)) = 6),
    Divides (Wheel.puncture G d.fst) (decagon.z geo d five six decagon_order)

private theorem nest (f : FiveStar G s h)
    (b : Best G s p (Insert.insert x u) q) (out : x ∉ u)
    (a : G.Adj h x) (no : h ∉ u)
    (step : ∃ r, Vertex.Route (erase G (fun i => i ∈ Wheel.core G h ∨ i ∈ u)) q r ∧
      Vertex.Proper (erase G (fun i => i = h ∨ i ∈ u)) r) : Brings G s u p q h := by
  obtain ⟨r,l,v⟩ := step
  have us : u ⊆ s := (Finset.subset_insert _ _).trans b.sub
  have sub (j) (m : j ∈ Wheel.core G h ∨ j ∈ u) : j ∈ s := by
    rcases m with (rfl|e)|e
    · exact f.mem
    · exact (f.petals e).1
    exact us e
  have sub2 (j) (m : j ∈ Insert.insert x u) : j ∈ Wheel.core G h ∨ j ∈ u := by
    rcases Finset.mem_insert.mp m with rfl|e
    · exact .inl (.inr a)
    exact .inr e
  have ok : Vertex.Proper (erase G (fun i => i ∈ Wheel.core G h ∨ i ∈ u)) q :=
    fun _ _ e => b.ok ⟨mt (sub2 _) e.1,mt (sub2 _) e.2.1,e.2.2⟩
  have path : Vertex.Route (erase G (· ∈ s)) q r :=
    Vertex.restrict (G := erase G (· ∈ s))
    (H := erase G (fun i => i ∈ Wheel.core G h ∨ i ∈ u)) id
    (fun _ _ e => ⟨mt (sub _) e.1,mt (sub _) e.2.1,e.2.2⟩) ok l
  refine ⟨no,r,path,Finset.insert_subset f.mem us,b.reach.trans path,?_,?_⟩
  · intro j k e
    exact v ⟨mt Finset.mem_insert.mpr e.1,mt Finset.mem_insert.mpr e.2.1,e.2.2⟩
  intro t sub w e m
  rw [Finset.card_insert_of_notMem no,← Finset.card_insert_of_notMem out]
  exact b.least t sub w e m

theorem FiveStar.enter (f : FiveStar G s h) (d : Triple.Atlas R)
    (cuts : StarCuts d.geo) (b : Best G s p (Insert.insert x u) q) (out : x ∉ u)
    (a : G.Adj h x) : Brings G s u p q h := by
  have no : h ∉ u := fun l =>
    b.clear d (Finset.mem_insert_of_mem l) f.degree (Finset.mem_insert_self _ _) a
  by_cases touch : ∃ y, G.Adj h y ∧ ∃ z ∈ u, G.Adj y z
  · obtain ⟨y,c,z,m,e⟩ := touch
    exact f.blocked d b out a c m e
  by_cases old : ∃ y, G.Adj h y ∧ G.degree y = 5
  · obtain ⟨y,c,low⟩ := old
    obtain ⟨ny,w,l,k⟩ := f.spokes d b out a c
    obtain ⟨n,r,g,t⟩ := k.forward ny d low c.symm f.mem
    exact ⟨n,r,l.trans g,t⟩
  let e : G.Dart := ⟨(h,x),a⟩
  have six (i : Index 0) : G.degree (petal R e (-i)) = 6 :=
    (f.petals (petal_adjacent R e (-i))).2.resolve_left
      (fun r => old ⟨_,petal_adjacent R e (-i),r⟩)
  apply nest f b out a no
  apply RingWalk.trace d.geo e f.degree six (cuts e f.degree six)
  · intro i z
    obtain ⟨_,y,m,r⟩ := decagon.outermost d.geo e f.degree six decagon_order i
    exact touch ⟨y,m,_,z,r⟩
  intro j k m
  have sub (j) (v : j ∈ Insert.insert x u) : j ∈ Wheel.core G h ∨ j ∈ u :=
    by
      rcases Finset.mem_insert.mp v with rfl|u
      · exact .inl (.inr a)
      exact .inr u
  exact b.ok ⟨mt (sub _) m.1,mt (sub _) m.2.1,m.2.2⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
