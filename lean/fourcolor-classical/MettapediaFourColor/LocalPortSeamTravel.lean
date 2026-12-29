import MettapediaFourColor.LocalPortSeamGuide

/-!
# Transport along overlapping stars

Inside the chosen region, join a five-star to each of its spokes.
A path can pass between stars meeting in a single spoke. At a minimum
each connected component contains at most one vacancy, and all of
them can be moved to prescribed positions simultaneously.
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
def rails (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) : SimpleGraph W where
  Adj i j := G.Adj i j ∧ (FiveStar G s i ∨ FiveStar G s j)
  symm := ⟨fun _ _ h => ⟨h.1.symm,Or.symm h.2⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

omit [Finite W] [DecidableEq W] in
theorem guide_path (a : (rails G s).Reachable x y) : Guide G s {y} x := by
  obtain ⟨w⟩ := a
  induction w with
  | nil => exact .path (.root (Finset.mem_singleton_self _))
  | @cons i j k e _ t =>
    have l : G.Adj i j := e.1
    rcases e.2 with f|f
    · have h : Pull G s {j} i := .five f.degree l (f.petals l).1
        (.root (Finset.mem_singleton_self _))
      exact .next h (fun u m => (Finset.mem_singleton.mp m).symm ▸ t)
    exact .star f l.symm t

theorem Best.transport (b : Best G s p t q) (d : Triple.Atlas R) (cuts : StarCuts d.geo)
    (f : W → W) (plan : ∀ i ∈ t, (rails G s).Reachable i (f i)) :
    Set.InjOn f (↑t : Set W) ∧ ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧
      Best G s p (t.image f) r := by
  obtain ⟨l,a,m,r,e,k⟩ := b.stars d cuts (fun i => {f i}) fun i j => guide_path (plan i j)
  have eq (i) (mi : i ∈ t) := Finset.mem_singleton.mp (m i mi)
  rw [Finset.image_congr eq] at k
  exact ⟨fun i mi j mj h => a mi mj ((eq _ mi).trans (h.trans (eq _ mj).symm)),r,e,k⟩

omit [DecidableEq W] in
theorem Best.rail_separation (b : Best G s p t q) (d : Triple.Atlas R) (cuts : StarCuts d.geo)
    (mx : x ∈ t) (my : y ∈ t) (e : (rails G s).Reachable x y) : x = y := by
  classical
  by_contra ne
  let f := Function.update id x y
  have plan (i) (_ : i ∈ t) : (rails G s).Reachable i (f i) := by
    by_cases h : i = x
    · subst i
      simpa only [f,Function.update_self] using e
    rw [show f i = i from Function.update_of_ne h _ _]
  have fx : f x = y := Function.update_self _ _ _
  have fy : f y = y := Function.update_of_ne (Ne.symm ne) _ _
  exact ne ((b.transport d cuts f plan).1 mx my (fx.trans fy.symm))

omit [DecidableEq W] in
theorem FiveStar.attains (f : FiveStar G s h) (d : Triple.Atlas R)
    (cuts : StarCuts d.geo) (low : Low G s)
    (c : G.Adj h x) (sp : Spanned G s h x)
    (ok : Vertex.Proper (erase G (· ∈ s)) p) : Arrives G s p h := by
  classical
  obtain ⟨t,q,b⟩ := best ok
  have each (i) (m : i ∈ t) : Guide G s {h} i := by
    refine .next (sp.pulls low f.mem (f.petals c).1 c i (b.sub m)) ?_
    intro j e
    rcases Finset.mem_insert.mp e with rfl|e
    · exact .path (.root (Finset.mem_singleton_self _))
    rw [Finset.mem_singleton.mp e]
    exact .star f c (.path (.root (Finset.mem_singleton_self _)))
  obtain ⟨k,_,m,r,_,l⟩ := b.stars d cuts (fun _ => {h}) each
  exact ⟨r,l.reach,reopen (Finset.image_subset_iff.mpr m) l.ok⟩

omit [DecidableEq W] in
theorem OneOutside.interior (o : OneOutside G s) (low : Low G s)
    (conn : (G.induce (↑s : Set W)).Preconnected)
    (d : Triple.Atlas R) (cuts : StarCuts d.geo) (ok : Vertex.Proper (erase G (· ∈ s)) p)
    (m : h ∈ s) (five : G.degree h = 5) (inside : ∀ i, G.Adj h i → i ∈ s) :
    Arrives G s p h := by
  classical
  obtain ⟨j,e,a⟩ := o.neighbour low m
  have f : FiveStar G s h := ⟨m,five,fun i z => ⟨inside i z,low i (inside i z)⟩⟩
  exact f.attains d cuts low a (o.supply low d.geo conn m e a) ok

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
