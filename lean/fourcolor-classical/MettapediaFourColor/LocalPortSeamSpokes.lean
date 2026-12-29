import MettapediaFourColor.LocalPortSeamPatch

/-!
# Moving a vacancy between any two spokes

Starting on a spoke, aim for a specified spoke. Use the centre and
the next spoke as the two exits at each six. Only the vertices of
the star are constrained. The rest of the open region is arbitrary.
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
structure FiveStar (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (h : W) : Prop where
  mem : h ∈ s
  degree : G.degree h = 5
  petals : ∀ ⦃i⦄, G.Adj h i → i ∈ s ∧ (G.degree i = 5 ∨ G.degree i = 6)

omit [DecidableEq W] in
theorem FiveStar.pulls (f : FiveStar G s h) (d : Triple.Atlas R)
    (a : G.Adj h x) (c : G.Adj h y) : Pull G s {y} x := by
  obtain ⟨l,b,e⟩ := RimAt.around d.geo f.degree c
  have middle : Pull G s {y} h :=
    .five f.degree c (f.petals c).1 (.root (Finset.mem_singleton_self _))
  have follow {i j} (adj : G.Adj i j) (one : G.Adj h i) (two : G.Adj h j)
      (g : Pull G s {y} j) : Pull G s {y} i := by
    rcases (f.petals one).2 with low|low
    · exact .five low one.symm f.mem middle
    exact .six low one.symm adj two.ne f.mem (f.petals two).1 middle g
  obtain ⟨i,rfl⟩ := b.covers a
  refine (positions (P := fun _ => True) (Q := fun j => Pull G s {y} (l j))
    (i := 0) (j := i) (by decide) (fun _ _ => trivial) trivial trivial ?_).mp ?_
  · intro j _ _
    have m := b.edge d.geo.triangular j
    exact ⟨follow m.symm (b.spoke _) (b.spoke _),follow m (b.spoke _) (b.spoke _)⟩
  rw [e]
  exact .root (Finset.mem_singleton_self _)

abbrev Brings (G : SimpleGraph W) (s u : Finset W) (p q : W → Ink) (y : W) :=
  y ∉ u ∧ ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p (Insert.insert y u) r

theorem FiveStar.spokes (f : FiveStar G s h) (d : Triple.Atlas R)
    (b : Best G s p (Insert.insert x u) q) (out : x ∉ u)
    (a : G.Adj h x) (c : G.Adj h y) : Brings G s u p q y := by
  obtain ⟨i,m,v⟩ := b.pull out d (f.pulls d a c)
  rwa [Finset.mem_singleton.mp m] at v

/-- Another vacancy adjacent to the ring serves as one of two exits.
Moving to that exit would contradict minimality. -/
theorem FiveStar.blocked (f : FiveStar G s h) (d : Triple.Atlas R)
    (b : Best G s p (Insert.insert x u) q) (out : x ∉ u)
    (a : G.Adj h x) (c : G.Adj h y) (m : z ∈ u) (e : G.Adj y z) :
    Brings G s u p q h := by
  have nh : h ∉ u := fun l =>
    b.clear d (Finset.mem_insert_of_mem l) f.degree (Finset.mem_insert_self _ _) a
  obtain ⟨ny,w,l,k⟩ := f.spokes d b out a c
  rcases (f.petals c).2 with low|low
  · obtain ⟨n,r,g,t⟩ := k.forward ny d low c.symm f.mem
    exact ⟨n,r,l.trans g,t⟩
  obtain ⟨i,rfl|rfl,n,r,g,t⟩ := k.either ny d low c.symm e
    (by rintro rfl; contradiction) f.mem (b.sub (Finset.mem_insert_of_mem m))
  · exact ⟨n,r,l.trans g,t⟩
  exact (n m).elim

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
