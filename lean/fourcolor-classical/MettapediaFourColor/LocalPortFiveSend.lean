import MettapediaFourColor.LocalPortFiveAdjacent

/-!
# Sending a vacant pentagon along any spoke

Give up one neighbour of a five. In the exterior, the other four
neighbours can be made to miss a colour. Arbitrarily many additional
holes may already be open.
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

theorem reopen (sub : t ⊆ s) (ok : Vertex.Proper (erase G (· ∈ t)) p) :
    Vertex.Proper (erase G (· ∈ s)) p :=
  fun _ _ e => ok ⟨fun a => e.1 (sub a),fun a => e.2.1 (sub a),e.2.2⟩

theorem reopen_route [Finite W] (sub : t ⊆ s) (ok : Vertex.Proper (erase G (· ∈ t)) p)
    (w : Vertex.Route (erase G (· ∈ t)) p q) : Vertex.Route (erase G (· ∈ s)) p q :=
  Vertex.restrict (G := erase G (· ∈ s)) (H := erase G (· ∈ t)) id
    (fun _ _ e => ⟨fun a => e.1 (sub a),fun a => e.2.1 (sub a),e.2.2⟩) ok w

variable [Finite W]

theorem Best.rebase (b : Best G s p t q) (sub : t ⊆ u) (inc : u ⊆ s) :
    Best G u q t q := by
  refine ⟨sub,.refl,b.ok,?_⟩
  intro v hv w step ok
  exact b.least v (hv.trans inc) w (b.reach.trans (reopen_route inc (reopen sub b.ok) step)) ok

variable [G.LocallyFinite] [DecidableEq W]

theorem send (d : Triple.Atlas R) (five : G.degree x = 5)
    (e : G.Adj x y) (m : x ∈ t) (ok : Vertex.Proper (erase G (· ∈ t)) q) :
    ∃ r, Vertex.Route (erase G (· ∈ t)) q r ∧
      Vertex.Proper (erase G (· ∈ (insert y t).erase x)) r := by
  obtain ⟨z,f,start⟩ := RimAt.around d.geo five e
  have disk : Divides (erase G (· ∈ t)) z := by
    intro w a i turn
    obtain ⟨j,n,u,g,v,k⟩ := d.five f w a i turn
    refine ⟨j,n,u,g,?_,k⟩
    intro r l edge same
    exact v ⟨fun hr => edge.1 (hr.symm ▸ m),fun hl => edge.2.1 (hl.symm ▸ m),edge.2.2⟩ same
  have miss := no_four (p := q) disk
  unfold Vertex.Covers Function.Surjective at miss
  push Not at miss
  obtain ⟨w,path,c,gone⟩ := miss
  refine ⟨_,path.trans (isolated m w c),fill_free
    (reopen (Finset.subset_insert y _) (Vertex.route_proper ok path)) c ?_⟩
  intro i out edge
  obtain ⟨j,rfl⟩ := f.covers edge
  by_cases zero : j = 0
  · subst j
    exact (out (Finset.mem_insert.mpr (.inl start))).elim
  obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero zero
  exact gone l


theorem Best.clear (b : Best G s p t q) (d : Triple.Atlas R) (hx : x ∈ t)
    (five : G.degree x = 5) (hy : y ∈ t) : ¬G.Adj x y := by
  intro xy
  obtain ⟨r,l,h⟩ := send d five xy hx b.ok
  rw [Finset.insert_eq_of_mem hy] at h
  exact b.stop ⟨x,hx,r,l,h⟩

theorem Best.forward (b : Best G s p (insert x u) q) (out : x ∉ u)
    (d : Triple.Atlas R) (five : G.degree x = 5) (e : G.Adj x y) (inside : y ∈ s) :
    y ∉ u ∧ ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p (insert y u) r := by
  have hy : y ∉ u := fun n => b.clear d (Finset.mem_insert_self _ _) five
    (Finset.mem_insert_of_mem n) e
  obtain ⟨w,l,a⟩ := send d five e (Finset.mem_insert_self _ _) b.ok
  rw [Finset.insert_comm,Finset.erase_insert (by simp [e.ne,out])] at a
  have inc : insert y u ⊆ s := Finset.insert_subset inside ((Finset.subset_insert _ _).trans b.sub)
  exact ⟨hy,w,reopen_route b.sub b.ok l,inc,b.keep l,a,fun v mv z vz ok => by
    rw [Finset.card_insert_of_notMem hy,← Finset.card_insert_of_notMem out]
    exact b.least _ mv z vz ok⟩

theorem Best.separate_at_minimum (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ i ∈ t, G.degree i = 5) :
    ∀ x ∈ t, ∀ y ∈ t, ¬G.Adj x y :=
  fun _ m _ n => b.clear d m (five _ m) n

theorem Best.sparse (b : Best G s p t q) (d : Triple.Atlas R)
    (five : ∀ i ∈ t, G.degree i = 5) (h : W) :
    2 * holesAt G t h + 3 ≤ G.degree h :=
  (b.rebase (Finset.Subset.refl _) b.sub).limit d five (b.separate_at_minimum d five) h

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
