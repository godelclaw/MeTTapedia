import MettapediaFourColor.LocalPortPlateProgram

/-!
# The geometric conditions at a maximal sequence of repairs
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

open FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
open Fringe (arena Reached tax)
variable [Fintype W]

def Stalled (R : Data G) (s : Finset W) :=
  ∀ t, s ⊂ t → ¬ Move R s t

theorem maximal_program (R : Data G) :
    ∃ s, Program R s ∧ Stalled R s := by
  let choices := (Finset.univ : Finset W).powerset.filter (Program R)
  have rule (s) : s ∈ choices ↔ Program R s := by simp [choices]
  obtain ⟨s,m,h⟩ := choices.exists_max_image Finset.card ⟨∅,(rule _).mpr .empty⟩
  have p := (rule s).mp m
  exact ⟨s,p,fun t lt step => (Finset.card_lt_card lt).not_ge (h t
    ((rule t).mpr (.step p lt step)))⟩

theorem Stalled.fixed (a : Stalled R s) : arena R s ⊆ s := by
  have sub : s ⊆ arena R s := fun _ h => (Reached.start h).mem
  by_contra fail
  exact a _ ⟨sub,fail⟩ (.gather (Finset.Subset.refl _))

theorem Stalled.five (a : Stalled R s) {x y : W}
    (m : y ∈ s) (d : G.degree x = 5) (e : G.Adj x y) : x ∈ s :=
  a.fixed (Reached.five d e (.start m)).mem

theorem Stalled.together (a : Stalled R s) (k : Moment.Pentads.Curvature.Together G t)
    (deg : ∀ i ∈ t, G.degree i = 5) (p : ∃ i ∈ t, i ∈ s) : t ⊆ s :=
  k s p fun _ m i n e => a.five m (deg i n) e.symm

omit [Fintype W] in
theorem Available.missing (geo : WheelGeometricDomain.Data R) (h : P.Disk R z)
    (free : ∀ i, z i ∉ s) (read : P.Reads j entry) [DecidableEq W] [Finite W] :
    P.Available z (Insert.insert (z (P.base j)) s) entry := by
  have nz (i) : z (P.rim i) ≠ z (P.base j) := by
    intro eq
    rcases h.readout with f|⟨f,_⟩
    · exact f.outside geo h.room i ⟨j,eq.symm⟩
    exact f.outside (reflect_geo geo) h.room i ⟨j,eq.symm⟩
  have keep (c) (ne : c ≠ j) : z (P.base c) ≠ z (P.base j) := by
    rcases h.readout with f|⟨f,_⟩
    · exact (f.centres geo h.room).ne ne
    exact (f.centres (reflect_geo geo) h.room).ne ne
  refine ⟨fun i m => (Finset.mem_insert.mp m).elim (nz i) (free _),?_⟩
  intro b hb c mc
  suffices n : c ≠ j from fun u => (Finset.mem_insert.mp u).elim (keep c n) (free _)
  obtain ⟨d,hd,dj,before,_⟩ := read b hb
  rcases mc with f|f
  · exact (Fin.ext (hd.trans f) : d = c) ▸ dj
  obtain ⟨l,g,e,_⟩ := before _ f
  exact (Fin.ext g : l = c) ▸ e

/-- A disk disjoint from the current region always offers a new step,
even when the rule needs a colouring of the punctured interior. -/
theorem Stalled.meets (a : Stalled R s) (geo : WheelGeometricDomain.Data R)
    (h : P.Disk R z) (read : P.Reads j entry) (cover : P.Covers exit)
    (repair : ∀ w, Proper w → Pick.Fills entry w → Reaches (Pick.Fills exit) w) :
    ∃ i, z i ∈ s := by
  classical
  by_contra! free
  let x := z (P.base j)
  have no : x ∉ s := free _
  have lt : s ⊂ Insert.insert x s :=
    ⟨Finset.subset_insert _ _,fun f => no (f (Finset.mem_insert_self _ _))⟩
  refine a _ lt (.disk h ⟨?_,j,entry,exit,read,cover,repair,
    Available.missing geo h free read⟩)
  intro v
  constructor
  · exact fun m => ⟨Finset.mem_insert_of_mem m,fun ⟨c,e⟩ => free _ (e.symm ▸ m)⟩
  rintro ⟨k,n⟩
  exact (Finset.mem_insert.mp k).resolve_left fun e => n ⟨j,e.symm⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
