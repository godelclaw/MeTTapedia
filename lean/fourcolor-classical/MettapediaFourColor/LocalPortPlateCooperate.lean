import MettapediaFourColor.LocalPortPlateProgram

/-!
# Discharging vacancies in overlapping disks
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

open FourColor.Augment.Local.Port.Dual.Moment
open Pentads
open Pentads.Curvature
open Pentads.Curvature.Fringe (arena Reached tax Windows)
variable {a : Finset W} {x : W}

omit [G.LocallyFinite] in
theorem Available.union (m : P.Available z a entry) (free : ∀ i, z i ∉ t) [DecidableEq W] :
    P.Available z (a ∪ t) entry :=
  ⟨fun _ e => (Finset.mem_union.mp e).elim (m.1 _) (free _),
    fun b hb c mc e => (Finset.mem_union.mp e).elim (m.2 b hb c mc) (free _)⟩

variable [Fintype W]

theorem grow_arena (R : Data G) (sub : s ⊆ t) :
    arena R s ⊆ arena R t := by
  intro i m
  rw [Fringe.in_arena] at m ⊢
  induction m with
  | start h => exact .start (sub h)
  | five d e _ ih => exact .five d e ih
  | six d e b n _ _ i j => exact .six d e b n i j
  | seven h l _ _ _ i j k => exact .seven h l i j k
  | petal f d e _ ih => exact .petal f d e ih

/-- A disk specifies the interior positions which it can leave blank
on entry. Every target touching this disk must be drawn to these
positions. This is a geometric condition on the whole target set. -/
structure Absorbs (P : Plate) (R : Data G) (z : P.Label → W) (s : Finset W) : Prop where
  disk : P.Disk R z
  accepts : ∃ (j : P.Cell) (entry exit : List (Pick P.k)) (a : Finset W),
    P.Reads j entry ∧ P.Covers exit ∧
    (∀ w, Proper w → Pick.Fills entry w → Reaches (Pick.Fills exit) w) ∧
    (∀ v ∈ a, P.support z v) ∧ P.Available z a entry ∧
    ∀ i, z i ∈ s → z i ∈ arena R a

def Served (R : Data G) (s : Finset W) (x : W) :=
  ∃ (P : Plate) (z : P.Label → W), P.Absorbs R z s ∧ ∃ i, z i = x

/-- A geometric step at any chosen vacancy. The first move transports
all interfering vacancies together. The disk then removes every target
in its footprint. No separation or order on the supplied disks is needed. -/
theorem Served.step (off : Served R s x) (incl : t ⊆ s) (m : x ∈ t) :
    ∃ b, b ⊂ t ∧ ∃ u, Move R u t ∧ Move R b u := by
  classical
  obtain ⟨P,z,d,i,rfl⟩ := off
  obtain ⟨j,l,f,a,read,cover,solve,inner,avail,reach⟩ := d.accepts
  let b := t.filter (fun y => ¬∃ i, z i = y)
  have miss (i) : z i ∉ b := fun h => (Finset.mem_filter.mp h).2 ⟨i,rfl⟩
  have lt : b ⊂ t := ⟨Finset.filter_subset _ _,fun h => miss i (h m)⟩
  have leaves : P.Leaves z (a ∪ b) b := by
    refine fun y => ⟨fun h => ⟨Finset.mem_union_right _ h,?_⟩,?_⟩
    · rintro ⟨c,rfl⟩
      exact miss _ h
    rintro ⟨e,n⟩
    exact (Finset.mem_union.mp e).resolve_left fun k => n (inner y k)
  refine ⟨b,lt,a ∪ b,.gather ?_,.disk d.disk
    ⟨leaves,j,l,f,read,cover,solve,avail.union miss⟩⟩
  intro y my
  by_cases k : ∃ i, z i = y
  · obtain ⟨v,rfl⟩ := k
    exact grow_arena R Finset.subset_union_left (reach v (incl my))
  exact (Reached.start (Finset.mem_union_right a (show y ∈ b from
    Finset.mem_filter.mpr ⟨my,k⟩))).mem

variable (d : Triple.Atlas R) (cuts : SevenCuts R) (stars : StarCuts d.geo)
  (window : WindowsFor R)
include d cuts stars window

theorem finish (offer : ∀ x ∈ s, Served R s x) (sub : t ⊆ s)
    (ok : Vertex.Proper (erase G (· ∈ t)) p) : ∃ q, Vertex.Proper G q := by
  induction t using Finset.strongInductionOn generalizing p with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl|⟨x,m⟩
    · exact ⟨p,fun _ _ e => ok ⟨by simp,by simp,e⟩⟩
    obtain ⟨b,lt,u,g,h⟩ := (offer x (sub m)).step sub m
    obtain ⟨q,f⟩ := g.lift d cuts stars window ok
    obtain ⟨r,k⟩ := h.lift d cuts stars window f
    exact ih b lt (lt.1.trans sub) k

theorem serve (w : Windows R) (c : G.Preconnected) (balance : Euler G)
    (offer : ∀ x ∈ s, Served R s x) (enough : (tax G (arena R s)).card < 12) :
    ∃ q, Vertex.Proper G q := by
  obtain ⟨p,ok⟩ := Fringe.target d cuts stars w c balance enough
  exact finish d cuts stars window offer (Finset.Subset.refl _) ok

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
