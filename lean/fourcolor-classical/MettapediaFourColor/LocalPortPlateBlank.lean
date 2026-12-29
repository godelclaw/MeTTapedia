import MettapediaFourColor.LocalPortPlateCooperate

/-!
# All pentagonal contacts with unrestricted disks share one transfer law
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
open Pentads Pentads.Curvature
open Pentads.Curvature.Fringe (arena Reached tax Windows)
open Height.Flood (Fives)

def Blank (P : Plate) :=
  ∃ exit : List (Pick P.k), P.Covers exit ∧ ∀ w, Proper w → Reaches (Pick.Fills exit) w

variable [Fintype W]

omit [Fintype W] in
/-- Every rim site touches an interior cell. This uses the order of
the actual boundary, including the case of repeated labels. -/
theorem Disk.rim (d : P.Disk R z) (i : P.Site) : ∃ c, G.Adj (z (P.rim i)) (z (P.base c)) := by
  obtain ⟨c,u,_,e⟩ := d.room.order i
  rcases d.readout with h|⟨h,_⟩ <;> exact ⟨c,(h.adj ⟨_,e⟩).symm⟩

theorem Disk.absorbs (d : P.Disk R z) (geo : WheelGeometricDomain.Data R)
    (free : P.Blank) (low : ∀ i, z (P.rim i) ∈ s → G.degree (z (P.rim i)) = 5) :
    P.Absorbs R z s := by
  obtain ⟨l,c,f⟩ := free
  let a := Finset.univ.filter (P.support z)
  have atCell (i) : z (P.base i) ∈ a :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,rfl⟩
  have none (i) : z (P.rim i) ∉ a := by
    intro m
    have supp := (Finset.mem_filter.mp m).2
    rcases d.readout with h|⟨h,_⟩
    · exact h.outside geo d.room i supp
    exact h.outside (reflect_geo geo) d.room i supp
  obtain ⟨j,_⟩ := d.room.order 0
  refine ⟨d,j,[],l,a,by simp [Reads],c,(fun w h _ => f w h),
    (fun _ m => (Finset.mem_filter.mp m).2),⟨none,by simp⟩,?_⟩
  intro i m
  rcases Plate.split i with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact (Reached.start (atCell u)).mem
  obtain ⟨v,e⟩ := d.rim u
  exact (Reached.five (low u m) e (.start (atCell v))).mem

def contact (R : Data G) (x : W) :=
  ∃ (P : Plate) (z : P.Label → W), P.Blank ∧ P.Disk R z ∧ ∃ i, z i = x

def contacts (R : Data G) := (Fives G).filter (contact R)

theorem covered (geo : WheelGeometricDomain.Data R) :
    ∀ x ∈ contacts R, Served R (contacts R) x := by
  intro x m
  obtain ⟨_,P,z,blank,b,i,h⟩ := Finset.mem_filter.mp m
  exact ⟨P,z,b.absorbs geo blank fun _ n =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp n).1).2,i,h⟩

theorem overlap (d : Triple.Atlas R) (cuts : SevenCuts R) (stars : StarCuts d.geo)
    (window : WindowsFor R) (w : Windows R) (c : G.Preconnected) (balance : Euler G)
    (few : (tax G (arena R (contacts R))).card < 12) : ∃ q, Vertex.Proper G q :=
  serve d cuts stars window w c balance (covered d.geo) few

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
