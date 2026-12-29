import MettapediaFourColor.LocalPortPlateFrontier
import MettapediaFourColor.LocalPortPlateFour

/-!
# One disk forces an entire connected region of degree-five vertices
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
open Pentads.Curvature
open Fin.NatCast ExceptionalCoreCollision

variable [Fintype W]

theorem Stalled.reach_disk (a : Stalled R s)
    (h : P.Disk R z) (m : ∃ i, z i ∈ s) (low : ∀ c, G.degree (z (P.base c)) = 5)
    (c : P.Cell) : z (P.base c) ∈ s := by
  have adj {d : P.Cell} {i : P.Label} (k : P.AtCell d i) : G.Adj (z (P.base d)) (z i) := by
    rcases h.readout with u|⟨u,_⟩ <;> exact u.adj k
  have inside : ∃ b, z (P.base b) ∈ s := by
    obtain ⟨i,v⟩ := m
    rcases Plate.split i with ⟨b,rfl⟩|⟨j,rfl⟩
    · exact ⟨b,v⟩
    obtain ⟨b,i,_,e⟩ := h.room.order j
    exact ⟨b,a.five v (low _) (adj ⟨_,e⟩)⟩
  obtain ⟨b,v⟩ := inside
  induction h.joined b c with
  | refl => exact v
  | tail _ k ih => exact a.five ih (low _) (adj k).symm

/-- Two facial triangles on four fives, expressed purely by adjacency. -/
def Twins (G : SimpleGraph W) [G.LocallyFinite] (x : W) :=
  G.degree x = 5 ∧ ∃ y u v, G.Adj x y ∧ G.Adj x u ∧ G.Adj x v ∧
    G.Adj y u ∧ G.Adj y v ∧ u ≠ v ∧ G.degree y = 5 ∧ G.degree u = 5 ∧ G.degree v = 5

variable (geo : WheelGeometricDomain.Data R)
include geo

omit [Fintype W] in
theorem Four.pinned {x : W} [Finite W] (m : Twins G x) :
    ∃ z, frame.Chart R z ∧ z (frame.base (0 : Fin 4)) = x := by
  obtain ⟨dx,y,u,v,xy,xu,xv,yu,yv,ne,dy,du,dv⟩ := m
  obtain ⟨r,o,r0⟩ := RimAt.around geo dx xy
  have loc {i} (e : G.Adj x i) (f : G.Adj y i) : i = r 1 ∨ i = r 4 := by
    have r1 := o.order 0
    have r4 := o.order 4
    rw [zero_add,r0] at r1
    rw [show (4:Fin 5)+1 = 0 by decide,r0] at r4
    rcases geo.triangle_facial _ _ _ xy f e.symm with k|k
    · exact .inr (corner_right_unique k r4)
    exact .inl (corner_left_unique k r1)
  have fives : G.degree (r 1) = 5 ∧ G.degree (r 4) = 5 := by
    rcases loc xu yu with rfl|rfl <;> rcases loc xv yv with eq|eq <;> grind
  have d0 : G.degree (r 0) = 5 := by rw [r0]; exact dy
  let z : Fin 10 → W := ![x,r 0,r 1,r 4,r 2,r 3,x,x,x,x]
  have init : frame.Outline R ([0] : List (Fin 4)) z := by
    constructor
    · intro c
      change Fin 4 at c
      fin_cases c
      exacts [dx,d0,fives.1,fives.2]
    intro c e i
    simp only [List.mem_singleton] at e
    subst c
    change Fin 5 at i
    fin_cases i
    exacts [o.order 4,o.order 3,o.order 2,o.order 1,o.order 0]
  have ext {U : List frame.Cell} {z : frame.Label → W} (a : frame.Outline R U z)
      (rest : List frame.Cell) (cover : frame.grows U rest = true) :
      ∃ w, frame.Chart R w ∧ w (frame.base (0 : Fin 4)) = z (frame.base (0 : Fin 4)) := by
    induction rest generalizing U z with
    | nil =>
      simp only [grows,List.all_eq_true,List.mem_finRange,decide_eq_true_eq,true_implies] at cover
      exact ⟨z,⟨a.size,fun c => a.turn c (cover c)⟩,rfl⟩
    | cons c rest ih =>
      simp only [grows,Bool.and_eq_true,decide_eq_true_eq] at cover
      obtain ⟨w,b,g⟩ := a.extend geo cover.1
      obtain ⟨p,h,l⟩ := ih b cover.2
      exact ⟨p,h,l.trans (g _ (.inl ⟨_,rfl⟩))⟩
  exact ext init _ grow

theorem Stalled.twins {x : W} (a : Stalled R s) (m : Twins G x) : x ∈ s := by
  obtain ⟨z,h,b⟩ := Four.pinned geo m
  have d : Four.frame.Disk R z := ⟨Four.local_chart,Four.joined,.inl h⟩
  have k := a.meets geo d (j := (0 : Fin 4)) (entry := []) (by simp [Reads])
    Four.covers (fun w e _ => Four.works w e)
  rw [← b]
  exact a.reach_disk d k (fun i => (h.size i).trans
    ((by decide +kernel : ∀ j, Four.frame.count j = 5) i)) _

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
