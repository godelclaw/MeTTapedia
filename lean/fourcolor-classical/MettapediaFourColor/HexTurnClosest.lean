import MettapediaFourColor.HexTurnShades

/-!
# A switch along the path preserves all but one shade requirement
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

theorem HalfField.shades (s : HalfField G r c) : ∃ p, Shading G r c p := s.2

def Closer (l r w : V → F2) :=
  (∀ x, Mark l w x → Mark l r x) ∧ ∃ x, Mark l r x ∧ l x = w x

def Nearest (G : SimpleGraph V) (l r : V → F2) :=
  HalfField G r 1 ∧ ∀ w, HalfField G w 1 → Closer l r w → False

/-- Minimize only among fields retaining all original agreements. -/
theorem nearest [Finite V] (l : V → F2) (good : HalfField G r 1) :
    ∃ w, Nearest G l w ∧ ∀ x, Mark l w x → Mark l r x := by
  classical
  let _ := Fintype.ofFinite V
  let bad (w : V → F2) := Finset.univ.filter (Mark l w)
  let A := Finset.univ.filter (fun w => HalfField G w 1 ∧ ∀ x, Mark l w x → Mark l r x)
  obtain ⟨w,m,opt⟩ := Finset.exists_min_image A (fun w => (bad w).card)
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,good,fun _ e => e⟩⟩
  have hw := (Finset.mem_filter.mp m).2
  refine ⟨w,⟨hw.1,?_⟩,hw.2⟩
  intro u a f
  have b : u ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,a,fun x d => hw.2 _ (f.1 x d)⟩
  apply (not_lt.mpr (opt u b))
  apply Finset.card_lt_card
  refine ⟨fun x d => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,f.1 _ (Finset.mem_filter.mp d).2⟩,?_⟩
  intro rev
  obtain ⟨x,dx,eq⟩ := f.2
  exact (Finset.mem_filter.mp (rev (Finset.mem_filter.mpr ⟨Finset.mem_univ _,dx⟩))).2 eq

section
variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R) (h : Web G l r)
include geo h

theorem Web.swap_stripe {S : V → Prop} (seg : SectionOf G l r x S) :
    AlternatingOn G l r (swapAlong l r S) := by
  intro u v du dv e
  by_cases a : S u
  · have b := seg.stays a e dv
    rw [seg.adjacent a e,seg.adjacent b e.symm]
    exact h.old_stripe geo du dv e
  have b : ¬S v := fun q => a (seg.stays q e.symm du)
  simpa only [swapAlong,ite_eq_right a,ite_eq_right b] using h.stripe geo du dv e

/-- A new comparison for the right side at a zero tip lets us
switch a whole component. Every other site in that component either leaves
the right side or inherits its comparison from a neighbour. -/
theorem Web.improve_along {S : V → Prop} (seg : SectionOf G l r x S)
    (middle : ∀ ⦃y⦄, Mark l r y → r y = 0 → ¬ Tip G l r y → CoverAt G l r 1 q y)
    (q1 : Shading G r 1 q) (hit : CoverAt G l r 1 q x) :
    ∃ w, HalfField G w 1 ∧ Closer l r w ∧ AlternatingOn G l r w := by
  let w := swapAlong l r S
  have old (y) (eq : l y = r y) : w y = r y := by simp [w,swapAlong,eq]
  have ok (y) (dy : Mark l r y) (a : w y = 1) : CoverAt G l r 1 q y := by
    by_cases inPath : S y
    · have ly : l y = 1 := by simpa only [w,swapAlong,ite_eq_left inPath] using a
      have ry : r y = 0 :=
        common_bit dy (fun v => one_ne_zero (ly.symm.trans v))
      by_cases endpt : Tip G l r y
      · rw [seg.unique inPath ry endpt]
        exact hit
      exact middle dy ry endpt
    exact q1.cover (by simpa only [w,swapAlong,ite_eq_right inPath] using a)
  obtain ⟨p,hp,_⟩ := fill_shades q1.outside old (h.swap_stripe geo seg) ok
  exact ⟨w,⟨seg.weak h.s h.t,p,hp⟩,⟨fun _ m => (mark_after m).1,x,seg.mark seg.start,
    by simp [w,swapAlong,seg.start]⟩,h.swap_stripe geo seg⟩

end

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R) (h : Wires G l r)
include geo h

theorem Wires.swap_stripe {S : V → Prop} (seg : SectionOf G l r x S) :
    AlternatingOn G l r (swapAlong l r S) :=
  h.web.swap_stripe geo seg

theorem Wires.improve_along (dx : Mark l r x) (is0 : r x = 0) (t : Tip G l r x)
    (q1 : Shading G r 1 q) (hit : CoverAt G l r 1 q x) :
    ∃ w, HalfField G w 1 ∧ Closer l r w ∧ AlternatingOn G l r w :=
  h.web.improve_along geo (h.path geo dx is0 t) (fun _ => h.right_middle geo q1) q1 hit

theorem Wires.improve (dx : Mark l r x) (is0 : r x = 0) (t : Tip G l r x)
    (q1 : Shading G r 1 q) (hit : CoverAt G l r 1 q x) :
    ∃ w, HalfField G w 1 ∧ Closer l r w := by
  obtain ⟨w,a,b,_⟩ := h.improve_along geo dx is0 t q1 hit
  exact ⟨w,a,b⟩

theorem Wires.forbid (best : Nearest G l r) (dx : Mark l r x) (is0 : r x = 0)
    (t : Tip G l r x) (q1 : Shading G r 1 q) : ¬ CoverAt G l r 1 q x := by
  intro hit
  obtain ⟨w,a,b⟩ := h.improve geo dx is0 t q1 hit
  exact best.2 w a b

end
end FourColor.HexTurn
