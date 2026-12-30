import MettapediaFourColor.LocalPortRollingSelect
import MettapediaFourColor.LocalPortTollGrow
import MettapediaFourColor.LocalPortTollDisk
import MettapediaFourColor.LocalPortReverse

/-!
# From a rotation chart to the patch and its actual open disk
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : Plate} {z : P.Label → W}

def code (P : Plate) : Rolling.Site P.k P.n → P.Label := paste P.rim P.base

theorem code_onto (P : Plate) : Function.Surjective (code P) := by
  intro i
  induction i using Fin.addCases with
  | left c => exact ⟨.inr c, rfl⟩
  | right j => exact ⟨.inl j, rfl⟩

def layout (P : Plate) : Patch P.k P.n where
  edge i l := (∃ c, i = .inr c ∧ P.AtCell c (code P l)) ∨
    (∃ c, l = .inr c ∧ P.AtCell c (code P i))

omit [Finite W] in
theorem eval_code (z : P.Label → W) (i : Rolling.Site P.k P.n) :
    z (code P i) = paste (z ∘ P.rim) (z ∘ P.base) i := by
  cases i <;> rfl

theorem chart_real (geo : WheelGeometricDomain.Data R) (h : P.Chart R z)
    (room : P.Boundary) :
    Real (layout P) (P.chartGraph G z) G (z ∘ P.rim) (z ∘ P.base) := by
  refine ⟨h.centres geo room, fun i l e => h.outside geo room l ⟨i, e⟩,
    fun _ _ e i t => e.1 ⟨i, t⟩, ?_⟩
  intro x y
  constructor
  · intro a
    by_cases b : P.support z x
    · obtain ⟨c, rfl⟩ := b
      obtain ⟨i, rfl⟩ := h.cover geo a
      obtain ⟨l, e⟩ := code_onto P (P.tip c i)
      exact .inr ⟨.inr c, l, .inl ⟨c, rfl, i, e.symm⟩, rfl,
        (eval_code z l).symm.trans (congrArg z e)⟩
    by_cases t : P.support z y
    · obtain ⟨c, rfl⟩ := t
      obtain ⟨i, rfl⟩ := h.cover geo a.symm
      obtain ⟨l, e⟩ := code_onto P (P.tip c i)
      exact .inr ⟨l, .inr c, .inr ⟨c, rfl, i, e.symm⟩,
        (eval_code z l).symm.trans (congrArg z e), rfl⟩
    exact .inl ⟨b, t, a⟩
  rintro (a | ⟨i, j, e, rfl, rfl⟩)
  · exact a.2.2
  rw [← eval_code, ← eval_code]
  rcases e with ⟨c, rfl, p⟩ | ⟨c, rfl, p⟩
  · exact h.adj p
  exact (h.adj p).symm

def Plane (R : Data G) : Prop :=
  ∀ {P : Plate} {z : P.Label → W}, P.Chart R z → P.Boundary → P.Joined →
    PlanarCuts (P.chartGraph G z) (z ∘ P.rim)

def openWindow (G : SimpleGraph W) (z : P.Label → W) : Window W P.k :=
  ⟨P.chartGraph G z, z ∘ P.rim⟩

structure Ready (P : Plate) : Prop where
  room : P.Boundary
  joined : P.Joined
  opposite : P.back.Boundary
  across : P.back.Joined
  flip : P.mirrors

structure Drawn (G : SimpleGraph W) (z : P.Label → W) : Prop where
  real : Real (layout P) (P.chartGraph G z) G (z ∘ P.rim) (z ∘ P.base)
  planar : PlanarCuts (P.chartGraph G z) (z ∘ P.rim)

theorem Ready.draw (r : Ready P) (geo : WheelGeometricDomain.Data R)
    (plane : Plane R) (h : P.Chart R z ∨ P.Chart (reflect R) z) : Drawn G z := by
  rcases h with h | h
  · exact ⟨chart_real geo h r.room, plane h r.room r.joined⟩
  refine ⟨chart_real (reflect_geo geo) h r.room, ?_⟩
  have b := plane (h.backwards r.flip) r.opposite r.across
  rw [back_graph] at b
  have eq : (fun i : P.Site => z (P.swap (P.rim (-i)))) = z ∘ P.rim := by
    funext i
    rw [swap_rim, neg_neg]
    rfl
  rw [← eq]
  exact b.reverse

theorem full_rows {s rest : List P.Cell} (geo : WheelGeometricDomain.Data R)
    (a : P.Outline R s z) (cover : P.grows s rest = true) :
    ∃ w, P.Chart R w ∧ w ∘ P.base = z ∘ P.base := by
  induction rest generalizing s z with
  | nil =>
    simp only [grows, List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies] at cover
    exact ⟨z, ⟨a.size, fun c => a.turn c (cover c)⟩, rfl⟩
  | cons c rest ih =>
    simp only [grows, Bool.and_eq_true, decide_eq_true_eq] at cover
    obtain ⟨w, b, keep⟩ := a.extend geo cover.1
    obtain ⟨t, h, e⟩ := ih b cover.2
    exact ⟨t, h, e.trans (funext fun i => keep _ (.inl ⟨i, rfl⟩))⟩

end
end FourColor.Augment.Local.Port.Dual.Rolling
