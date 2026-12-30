import MettapediaFourColor.LocalPortRollingAcross

/-!
# Verifying the entry and exit of a move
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

structure Frame (P : Plate) (b : ℕ) where
  leave : Fin 3 → P.Cell
  pick : Fin b → P.Cell
  output : Fin 9 → Rolling.Site P.k b

variable {b : ℕ}

namespace Frame

def join (f : Frame P b) : Join P.k 9 b := ⟨(layout P).take f.pick, f.output⟩

def side (f : Frame P b) : Side 9 := ⟨P.k, P.long, P.n, b, layout P, f.join⟩

def fields (f : Frame P b) := code P ∘ takeSite f.pick ∘ f.output

def Checks (f : Frame P b) : Prop :=
  (∀ i j, f.pick i = f.pick j → i = j) ∧
  (∀ i, (¬∃ r, f.leave r = i) ↔ ∃ l, f.pick l = i) ∧
  Aligned P f.leave f.fields

instance (f : Frame P b) : Decidable f.Checks := by
  unfold Checks
  infer_instance

abbrev At (R : Data G) (z : P.Label → W) :=
  P.Chart R z ∨ P.Chart (reflect R) z

theorem attached {f : Frame P b} (geo : WheelGeometricDomain.Data R)
    (test : f.Checks) (h : At R z) (d : Drawn G z) :
    f.join.restores (openWindow G z) (window G ((z ∘ P.base) ∘ f.leave)) := by
  refine ⟨_, d.real.take_range f.leave (pick := f.pick) (fun _ _ => test.1 _ _) test.2.1, ?_⟩
  have eq : paste (z ∘ P.rim) ((z ∘ P.base) ∘ f.pick) ∘ f.output = z ∘ f.fields := by
    funext i
    exact (take_paste _ _ _ _).symm.trans (eval_code z _).symm
  refine eq.trans ?_
  rcases h with h | h
  · exact aligned geo h test.2.2
  exact aligned (reflect_geo geo) h test.2.2

omit [Finite W] [G.LocallyFinite] in
theorem located {H : SimpleGraph W} (d : Drawn G z)
    (shared : H ≤ erase G (fun x => ∃ j, (z ∘ P.base) j = x)) :
    Located H G (layout P) (openWindow G z) := ⟨shared, d.planar, _, d.real⟩

end Frame

end
end FourColor.Augment.Local.Port.Dual.Rolling
