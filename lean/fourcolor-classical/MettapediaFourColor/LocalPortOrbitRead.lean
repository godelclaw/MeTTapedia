import MettapediaFourColor.LocalPortOrbitPrice
import MettapediaFourColor.LocalPortRollingLedger

/-!
# Transport orbit inequalities to a partially restored patch

The exterior need not be uniquely colourable. Fix one class and
count all assignments above each word in that class. Factoring out
the colour at the first port changes none of the rooted masks.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

namespace Pricing
open PlanarCuts.Measure

variable {W : Type} {H G : SimpleGraph W} {p q : W → Ink} {P : (W → Ink) → Prop}
  {k d : ℕ} [NeZero k] {z : Fin k → W} {f : Fin d → W} {a : Ink}
  {X : Set (Word k)} {w : Word k} {m : Fin k → Fin k} {t : Mask k}
  {cost : Word k → ℤ} {A : Window W k} {E : Patch k d}

theorem relative_diagram (nz : a ≠ 0) (e : Diagram w a m) :
    Diagram (relative w) a m := by
  refine ⟨e.inv, ?_, ?_, e.nested⟩
  · intro i
    rw [e.moved]
    simp only [Turn, relative, ne_eq, shifted nz]
  · intro i mv eq
    exact e.reversed i mv ((shifted nz _ _ _).mp eq)

theorem relative_paint (w : Word k) (a : Ink) (orig : t 0 = 0) :
    relative (paint w a t) = paint (relative w) a t := by
  funext i
  simp only [relative, paint, orig, ite_true]
  split <;> first | rfl | exact add_right_comm _ _ _

def original (law : OrbitPrice X cost) :
    OrbitPrice (relative ⁻¹' X) (cost ∘ relative) where
  price a := law.price a ∘ relative
  budget w mem := law.budget _ mem
  orbit := by
    intro w mem a nz m h
    have e (u) (hu : u ∈ choices m) := relative_paint w a (Finset.mem_filter.mp hu).2.1
    have adm : PlanarCuts.Measure.live X (relative w) a m :=
      ⟨relative_diagram nz h.1, fun u hu => (e u hu) ▸
        (show relative (paint w a u) ∈ X from h.2 u hu)⟩
    refine le_of_le_of_eq (law.orbit _ mem a nz m adm) ?_
    exact Finset.sum_congr rfl fun u hu => congrArg (law.price a) (e u hu).symm

variable [Fintype W] [DecidableEq W]

def measure (disk : PlanarCuts A.graph A.rim) (st : Stable A.graph P) : Measure k where
  mass := visits A.graph P A.rim
  part := fun a w m => (bucket A.graph P a A.rim w m).card
  proper := by
    intro u h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp h
    obtain ⟨good, rfl⟩ := Finset.mem_filter.mp hx
    exact fun i => (Finset.mem_filter.mp good).2.1 (disk.rim i)
  supports := fun h => supported h
  total := disk.partition _
  equal := fun nz yes => disk.balanced st nz yes

theorem on_window (law : OrbitPrice X cost) (disk : PlanarCuts A.graph A.rim)
    (st : Stable A.graph P) (sub : visible A P ⊆ X) :
    0 ≤ ∑ w, (population A P w : ℤ) * cost w := by
  have inside : (measure disk st).Inside (relative ⁻¹' X) := by
    intro u h
    obtain ⟨p,hp⟩ := Finset.card_pos.mp h
    obtain ⟨hs,rfl⟩ := Finset.mem_filter.mp hp
    obtain ⟨ok,yes⟩ := (Finset.mem_filter.mp hs).2
    exact sub ⟨_,⟨p,ok,yes,rfl⟩,rfl⟩
  rw [sum_population]
  refine le_of_le_of_eq ((original law).nonneg inside) ?_
  unfold Window.total
  rw [← Finset.sum_fiberwise (slice A.graph P) (fun p => p ∘ A.rim)]
  refine Finset.sum_congr rfl fun u _ => ?_
  change (visits A.graph P A.rim u : ℤ) * cost (relative u) = _
  rw [visits, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← (Finset.mem_filter.mp hp).2]
  rfl

end Pricing

end
end FourColor.Augment.Local.Port.Dual.Rolling
