import MettapediaFourColor.LocalPortRollingFault

/-!
# Reading a geometric edge count by a boundary sum
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {H G : SimpleGraph W} {p q : W → Ink} {P : (W → Ink) → Prop}
  {k d : ℕ} [NeZero k] {z : Fin k → W} {f : Fin d → W}
  {E : Patch k d} {c : Fin d → Ink} {i : Fin d} {t : Site k d}

def Patch.tickets (E : Patch k d) (i : Fin d) (t : Site k d) (w : Word k) : ℤ :=
  ∑ c, if E.miss i t w c then 1 else 0

def Patch.load (E : Patch k d) (m : Census k) (i : Fin d) (t : Site k d) : ℤ :=
  ∑ w, (m w : ℤ) * E.tickets i t w

variable [Fintype W] [DecidableEq W]

namespace Real
variable (R : Real E H G z f)
include R

omit [NeZero k] in
theorem count_slice (P : (W → Ink) → Prop) (i : Fin d) (y : W) :
    (∑ p ∈ slice H P, if Defect G (f i) y p then (1:ℤ) else 0) =
    Moment.count P G (f i) y := by
  rw [← Finset.sum_filter, Moment.count, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨?_,h.2⟩,h.1⟩⟩
  intro a b e same
  rcases h.1.2 (R.smaller e) same with h|h
  · exact R.free e i h.1.symm
  exact R.free e.symm i h.2.symm

theorem read_count (st : Stable H P) (name : Named E z f i t) :
    E.load (population ⟨H,z⟩ P) i t =
    4^d * Moment.count P G (f i) (paste z f t) := by
  have eq := R.swap_sum st (fun p => if Defect G (f i) (paste z f t) p then (1:ℤ) else 0)
  rw [R.count_slice] at eq
  rw [Patch.load, sum_population]
  refine Eq.trans ?_ eq
  refine Finset.sum_congr rfl fun p hp => ?_
  have ok := (Finset.mem_filter.mp hp).2.1
  unfold Patch.tickets
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [R.miss_iff name ok]

end Real

end
end FourColor.Augment.Local.Port.Dual.Rolling
