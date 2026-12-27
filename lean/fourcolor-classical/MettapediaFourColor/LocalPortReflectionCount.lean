import MettapediaFourColor.LocalPortReflection
import MettapediaFourColor.LocalPortMomentStar

/-!
# Reflected readings from the six individual opening counts
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Reflection
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G H : SimpleGraph W} {R : Data G}
  {x : W} {z : Fin 6 → W} {S : Finset (W → Ink)}

def pairs (S : Finset (W → Ink)) (z : Fin 6 → W) : ℤ :=
  ∑ p ∈ S, hit (p ∘ z)

theorem identity (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z)) :
    42 * pairs S z + (openings S z 0 + openings S z 1 + openings S z 2 +
      openings S z 3 + openings S z 4 + openings S z 5) =
      7 * (openings S z 0 + openings S z 3) := by
  have h := sum_zero disk valid cl
  rw [Finset.sum_congr rfl (fun p hp => pointwise (rim p hp) (all p hp))] at h
  simp only [score,total,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at h
  unfold openings pairs
  omega

theorem witness (positive : 0 < pairs S z) :
    ∃ p ∈ S, p (z 1) = p (z 5) ∧ p (z 2) = p (z 4) := by
  by_contra! h
  have eq : pairs S z = 0 := Finset.sum_eq_zero fun p hp =>
    by
      apply ite_eq_right
      exact fun a => h p hp a.1 a.2
  exact positive.ne' eq

def totalSix (f : Fin 6 → ℤ) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

variable [Fintype W] [DecidableEq W] [G.LocallyFinite] {P : (W → Ink) → Prop}

/-- Count the actual punctured fields. The missing centre still has
a free label, giving the factor of four. -/
theorem six (r : RimAt R x z) (tri : Triangular R)
    (disk : Divides (erase G (· = x)) z)
    (st : Stable (erase G (· = x)) P) (no : ∀ p, P p → ¬Vertex.Proper G p) :
    42 * pairs (slice (erase G (· = x)) P) z +
      4 * totalSix (fun i => count P G x (z i)) =
      28 * (count P G x (z 0) + count P G x (z 3)) := by
  have cl := st.closed
  have s := identity disk cl (fun p hp i => cl.good p hp ⟨(r.spoke i).symm.ne,
    (r.spoke _).symm.ne,r.edge tri i⟩)
    (fun p hp => r.full st no (Finset.mem_filter.mp hp).2.2 (cl.good p hp))
  simp only [r.opening_count st] at s
  simp only [totalSix]
  omega

end Reflection

end
end FourColor.Augment.Local.Port.Dual.Moment
