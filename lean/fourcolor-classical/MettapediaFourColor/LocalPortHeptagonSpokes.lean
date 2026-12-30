import MettapediaFourColor.LocalPortHeptagonBound

/-!
# Keeping the exterior class across a heptagon
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Fin.NatCast
namespace Through

variable {W : Type} {H G : SimpleGraph W} {S : Finset (W → Ink)} {z : Fin 7 → W}

theorem heptagon (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z)) :
    openings S z 0 ≤ openings S z 2 + openings S z 3 + openings S z 4 + openings S z 5 := by
  have pos := Finset.sum_le_sum (s := S) (fun p hp => pointwise (p ∘ z) (rim p hp) (all p hp))
  rw [Finset.sum_add_distrib, sum_zero disk tests_valid cl,
    sum_zero disk reflected_valid cl, ← Finset.mul_sum] at pos
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at pos
  unfold openings
  omega

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
variable {R : Data G} {h : W} {P : (W → Ink) → Prop}

/-- Only the centre is removed for the local calculation.
P can also come from a common exterior with many isolated vertices. -/
theorem spokes [Fintype W] [DecidableEq W] [G.LocallyFinite] (r : RimAt R h z)
    (tri : Triangular R) (disk : Divides (erase G (· = h)) z)
    (st : Stable (erase G (· = h)) P) (no : ∀ p, P p → ¬Vertex.Proper G p) :
    count P G h (z 0) ≤ count P G h (z 2) + count P G h (z 3) +
      count P G h (z 4) + count P G h (z 5) := by
  classical
  have cl := st.closed
  have s := heptagon disk cl (fun p hp i => cl.good p hp ⟨(r.spoke i).symm.ne,
    (r.spoke _).symm.ne,r.edge tri i⟩)
    (fun p hp => r.full st no (Finset.mem_filter.mp hp).2.2 (cl.good p hp))
  simp only [r.opening_count st] at s
  omega

end Through
end
end FourColor.Augment.Local.Port.Dual.Moment
