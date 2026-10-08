import Mettapedia.GraphTheory.FourColor.CycleCapGeometry
import Mettapedia.GraphTheory.FourColor.ZigzagTubePhaseReduction

/-!
# Two cycle caps closing a literal corridor

The caps have disjoint vertex carriers and opposite vertex rotations. Their
ports sew to the two complete corridor boundaries. Height changes the
actual internal graph; phase changes the ordered right attachment.
-/

namespace Mettapedia.GraphTheory.FourColor.CappedCorridor

open GoertzelV24OpenTangleComposition GoertzelV24CompositeSeamMultigraph
open SerialTangleSmallCutTransfer ZigzagRing
open GoertzelV24TwoEdgeCutMinimality

noncomputable section
attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false
variable (k : ℕ) [NeZero k]

abbrev CapVertex := Fin k ⊕ Fin k
abbrev CapInterior := CycleCap.Dart k ⊕ CycleCap.Dart k
abbrev CapBoundary := Fin k ⊕ Fin k
abbrev CapDart := CapInterior k ⊕ CapBoundary k

def capInteriorVert : CapInterior k → CapVertex k :=
  Sum.elim (Sum.inl ∘ CycleCap.interiorVert k) (Sum.inr ∘ CycleCap.interiorVert k)

def capRhoFun : CapDart k → CapDart k
  | .inl (.inl (i, false)) => .inl (.inl (i + 1, true))
  | .inl (.inl (i, true)) => .inr (.inl (i - 1))
  | .inr (.inl i) => .inl (.inl (i, false))
  | .inl (.inr (i, false)) => .inr (.inr i)
  | .inl (.inr (i, true)) => .inl (.inr (i - 1, false))
  | .inr (.inr i) => .inl (.inr (i + 1, true))

def capRhoInv : CapDart k → CapDart k
  | .inl (.inl (i, false)) => .inr (.inl i)
  | .inl (.inl (i, true)) => .inl (.inl (i - 1, false))
  | .inr (.inl i) => .inl (.inl (i + 1, true))
  | .inl (.inr (i, false)) => .inl (.inr (i + 1, true))
  | .inl (.inr (i, true)) => .inr (.inr (i - 1))
  | .inr (.inr i) => .inl (.inr (i, false))

def capRho : Equiv.Perm (CapDart k) where
  toFun := capRhoFun k
  invFun := capRhoInv k
  left_inv := by
    rintro ((⟨i, _ | _⟩ | ⟨i, _ | _⟩) | (i | i)) <;>
      simp [capRhoFun, capRhoInv]
  right_inv := by
    rintro ((⟨i, _ | _⟩ | ⟨i, _ | _⟩) | (i | i)) <;>
      simp [capRhoFun, capRhoInv]

/-- The left cap and oppositely oriented right cap, with all ports retained. -/
def caps (hk : 2 ≤ k) : OpenTangleData (CapVertex k) (CapInterior k) (CapBoundary k) where
  interiorVert := capInteriorVert k
  boundaryVert := id
  interiorAlpha := Equiv.sumCongr (CycleCap.interiorAlpha k) (CycleCap.interiorAlpha k)
  interiorAlpha_involutive := by
    rintro (d | d) <;> simp [CycleCap.interiorAlpha, CycleCap.flip_flip]
  interiorAlpha_fixfree := by
    rintro (⟨i, _ | _⟩ | ⟨i, _ | _⟩) <;> simp [CycleCap.interiorAlpha, CycleCap.flip]
  rho := capRho k
  vert_rho := by
    rintro ((⟨i, _ | _⟩ | ⟨i, _ | _⟩) | (i | i)) <;>
      simp [openTangleVertOf, capInteriorVert, capRho, capRhoFun, CycleCap.interiorVert]
  interior_no_self_loops := by
    rintro (d | d) <;> simpa [capInteriorVert, CycleCap.cap] using
      (CycleCap.cap k hk).interior_no_self_loops d
  outer := .inr (.inl 0)

abbrev map (hk : 2 ≤ k) (phase : Fin k) (n : ℕ) :=
  phaseClosed k (caps k hk) (Equiv.refl _) phase n

/-- The family contains genuinely different finite graphs at different heights. -/
theorem vertex_card (n : ℕ) :
    Fintype.card (CapVertex k ⊕ (tube k n).V) = 4 * k + 2 * k * n := by
  rw [Fintype.card_sum]
  simp only [CapVertex, ← Nat.card_eq_fintype_card,
    Nat.card_sum, Nat.card_fin, tube_vertex_card]
  ring

end
end Mettapedia.GraphTheory.FourColor.CappedCorridor
