import MettapediaFourColor.LocalPortBarrierGather
import MettapediaFourColor.LocalPortBarrierSelect

/-!
# The boundary paths

With no tips reserved, take all six spokes and the central chord
if present. Otherwise use the rim edge between the two bases and
take the chord if present. The middle pair on the octagon instead
uses the two edges joining its bases to the ends of the chord.
The second vector gives distances to vertex zero on the retained path.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)

variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
variable {v : Fin 8 ↪ V}

private theorem draw {n : ℕ} {p : Fin 6 ↪ Fin n} {E : Fin n → Finset (Fin n)}
    {root : Fin n} {T : Finset (Fin 6)} (s : Fin n → Fin n) (r : Fin n → ℕ)
    (test : (∀ i, s (s i) = i) ∧ (∀ i, s i ≠ i → s i ∈ E i) ∧
      (∀ j, s j = j ↔ ∃ k ∉ T, p k = j) ∧
      (∀ i, i ≠ root → ∃ j, r j < r i ∧ j ∈ E i ∧ s i ≠ j)) :
    ∃ a b, Plan p E T a ∧ gathers E a root b :=
  ⟨s,r,⟨test.1,test.2.1,test.2.2.1⟩,test.2.2.2⟩

theorem plans6 (k : Fin 6) :
    ∃ s r, Plan index6 net6 (reserved k) s ∧ gathers net6 s 0 r := by
  fin_cases k
  · exact draw ![0,1,2,3,4,5] ![0,1,2,3,2,1] (by decide +kernel)
  · exact draw ![1,0,2,3,4,5] ![0,5,4,3,2,1] (by decide +kernel)
  · exact draw ![0,2,1,3,4,5] ![0,1,4,3,2,1] (by decide +kernel)
  · exact draw ![0,1,3,2,4,5] ![0,1,2,3,2,1] (by decide +kernel)
  · exact draw ![0,1,2,4,3,5] ![0,1,2,3,2,1] (by decide +kernel)
  · exact draw ![0,1,2,3,5,4] ![0,1,2,3,4,1] (by decide +kernel)

theorem plans8 (k : Fin 6) :
    ∃ s r, Plan index8 net8 (reserved k) s ∧ gathers net8 s 0 r := by
  fin_cases k
  · exact draw ![4,1,2,3,0,5,6,7] ![0,1,2,3,4,3,2,1] (by decide +kernel)
  · exact draw ![4,2,1,3,0,5,6,7] ![0,1,6,5,4,3,2,1] (by decide +kernel)
  · exact draw ![4,1,3,2,0,5,6,7] ![0,1,2,5,4,3,2,1] (by decide +kernel)
  · exact draw ![7,1,2,4,3,5,6,0] ![0,1,2,3,1,2,3,4] (by decide +kernel)
  · exact draw ![4,1,2,3,0,5,7,6] ![0,1,2,3,4,5,6,1] (by decide +kernel)
  · exact draw ![4,1,2,3,0,6,5,7] ![0,1,2,3,4,5,2,1] (by decide +kernel)

include sphere g in
theorem Hex.gather (internal : CubicDualInternallySixConnected K) (size : 20 ≤ Fintype.card V)
    (h : Hex K w) : ∃ M, Around K M w := by
  obtain ⟨_,f,q⟩ := h.select g sphere internal size
  exact f.collect q 0 plans6

include sphere g in
theorem Joined.gather (internal : CubicDualInternallySixConnected K)
    (size : 20 ≤ Fintype.card V) (none : NoSix D)
    (h : Joined K (around D) v) : ∃ M, Around K M v := by
  obtain ⟨_,f,q⟩ := h.select g sphere internal size none
  exact f.collect q 0 plans8

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
