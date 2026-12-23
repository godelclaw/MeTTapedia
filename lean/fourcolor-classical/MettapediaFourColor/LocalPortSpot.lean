import MettapediaFourColor.LocalPortMoveGap

/-!
# An interval that singles out one rim position

When only one position of an interval belongs to its colour pair,
one whole component changes just that position on the rim.
No restriction is imposed on the rest of the component.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}


namespace Cycle

abbrev alone (w : Word k) (a : Ink) (i j r : Fin k) :=
  ∀ l, (between i j l ↔ between i j r) → w l = w r ∨ w l = w r + a → l = r

def spot (w : Word k) (a : Ink) (r : Fin k) : Word k :=
  fun l => if l = r then w l + a else w l

open PlanarCuts
omit [NeZero k] in
theorem spot_step {r : Fin k}
    (sep : Separates (disk D u) p a (outer D ∘ d) i j)
    (iso : alone (word D d p) a i j r) :
    word D d (Vertex.flip (disk D u) p a (outer D (d r))) = spot (word D d p) a r := by
  obtain ⟨b,hb,read⟩ := sep
  funext l
  have eq : (Vertex.chains (disk D u) p a).Reachable (outer D (d r)) (outer D (d l)) ↔ l = r := by
    refine ⟨fun h => iso l ?_ (Vertex.two_colours (p := p) h),?_⟩
    · rw [← read,← read,Function.comp_apply,Function.comp_apply,
        (show Flat (disk D u) p a b from hb).reach h]
    rintro rfl
    exact .refl _
  simp only [word,spot,Vertex.flip,eq]

theorem flip_bits {W : Type} {H : SimpleGraph W} {p : W → Ink} {r : W} (x : W) :
    bit a (p x) = bit a (Vertex.flip H p a r x) := by
  unfold Vertex.flip
  split
  · exact (show ∀ x y : Ink, bit x y = bit x (y+x) by decide +kernel) _ _
  rfl

end Cycle


end
end FourColor.Augment.Local.Port.Dual
