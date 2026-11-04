import MettapediaFourColor.FanHoleParity
import MettapediaFourColor.IndependentThreeColourExtension
import MettapediaFourColor.EulerianColouring

/-!
# Whole-colouring reconstruction after a native fan filling

Every complete three-colouring of the actual filled sphere restricts to
all retained original vertices. A fourth colour restores the hub. The
parity consumer derives its smaller three-colouring from the geometric
Eulerian theorem, with no classical configuration certificate.
-/

namespace FourColor.FanHoleStar

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : ℕ} [NeZero n]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
  (boundary : Function.Injective (neighbour (n := n) R d))

/-- Added fan diagonals are forgotten; every original retained edge remains. -/
def retainedColouring
    (C : (rotationPrimalGraph (filled R d geometry arity allowed boundary)).Coloring (Fin 3)) :
    ((rotationPrimalGraph R).induce (({R.vertOf d} : Set V)ᶜ)).Coloring (Fin 3) := by
  refine .mk (fun v => C (vertexLabel (n := n) R d v.val)) ?_
  intro u v adjacent
  exact C.valid (edge_preserved_away R d geometry arity allowed boundary
    (show u.val ≠ R.vertOf d from u.property) (show v.val ≠ R.vertOf d from v.property) adjacent)

/-- Reconstruct from any complete smaller three-colouring, with shared values. -/
def reconstruct
    (C : (rotationPrimalGraph (filled R d geometry arity allowed boundary)).Coloring (Fin 3)) :
    (rotationPrimalGraph R).Coloring (Fin 4) :=
  IndependentThreeColourExtension.reconstruct (rotationPrimalGraph R) {R.vertOf d}
    (by intro u hu v hv; simp only [Set.mem_singleton_iff] at hu hv; subst u; subst v; simp)
    (retainedColouring R d geometry arity allowed boundary C)

theorem reconstruct_kept
    (C : (rotationPrimalGraph (filled R d geometry arity allowed boundary)).Coloring (Fin 3))
    (v : FillVertex R d) :
    reconstruct R d geometry arity allowed boundary C v.val = (C v).castSucc := by
  have same : vertexLabel (n := n) R d v.val = v := Subtype.ext (label_retained R d v)
  have kept := IndependentThreeColourExtension.value_kept (rotationPrimalGraph R) {R.vertOf d}
    (retainedColouring R d geometry arity allowed boundary C)
    (⟨v.val,by simpa using v.property⟩ : ↥(({R.vertOf d} : Set V)ᶜ))
  change _ = (C (vertexLabel (n := n) R d v.val)).castSucc at kept
  simpa only [same,reconstruct,IndependentThreeColourExtension.reconstruct,
    SimpleGraph.Coloring.mk,RelHom.coeFn_mk] using kept

theorem reconstruct_hub
    (C : (rotationPrimalGraph (filled R d geometry arity allowed boundary)).Coloring (Fin 3)) :
    reconstruct R d geometry arity allowed boundary C (R.vertOf d) = 3 :=
  IndependentThreeColourExtension.value_removed _ _ _ (by simp)

include geometry arity allowed boundary in
/-- A geometric parity condition suffices; no successful colouring is a premise. -/
theorem four_colourable_of_parity
    (cancel : ∀ v : FillVertex R d,
      (degree R v.val + parityContribution (n := n) R d v.val) % 2 = 0) :
    (rotationPrimalGraph R).Colorable 4 := by
  have even : EvenDegrees (filled R d geometry arity allowed boundary) := by
    intro v
    apply Nat.even_iff.mpr
    rw [degree_parity R d geometry arity allowed boundary v,cancel v]
  obtain ⟨C⟩ := EulerianColouring.three_colourable
    (filled R d geometry arity allowed boundary)
    (sphere_filled R d geometry arity allowed boundary) even
  exact ⟨reconstruct R d geometry arity allowed boundary C⟩

end
end FourColor.FanHoleStar
