import MettapediaFourColor.FanHoleSeparation
import MettapediaFourColor.FanHoleStencil

/-!
# Geometric fan sites and transport across independent fillings

A site records an actual root dart, its degree and its distinct ordered
neighbours. Transport preserves this geometric information and its exact
parity contribution; no colouring or successful reduction history is stored.
-/

namespace FourColor.FanHoleSite

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere
open FanHoleStar FanHoleStencil

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

structure Site where
  hexagon : Bool
  dart : R.D
  arity : degree R (R.vertOf dart) = size hexagon
  boundary : Function.Injective (neighbour (n := size hexagon) R dart)

variable {R}

def Site.hub (s : Site R) : V := R.vertOf s.dart

theorem Site.allowed (s : Site R) : size s.hexagon = 5 ∨ size s.hexagon = 6 := by
  rcases s with ⟨hex,d,arity,boundary⟩
  cases hex <;> simp [size]

abbrev Site.Vertex (s : Site R) := FillVertex R s.dart
abbrev Site.Edge (s : Site R) := FillEdge (n := size s.hexagon) R s.dart

abbrev Site.fill (s : Site R) (geometry : Geometry R) : RotationSystem s.Vertex s.Edge :=
  filled R s.dart geometry s.arity s.allowed s.boundary

theorem Site.sphere (s : Site R) (geometry : Geometry R) : Geometry (s.fill geometry) :=
  sphere_filled R s.dart geometry s.arity s.allowed s.boundary

def Site.contribution (s : Site R) (v : V) : ℕ :=
  parityContribution (n := size s.hexagon) R s.dart v

theorem Site.parity (s : Site R) (geometry : Geometry R) (v : s.Vertex) :
    degree (s.fill geometry) v % 2 = (degree R v.val + s.contribution v.val) % 2 :=
  FanHoleStar.degree_parity R s.dart geometry s.arity s.allowed s.boundary v

def Site.transport (s t : Site R) (geometry : Geometry R)
    (different : t.hub ≠ s.hub) (separate : ¬ (rotationPrimalGraph R).Adj s.hub t.hub) :
    Site (s.fill geometry) where
  hexagon := t.hexagon
  dart := unaffectedDart R s.dart geometry s.arity s.allowed ⟨t.hub,different⟩ separate t.dart rfl
  arity := by
    rw [unaffected_lift_source R s.dart geometry s.arity s.allowed s.boundary
      ⟨t.hub,different⟩ separate t.dart rfl,
      unaffected_degree R s.dart geometry s.arity s.allowed s.boundary ⟨t.hub,different⟩ separate]
    exact t.arity
  boundary := unaffected_boundary R s.dart geometry s.arity s.allowed s.boundary
    ⟨t.hub,different⟩ separate t.dart rfl t.boundary

theorem Site.transport_hub (s t : Site R) (geometry : Geometry R)
    (different : t.hub ≠ s.hub) (separate : ¬ (rotationPrimalGraph R).Adj s.hub t.hub) :
    (s.transport t geometry different separate).hub = (⟨t.hub,different⟩ : s.Vertex) :=
  unaffected_lift_source R s.dart geometry s.arity s.allowed s.boundary
    ⟨t.hub,different⟩ separate t.dart rfl

theorem Site.transport_contribution (s t : Site R) (geometry : Geometry R)
    (different : t.hub ≠ s.hub) (separate : ¬ (rotationPrimalGraph R).Adj s.hub t.hub)
    (v : s.Vertex) :
    (s.transport t geometry different separate).contribution v = t.contribution v.val := by
  unfold Site.contribution parityContribution
  have observed (i : Fin (size t.hexagon)) :
      (neighbour (s.fill geometry) (s.transport t geometry different separate).dart i).val =
        neighbour R t.dart i :=
    unaffected_neighbour R s.dart geometry s.arity s.allowed s.boundary
      ⟨t.hub,different⟩ separate t.dart rfl i
  simp only [← Subtype.val_inj,observed]
  rfl

theorem Site.transport_separated (s t u : Site R) (geometry : Geometry R)
    (td : t.hub ≠ s.hub) (ud : u.hub ≠ s.hub)
    (ts : ¬ (rotationPrimalGraph R).Adj s.hub t.hub)
    (us : ¬ (rotationPrimalGraph R).Adj s.hub u.hub)
    (tu : ¬ (rotationPrimalGraph R).Adj t.hub u.hub) :
    ¬ (rotationPrimalGraph (s.fill geometry)).Adj
      (s.transport t geometry td ts).hub (s.transport u geometry ud us).hub := by
  rw [Site.transport_hub,Site.transport_hub]
  exact fun h => tu (unaffected_edge_reflected R s.dart geometry s.arity s.allowed s.boundary
    ⟨t.hub,td⟩ ts ⟨u.hub,ud⟩ h)

end
end FourColor.FanHoleSite
