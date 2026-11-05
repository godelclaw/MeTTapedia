import MettapediaFourColor.HexagonTriangleFilling
import MettapediaFourColor.PolygonHoleBatchWitness

/-!
# Uniform joint central-triangle fillings

At any independent family of degree-six centres, the same ear-and-fan
operation changes each retained vertex's parity once per neighbouring
centre. This statement concerns actual joint native outputs, including
shared boundary vertices. A separate geometric condition must supply
cancellation of the resulting neighbourhood sum.
-/

namespace FourColor.HexagonTriangleBatch
open Mettapedia.GraphTheory.FourColor EulerianSphere TriangularFlip
open GoertzelV24FaceDualConnectedness PolygonHoleBatch
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem.{u, v, w} V E} {geometry : Geometry R}

/-- Transport changes the named hub, not the actual geometric program. -/
theorem contribution_cast {a b : V} (same : a = b) (p : PolygonHole.Program R geometry a)
    (x : V) : (same ▸ p).contribution x = p.contribution x := by
  cases same
  rfl

/-- Every independent hexagonal family admits one uniform joint filling law. -/
theorem program_exists (R : RotationSystem.{u, v, w} V E) (geometry : Geometry R)
    {n : ℕ} (hubs : Fin n → V) (admitted : Admissible R hubs)
    (hexagonal : ∀ i, degree R (hubs i) = 6) :
    ∃ p : PolygonHoleBatch.Program R geometry hubs, ∀ x ∈ Kept hubs, ∀ i,
      p.output.contribution i x = if (rotationPrimalGraph R).Adj (hubs i) x then 1 else 0 := by
  induction n generalizing V E with
  | zero => exact ⟨.nil R geometry hubs,fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    have positive : 0 < (R.dartsAt (hubs 0)).card := by
      change 0 < degree R (hubs 0)
      rw [hexagonal]
      decide
    obtain ⟨d,hd⟩ := Finset.card_pos.mp positive
    have atHub : R.vertOf d = hubs 0 := (Finset.mem_filter.mp hd).2
    have six : degree R (R.vertOf d) = 6 := by rw [atHub]; exact hexagonal 0
    have simple : SimpleAt R (R.vertOf d) := by rw [atHub]; exact admitted.simple 0
    let base := HexagonTriangleFilling.program R d geometry six simple
    let first : PolygonHole.Program R geometry (hubs 0) := atHub ▸ base
    have firstContribution (x : V) (kept : x ≠ hubs 0) : first.contribution x =
        if (rotationPrimalGraph R).Adj (hubs 0) x then 1 else 0 := by
      rw [contribution_cast atHub base x]
      have k : x ≠ R.vertOf d := by simpa only [atHub] using kept
      have h := HexagonTriangleFilling.contribution_indicator R d geometry six simple x k
      simpa only [atHub] using h
    have remainingSix (i : Fin n) : degree first.fill (remaining first admitted.injective i) = 6 := by
      rw [first.fill_outside_degree _ (admitted.independent 0 i.succ)]
      exact hexagonal i.succ
    obtain ⟨next,spec⟩ := ih first.fill first.fill_spherical
      (remaining first admitted.injective) (remaining_admissible admitted first) remainingSix
    refine ⟨.cons admitted first next,?_⟩
    intro x kept i
    refine Fin.cases ?_ (fun j => ?_) i
    · change first.contribution x = _
      exact firstContribution x (kept 0)
    · change (if h : x ≠ hubs 0 then next.output.contribution j
          ⟨x,by change x ≠ first.result.vertOf first.root; rwa [first.root_hub]⟩ else 0) = _
      rw [dite_eq_left (kept 0)]
      have h := spec (keptTail first admitted.injective ⟨x,kept⟩).val
        (keptTail first admitted.injective ⟨x,kept⟩).property j
      have edges := first.fill_outside_adjacent (remaining first admitted.injective j)
        (keptTail first admitted.injective ⟨x,kept⟩).val (admitted.independent 0 j.succ)
      exact h.trans (congrArg (fun P : Prop => if P then 1 else 0) (propext edges))

/-- The only additional hypothesis is an explicit joint degree equation on
original vertices. The output, sphere and shared reconstruction are derived. -/
theorem four_colourable (R : RotationSystem.{u, v, w} V E) (geometry : Geometry R)
    {n : ℕ} (hubs : Fin n → V) (admitted : Admissible R hubs)
    (hexagonal : ∀ i, degree R (hubs i) = 6)
    (cancel : ∀ x ∈ Kept hubs,
      (degree R x + ∑ i : Fin n, if (rotationPrimalGraph R).Adj (hubs i) x then 1 else 0) % 2 = 0) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨p,spec⟩ := program_exists R geometry hubs admitted hexagonal
  apply p.output.four_colourable admitted
  intro x kept
  have sums : (∑ i : Fin n, p.output.contribution i x) =
      ∑ i : Fin n, if (rotationPrimalGraph R).Adj (hubs i) x then 1 else 0 :=
    Finset.sum_congr rfl (fun i _ => spec x kept i)
  rw [sums]
  exact cancel x kept

end
end FourColor.HexagonTriangleBatch
