import MettapediaFourColor.FanHoleBatchParity

/-!
# Exact endpoint transport by a chain of hexagonal holes

Each cell contains two independent fan fillings. Their common junction
cancels, as do the shared ports of consecutive cells. The theorem keeps
actual native sites and the whole joint output; no marginal colouring
choices or unproved geometric supply are used.
-/

namespace FourColor.HexagonalParityTransport

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere FanHoleSite FanHoleBatch
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [DecidableEq V]

def indicator (a v : V) : ℕ := if a = v then 1 else 0

def contribution {n : ℕ} (ports : Fin (n + 1) → V) (joints : Fin n → V)
    (i : Fin n) (b : Bool) (v : V) : ℕ :=
  indicator (ports (if b then i.succ else i.castSucc)) v + indicator (joints i) v

/-- Exact integer-free telescoping, valid even if ports or junctions repeat. -/
theorem balance {n : ℕ} (ports : Fin (n + 1) → V) (joints : Fin n → V) (v : V) :
    (∑ p : Fin n × Bool, contribution ports joints p.1 p.2 v) +
      indicator (ports 0) v + indicator (ports (Fin.last n)) v =
      2 * ((∑ i : Fin (n + 1), indicator (ports i) v) +
        ∑ i : Fin n, indicator (joints i) v) := by
  have front := Fin.sum_univ_castSucc (fun i => indicator (ports i) v)
  have back := Fin.sum_univ_succ (fun i => indicator (ports i) v)
  rw [Fintype.sum_prod_type]
  simp only [contribution,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,
    Finset.sum_add_distrib]
  omega

/-- Every internal flip cancels; only the two terminal ports remain. -/
theorem endpoint_parity {n : ℕ} (ports : Fin (n + 1) → V) (joints : Fin n → V) (v : V) :
    (∑ p : Fin n × Bool, contribution ports joints p.1 p.2 v) % 2 =
      (indicator (ports 0) v + indicator (ports (Fin.last n)) v) % 2 := by
  have exactBalance := balance ports joints v
  omega

variable {E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

def nextEndpoint (s : Site R) : V :=
  FanHoleStar.neighbour (n := FanHoleStencil.size s.hexagon) R s.dart 1

def previousEndpoint (s : Site R) : V :=
  FanHoleStar.neighbour (n := FanHoleStencil.size s.hexagon) R s.dart (-1)

/-- A geometric reading of the two endpoints of a native hexagonal site. -/
theorem site_contribution (s : Site R) (hex : s.hexagon = true) (v : V) :
    s.contribution v =
      indicator (nextEndpoint R s) v +
        indicator (previousEndpoint R s) v := by
  simp [Site.contribution,FanHoleStar.parityContribution,indicator,hex,
    nextEndpoint,previousEndpoint,FanHoleStencil.size]

variable {n : ℕ} (sites : Fin n × Bool → Site R)
  (ports : Fin (n + 1) → V) (joints : Fin n → V)

/-- The local endpoint readings suffice to compute the complete joint parity.
Independence is required separately for the native geometric construction. -/
theorem total_parity
    (hex : ∀ p, (sites p).hexagon = true)
    (left : ∀ i b, previousEndpoint R (sites (i,b)) =
      ports (if b then i.succ else i.castSucc))
    (right : ∀ i b, nextEndpoint R (sites (i,b)) = joints i)
    (v : V) :
    (∑ p : Fin n × Bool, (sites p).contribution v) % 2 =
      (indicator (ports 0) v + indicator (ports (Fin.last n)) v) % 2 := by
  have each (p : Fin n × Bool) :
      (sites p).contribution v = contribution ports joints p.1 p.2 v := by
    rw [site_contribution R _ (hex p),left,right]
    unfold contribution
    omega
  simp_rw [each]
  exact endpoint_parity ports joints v

/-- The same transport with the actual cyclic orientation reversed. -/
theorem total_parity_forward
    (hex : ∀ p, (sites p).hexagon = true)
    (forward : ∀ i b, nextEndpoint R (sites (i,b)) =
      ports (if b then i.succ else i.castSucc))
    (backward : ∀ i b, previousEndpoint R (sites (i,b)) = joints i)
    (v : V) :
    (∑ p : Fin n × Bool, (sites p).contribution v) % 2 =
      (indicator (ports 0) v + indicator (ports (Fin.last n)) v) % 2 := by
  have each (p : Fin n × Bool) :
      (sites p).contribution v = contribution ports joints p.1 p.2 v := by
    rw [site_contribution R _ (hex p),forward,backward]
    rfl
  simp_rw [each]
  exact endpoint_parity ports joints v

/-- The corridor changes the parity only at its two ends in an actual
smaller spherical triangulation. Internal vertices may be shared. -/
theorem native_transport (geometry : Geometry R) (independent : Independent R sites)
    (hex : ∀ p, (sites p).hexagon = true)
    (left : ∀ i b, previousEndpoint R (sites (i,b)) =
      ports (if b then i.succ else i.castSucc))
    (right : ∀ i b, nextEndpoint R (sites (i,b)) = joints i) :
    ∃ out : ParityOutput R sites,
      (Fintype.card out.rotation.D + 12*n = Fintype.card R.D) ∧
      ∀ v : out.Vertex, degree out.rotation v % 2 =
        (degree R (out.retained v).val + indicator (ports 0) (out.retained v).val +
          indicator (ports (Fin.last n)) (out.retained v).val) % 2 := by
  obtain ⟨out⟩ := parity_output_exists R sites geometry independent
  refine ⟨out,?_,?_⟩
  · have count := out.darts
    simpa [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.mul_comm,
      Nat.mul_left_comm,Nat.mul_assoc] using count
  · intro v
    have joint := out.parity v
    have endpoints := total_parity R sites ports joints hex left right (out.retained v).val
    omega

end
end FourColor.HexagonalParityTransport
