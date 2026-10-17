import Mettapedia.GraphTheory.FourColor.Compositional.AlternatingLens

/-! # Retaining actual outside paths in the alternating lens

Outside paths are represented by their actual graph, with no bound on
length, size or components not meeting the boundary. Adding the two local
arc systems commutes with boundary connectivity. The resulting lens keeps
one shared outside graph and its exact connected boundary contacts.
-/

namespace Mettapedia.GraphTheory.FourColor.Compositional.AlternatingLens

open _root_.SimpleGraph
open CyclicBoundaryMatching

set_option autoImplicit false

variable {V : Type*} (H : SimpleGraph V) (port : Port → V)

/-- Add local arcs to the same actual outside graph. -/
def attached (after : Bool) : SimpleGraph V where
  Adj a b := H.Adj a b ∨ a ≠ b ∧ ∃ p,
    (a = port p ∧ b = port (localMate after p)) ∨
    (b = port p ∧ a = port (localMate after p))
  symm := ⟨by
    intro a b h
    rcases h with h | ⟨ne,p,h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨ne.symm,p,h.symm⟩⟩
  loopless := ⟨by
    intro a h
    rcases h with h | h
    · exact H.loopless.irrefl a h
    · exact h.1 rfl⟩

variable (mate : Port → Port)
  (involutive : Function.Involutive mate)
  (outside : ∀ p q, H.Reachable (port p) (port q) ↔ q = p ∨ q = mate p)

include outside in
private theorem outside_edge_reachable (after : Bool) {p q : Port}
    (reaches : H.Reachable (port p) (port q)) :
    (network mate after).Reachable p q := by
  rcases (outside p q).mp reaches with rfl | same
  · exact .refl _
  · by_cases equal : p = q
    · exact equal ▸ (.refl p)
    · exact (show (network mate after).Adj p q from
        ⟨equal,Or.inl same.symm⟩).reachable

include outside in
/-- Actual paths lift every edge of the finite network. -/
theorem network_reach_lifts (after : Bool) {p q : Port}
    (reaches : (network mate after).Reachable p q) :
    (attached H port after).Reachable (port p) (port q) := by
  have step {a b : Port} (h : (network mate after).Adj a b) :
      (attached H port after).Reachable (port a) (port b) := by
    rcases h.2 with h | h | h | h
    · have path := (outside a b).mpr (Or.inr h.symm)
      exact path.mono (by intro _ _ edge; exact Or.inl edge)
    · have path := (outside b a).mpr (Or.inr h.symm)
      exact path.symm.mono (by intro _ _ edge; exact Or.inl edge)
    · by_cases equal : port a = port b
      · rw [equal]
      · exact (show (attached H port after).Adj (port a) (port b) from
          Or.inr ⟨equal,a,Or.inl ⟨rfl,congrArg port h.symm⟩⟩).reachable
    · by_cases equal : port a = port b
      · rw [equal]
      · exact (show (attached H port after).Adj (port a) (port b) from
          Or.inr ⟨equal,b,Or.inr ⟨rfl,congrArg port h.symm⟩⟩).reachable
  obtain ⟨walk⟩ := reaches
  induction walk with
  | nil => exact .refl _
  | cons edge walk ih => exact (step edge).trans ih

include outside in
/-- Eliminating the actual outside graph preserves precisely the joint
boundary connectivity after either local attachment. -/
theorem attached_reach_iff (after : Bool) (p q : Port) :
    (attached H port after).Reachable (port p) (port q) ↔
      (network mate after).Reachable p q := by
  constructor
  · intro reaches
    let good (v : V) := ∃ r, (network mate after).Reachable p r ∧ H.Reachable (port r) v
    have start : good (port p) := ⟨p,.refl _,.refl _⟩
    have propagate {a b : V} (ha : good a) (edge : (attached H port after).Adj a b) : good b := by
      obtain ⟨r,hr,ar⟩ := ha
      rcases edge with outsideEdge | ⟨_,s,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact ⟨r,hr,ar.trans outsideEdge.reachable⟩
      · have rs := outside_edge_reachable H port mate outside after ar
        have st : (network mate after).Reachable s (localMate after s) := by
          by_cases same : s = localMate after s
          · rw [← same]
          · exact (show (network mate after).Adj s (localMate after s) from
              ⟨same,Or.inr (Or.inr (Or.inl rfl))⟩).reachable
        exact ⟨localMate after s,(hr.trans rs).trans st,.refl _⟩
      · have rs := outside_edge_reachable H port mate outside after ar
        have st : (network mate after).Reachable (localMate after s) s := by
          by_cases same : localMate after s = s
          · rw [same]
          · exact (show (network mate after).Adj (localMate after s) s from
              ⟨same,Or.inr (Or.inr (Or.inr rfl))⟩).reachable
        exact ⟨s,(hr.trans rs).trans st,.refl _⟩
    have last : good (port q) := by
      obtain ⟨walk⟩ := reaches
      have walk_good {a b : V} (w : (attached H port after).Walk a b) : good a → good b := by
        induction w with
        | nil => exact id
        | cons edge walk ih => exact fun h => ih (propagate h edge)
      exact walk_good walk start
    obtain ⟨r,hr,rq⟩ := last
    exact hr.trans (outside_edge_reachable H port mate outside after rq)
  · intro reaches
    exact network_reach_lifts H port mate outside after reaches

include involutive outside in
/-- Both actual attached networks force a component meeting exactly the
two lens endpoints. Neither a successful switch nor a favourable component
is supplied as an input. -/
theorem actual_locks_force_closed_lens
    (fixedFree : ∀ p, mate p ≠ p) (planar : IsNoncrossingMatching mate)
    (first : (attached H port false).Reachable (port 2) (port 5) ∧
      (attached H port false).Reachable (port 6) (port 7))
    (second : (attached H port true).Reachable (port 4) (port 7) ∧
      (attached H port true).Reachable (port 5) (port 6)) :
    ∀ q, (attached H port false).Reachable (port 3) (port q) ↔ q = 3 ∨ q = 4 := by
  have locks : JointLocks mate :=
    ⟨(attached_reach_iff H port mate outside false 2 5).mp first.1,
     (attached_reach_iff H port mate outside false 6 7).mp first.2,
     (attached_reach_iff H port mate outside true 4 7).mp second.1,
     (attached_reach_iff H port mate outside true 5 6).mp second.2⟩
  intro q
  exact (attached_reach_iff H port mate outside false 3 q).trans
    (closed_lens mate involutive fixedFree planar locks q)

end Mettapedia.GraphTheory.FourColor.Compositional.AlternatingLens
