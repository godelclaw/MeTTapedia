import MettapediaFourColor.StraightRelayEndpoints

/-! # Each end of a shared edge is charged at most twice -/

namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Dual.Moment Port.Wheel.Parallel ExceptionalCoreCollision
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y z a b c e t p q r s : W} [Fintype W]
  (geo : WheelGeometricDomain.Data R) (h : StripRules R)

namespace Relay

/-- Count both orientations of edges between fives. -/
def partners (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ p ∈ Fives G, (rim_fives G p).card

def owners (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  (LargeFaces G).filter (fun a => G.Adj a p)

theorem none (sep : Separate G) : partners G = 0 := by
  apply Finset.sum_eq_zero
  intro p m
  rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨pq,d⟩ := Finset.mem_filter.mp hq
  exact sep (Finset.mem_filter.mp m).2 d (G.mem_neighborFinset _ _ |>.mp pq)

theorem exchange (G : SimpleGraph W) [G.LocallyFinite] (fee : W → W → ℕ) :
    (∑ a ∈ LargeFaces G, ∑ p ∈ G.neighborFinset a, fee a p) =
      ∑ p, ∑ a ∈ owners G p, fee a p := by
  have nbr (a : W) : G.neighborFinset a = Finset.univ.filter (G.Adj a) := by ext; simp
  simp_rw [nbr,owners,Finset.sum_filter]
  exact Finset.sum_comm

include geo
theorem two (d : G.degree p = 5) (m : q ∈ rim_fives G p) :
    ((owners G p).filter (fun a => G.Adj a q)).card ≤ 2 := by
  classical
  obtain ⟨w,o,rfl⟩ := RimAt.around geo d (G.mem_neighborFinset p q |>.mp (Finset.mem_filter.mp m).1)
  have incl : (owners G p).filter (fun a => G.Adj a (w 0)) ⊆ {w 1,w 4} := by
    intro a ma
    obtain ⟨own,e⟩ := Finset.mem_filter.mp ma
    obtain ⟨i,rfl⟩ := o.covers (Finset.mem_filter.mp own).2.symm
    have link : i = 1 ∨ i = 4 := by
      by_contra! h
      exact o.no_chord geo 0 i (Ne.symm h.1) (by revert h; fin_cases i <;> decide) e.symm
    rcases link with rfl|rfl <;> simp
  exact (Finset.card_le_card incl).trans (le_of_eq (Finset.card_pair (o.dist.ne (by decide))))

theorem endpoint (p : W) :
    (∑ a ∈ owners G p, (contacts G a p + lost G p)) ≤
      if G.degree p = 5 then 2 * (rim_fives G p).card else 0 := by
  by_cases f : G.degree p = 5
  · rw [ite_eq_left f]
    by_cases v : Private G p
    · have one : (owners G p).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ma b mb
        obtain ⟨ba,ap⟩ := Finset.mem_filter.mp ma
        obtain ⟨bb,bp⟩ := Finset.mem_filter.mp mb
        exact v.sole (Finset.mem_filter.mp ba).2 (Finset.mem_filter.mp bb).2 ap bp
      apply le_trans (b := ∑ _a ∈ owners G p, 2 * (rim_fives G p).card)
      · apply Finset.sum_le_sum
        intro a _
        have := Finset.card_filter_le (rim_fives G p) (G.Adj a)
        simp only [contacts, lost, ite_eq_left v,ite_eq_left f]
        omega
      rw [Finset.sum_const,smul_eq_mul]
      exact (Nat.mul_le_mul_right _ one).trans_eq (one_mul _)
    have sum : (∑ a ∈ owners G p, (contacts G a p + lost G p)) =
        ∑ q ∈ rim_fives G p, ((owners G p).filter (fun a => G.Adj a q)).card := by
      simp only [contacts, lost, ite_eq_right v,ite_eq_left f,add_zero]
      conv_lhs => arg 2; ext a; rw [Finset.card_filter]
      conv_rhs => arg 2; ext q; rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [sum]
    have := Finset.sum_le_sum (s := rim_fives G p) fun q m => two geo f (q := q) m
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm] at this
    exact this
  simp [contacts, lost, Private, f]

theorem two_per_end :
    (∑ a ∈ LargeFaces G, closePairs G a) +
      (∑ a ∈ LargeFaces G, ∑ p ∈ G.neighborFinset a, lost G p) ≤ 2 * partners G := by
  have bound := Finset.sum_le_sum (s := Finset.univ) fun p _ => endpoint geo p
  rw [← Finset.sum_filter, ← Finset.mul_sum,
    ← exchange G (fun a p => contacts G a p + lost G p)] at bound
  simp only [Finset.sum_add_distrib] at bound
  exact bound

end Relay
end
end FourColor.Augment.Local.Straight.Surround
