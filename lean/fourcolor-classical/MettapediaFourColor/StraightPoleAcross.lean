import MettapediaFourColor.StraightPoleLink

/-!
# Across two adjacent pentagons with a single possible companion
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

def PartnerOf (G : SimpleGraph W) [G.LocallyFinite] (v w : W) :=
  v ≠ w ∧ 7 ≤ G.degree w ∧ ∃ t : G.Walk v w, t.length ≤ 3

def Only (G : SimpleGraph W) [G.LocallyFinite] (v w : W) :=
  PartnerOf G v w ∧ ∀ z, PartnerOf G v z → z = w

variable (cov : Covered G) (only : Only G v w)
include cov only

omit [Finite W] in
theorem beyond {z : W} (pv : G.Adj v p) (dp : G.degree p = 5)
    (e : G.Adj p z) (ne : z ≠ v) (off : ¬G.Adj v z) (away : ¬G.Adj w p) :
    G.Adj w z := by
  by_cases low : G.degree z ≤ 6
  · obtain ⟨a,t,h⟩ := cov dp e low
    have eq := only.2 a ⟨fun k => off (k.symm ▸ t.symm),h,
      .cons pv (.cons e (.cons t .nil)),by simp⟩
    exact eq ▸ t.symm
  have eq := only.2 z ⟨ne.symm,Nat.lt_of_not_ge low,.cons pv (.cons e .nil),by simp⟩
  exact (away (eq ▸ e.symm)).elim

include geo

/-- If one pentagon misses the companion, its neighbour must miss
it too. Otherwise the far side would complete a chordless square. -/
theorem private_next (pv : G.Adj v p) (qv : G.Adj v q) (e : G.Adj p q)
    (dp : G.degree p = 5) (away : ¬G.Adj w p) : ¬G.Adj w q := by
  intro touch
  obtain ⟨a,l,h,k,u,t⟩ := far_side geo dp pv qv e
  have wa := beyond cov only pv dp l u h away
  have pw : p ≠ w := by
    intro eq
    have high := only.1.2.1
    rw [eq] at dp
    omega
  exact (geo.four_cycle_chord _ _ _ _ e touch.symm wa l.symm pw t.symm).elim
    (fun s => away s.symm) k

/-- A common companion forces the other end of the edge to be
pentagonal, by the induced five-cycle property. -/
theorem private_edge (pv : G.Adj v p) (qv : G.Adj v q) (e : G.Adj p q)
    (dp : G.degree p = 5) (dq : G.degree q = 5) (away : ¬G.Adj w p) :
    ∃ f, G.degree f = 5 ∧ G.Adj f p ∧ G.Adj f q ∧ G.Adj f w := by
  have other := private_next geo cov only pv qv e dp away
  obtain ⟨a,pa,va,qa,av,aq⟩ := far_side geo dp pv qv e
  obtain ⟨b,qb,vb,pb,bv,bp⟩ := far_side geo dq qv pv e.symm
  have wa := beyond cov only pv dp pa av va away
  have wb := beyond cov only qv dq qb bv vb other
  have ab : ¬G.Adj a b := by
    intro h
    exact (geo.four_cycle_chord _ _ _ _ e qb h.symm pa.symm bp.symm aq.symm).elim
      pb qa
  obtain ⟨c,h₀,h₁,h₂,h₃,h₄⟩ := FourColor.ShortBoundary.induced_five wa pa.symm e qb wb.symm
    (fun t => away t.symm) qa (fun t => pb t.symm) other ab
  obtain ⟨f,d,s⟩ := geo.five_filling c
  exact ⟨f,d,h₂ ▸ s 2,h₃ ▸ s 3,h₀ ▸ s 0⟩

end
end FourColor.Augment.Local.Straight.Surround
