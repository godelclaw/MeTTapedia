import MettapediaFourColor.LocalPortJunctionFiveEnds

/-!
# Four units from one pentagon at a triangle of pentagons

In cyclic order take the neighbours to be two pentagons and three
vertices of degree at least seven. The latter three each accept a
unit. The middle accepts the fourth, unless it is a seven beside a
larger flank. In that case the larger flank accepts the extra unit.

The rule is defined separately at each edge, so any other payments
can only increase the total. The load bound uses three kinds of charts
at sevens and eights and a consecutive-triple estimate thereafter.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {h p : W}

def Triangle (R : Data G) (p : W) : Prop :=
  G.degree p = 5 ∧ ∃ x : Fin 5 → W, RimAt R p x ∧
    G.degree (x 0) = 5 ∧ G.degree (x 1) = 5 ∧
    7 ≤ G.degree (x 2) ∧ 7 ≤ G.degree (x 3) ∧ 7 ≤ G.degree (x 4)

def fee (R : Data G) (h p : W) : ℕ :=
  if G.degree h = 7 then pay R h p else if 8 ≤ G.degree h then wide R h p else 0

def sent (R : Data G) (p : W) : ℕ :=
  ∑ h ∈ G.neighborFinset p, fee R h p

def load (R : Data G) (h : W) : ℕ :=
  ∑ p ∈ G.neighborFinset h, fee R h p

theorem side (e : Flank R h p) (large : 7 ≤ G.degree h) :
    1 ≤ fee R h p ∧ (8 ≤ G.degree h → NextSeven R h p → 2 ≤ fee R h p) := by
  unfold fee pay wide
  split_ifs <;> first | omega | tauto

theorem centre (e : Middle R h p) (large : 7 ≤ G.degree h) :
    1 ≤ fee R h p ∧ (G.degree h ≠ 7 ∨ Sevens R h p → 2 ≤ fee R h p) := by
  simp only [fee, pay, wide, e, ite_true]
  split_ifs <;> first | omega | tauto

theorem funding (e : Triangle R p) : 4 ≤ sent R p := by
  obtain ⟨dp, x, r, a, b, u, v, w⟩ := e
  have lu := side (R := R) (p := p) ⟨dp, by
    intro y s eq
    rw [agree s (r.add 2) eq]
    exact Or.inr ⟨b, a, show G.degree (x 3) ≠ 5 by omega⟩⟩ u
  have lw := side (R := R) (p := p) ⟨dp, by
    intro y s eq
    rw [agree s (r.add 4) eq]
    exact Or.inl ⟨a, b, show G.degree (x 3) ≠ 5 by omega⟩⟩ w
  have mv := centre (R := R) (p := p) ⟨dp, by
    intro y s eq
    rw [agree s (r.add 3) eq]
    exact ⟨show G.degree (x 4) ≠ 5 by omega, a, b, show G.degree (x 2) ≠ 5 by omega⟩⟩ v
  rw [sent, around r (fun h => fee R h p), Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 4 ≤ fee R (x 0) p + (fee R (x 1) p + (fee R (x 2) p +
    (fee R (x 3) p + fee R (x 4) p)))
  by_cases mid : G.degree (x 3) = 7
  · by_cases l : G.degree (x 2) = 7
    · by_cases t : G.degree (x 4) = 7
      · have := mv.2 (Or.inr (by
          intro y s eq
          rw [agree s (r.add 3) eq]
          exact ⟨t, l⟩))
        omega
      have := lw.2 (by omega) (by
        intro y s eq
        rw [agree s (r.add 4) eq]
        exact Or.inr mid)
      omega
    have := lu.2 (by omega) (by
      intro y s eq
      rw [agree s (r.add 2) eq]
      exact Or.inl mid)
    omega
  have := mv.2 (Or.inl mid)
  omega

def Opening (R : Data G) (h : W) : Prop :=
  Hit R h ∨ Octagon.Found R h ∨ Octagon.Found (reflect R) h

variable [Finite W] (geo : WheelGeometricDomain.Data R)
include geo

theorem wide_load (large : 9 ≤ G.degree h) : 3 * load R h ≤ 4 * G.degree h := by
  have ne : G.degree h ≠ 7 := by omega
  have eight : 8 ≤ G.degree h := by omega
  simpa only [load, fee, ne, eight, ite_false, ite_true] using wide_total geo large

theorem cap (large : 7 ≤ G.degree h) (closed : ¬Opening R h) :
    load R h + 24 ≤ 4 * G.degree h := by
  by_cases d : G.degree h = 7
  · have a : (∑ p ∈ G.neighborFinset h, pay R h p) ≤ 4 :=
      le_of_not_gt fun t => closed (Or.inl (overload geo d t))
    simp only [load, fee, d, ite_true]
    omega
  by_cases e : G.degree h = 8
  · have a : (∑ p ∈ G.neighborFinset h, wide R h p) ≤ 8 :=
      le_of_not_gt fun t => closed (Or.inr (Octagon.overload geo e t))
    have eight : 8 ≤ G.degree h := by omega
    simp only [load, fee, d, eight, ite_false, ite_true]
    omega
  have := wide_load (h := h) geo (by omega)
  omega

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
