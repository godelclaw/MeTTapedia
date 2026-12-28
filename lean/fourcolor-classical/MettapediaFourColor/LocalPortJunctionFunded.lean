import MettapediaFourColor.LocalPortJunctionBonus

/-!
# A pentagon can pay unless it touches a six or sees separated fives

Two fives two steps apart are the only obstruction on a five-cycle
to all its fives lying on a single edge.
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
  {p h : W}

/-- The two five neighbours are two steps apart in the cyclic list. -/
def Separated (R : Data G) (p : W) : Prop :=
  ∃ x : Fin 5 → W, RimAt R p x ∧ G.degree (x 0) = 5 ∧ G.degree (x 2) = 5

def NearSix (G : SimpleGraph W) [G.LocallyFinite] (p : W) : Prop :=
  ∃ v, G.Adj p v ∧ G.degree v = 6

def UnpaidSite (R : Data G) (p : W) : Prop := NearSix G p ∨ Separated R p

def contribution (R : Data G) (p : W) : ℕ := ∑ h ∈ G.neighborFinset p, give R h p

theorem triangle_pays (t : Triangle R p) : 4 ≤ contribution R p := by
  simpa only [contribution, sent, triangle_give t] using funding t

variable [Finite W] (geo : WheelGeometricDomain.Data R)
  (dp : G.degree p = 5) (clean : ¬ UnpaidSite R p)
include geo clean

omit [Finite W] in
theorem high_of_gap (adj : G.Adj p h) (off : G.degree h ≠ 5) : 7 ≤ G.degree h := by
  have n : G.degree h ≠ 6 := fun e => clean (.inl ⟨_, adj, e⟩)
  have := geo.minimum_degree h
  omega

include dp

omit [Finite W] in
theorem two_pay {x : Fin 5 → W} (s : RimAt R p x)
    (a : G.degree (x 0) = 5) (b : G.degree (x 1) = 5) : 4 ≤ contribution R p := by
  refine triangle_pays ⟨dp, x, s, a, b, high_of_gap geo clean (s.spoke 2) ?_,
    high_of_gap geo clean (s.spoke 3) ?_, high_of_gap geo clean (s.spoke 4) ?_⟩
  · exact fun t => clean (.inr ⟨_, s, a, t⟩)
  · exact fun t => clean (.inr ⟨_, s.add 1, b, t⟩)
  exact fun t => clean (.inr ⟨_, s.add 4, t, b⟩)

theorem clean_pays : 4 ≤ contribution R p := by
  by_cases blank : Alone G p
  · obtain ⟨q, e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
    obtain ⟨x, row, _⟩ := RimAt.around geo dp e
    have low : Light G p := ⟨dp, fun u _ l _ d _ => (blank u l d).elim⟩
    exact isolated_funded geo row low fun i => high_of_gap geo clean (row.spoke i)
      (blank _ (row.spoke i))
  unfold Alone at blank
  push Not at blank
  obtain ⟨q, e, f⟩ := blank
  obtain ⟨x, s, rfl⟩ := RimAt.around geo dp e
  by_cases t : G.degree (x 1) = 5
  · exact two_pay geo dp clean s f t
  by_cases u : G.degree (x 4) = 5
  · exact two_pay geo dp clean (s.add 4) u f
  have n2 : G.degree (x 2) ≠ 5 := fun d => clean (.inr ⟨_, s, f, d⟩)
  have n3 : G.degree (x 3) ≠ 5 := fun d => clean (.inr ⟨_, s.add 3, d, f⟩)
  have only (z) (l : G.Adj p z) (d : G.degree z = 5) : z = x 0 := by
    obtain ⟨i, rfl⟩ := s.covers l
    fin_cases i
    exacts [rfl, (t d).elim, (n2 d).elim, (n3 d).elim, (u d).elim]
  have low : Light G p := ⟨dp, fun a b l k da db => (only a l da).trans (only b k db).symm⟩
  exact pair_funded s low f (high_of_gap geo clean (s.spoke 1) t)
    (high_of_gap geo clean (s.spoke 2) n2) (high_of_gap geo clean (s.spoke 3) n3)
    (high_of_gap geo clean (s.spoke 4) u)

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
