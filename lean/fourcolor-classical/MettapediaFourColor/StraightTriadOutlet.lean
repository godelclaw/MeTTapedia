import MettapediaFourColor.StraightTriadSlot
import MettapediaFourColor.StraightRouteSupply

/-!
# An overloaded triangle must reach a nonadjacent request
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W} {T : Finset W}

namespace Flower

variable {F : W → W}

def Sends (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (T : Finset W) (p : W) :=
  ∃ h, Offers G p h ∧ G.degree h - 6 < (atHead G F T h).card ∧
    ∃ q ∈ T, send G F q h ∧ p ≠ q ∧ ¬G.Adj p q

def active (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (T : Finset W) :=
  (LargeFaces G).filter (fun h => (atHead G F T h).Nonempty)

theorem used (mp : p ∈ T) (request : Offers G p h) : h ∈ active G F T :=
  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, request.2⟩,
    p, Finset.mem_filter.mpr ⟨mp, .inl request.1⟩⟩

def FullRows (G : SimpleGraph W) [G.LocallyFinite] (F : W → W) (T : Finset W) :=
  ∀ ⦃h⦄, h ∈ active G F T → G.degree h - 6 < (atHead G F T h).card

include geo in
omit [Fintype W] in
theorem Cluster.outside [Finite W] (q : Cluster R p a b k x h e c f)
    (safe : PairChecks R) {v : W} (pv : G.Adj p v) (dv : G.degree v = 5)
    (va : v ≠ a) (vb : v ≠ b) : v = x := by
  obtain ⟨i, rfl⟩ := q.first.covers pv
  fin_cases i
  · exact (va rfl).elim
  · exact (vb rfl).elim
  · have m : 7 ≤ G.degree b := partners geo safe q.dp q.first 4 q.da dv
    have := q.db
    omega
  · rfl
  have m : 7 ≤ G.degree a := partners geo safe q.dp q.first 3 dv q.db
  have := q.da
  omega

variable (safe : PairChecks R) (low : ∀ p ∈ T, G.degree p = 5)
  (full : FullRows G F T)
include safe low full

theorem held (mp : p ∈ T) (quiet : ¬ Sends G F T p) (request : Offers G p h)
    {q : W} (mq : q ∈ atHead G F T h) (ne : p ≠ q) :
    G.Adj p q ∧ G.Adj q h := by
  obtain ⟨mt, atH⟩ := Finset.mem_filter.mp mq
  have pq : G.Adj p q := by
    by_contra far
    exact quiet ⟨_, request, full (used mp request), q, mt, atH, ne, far⟩
  have touch := safe.cov (low p mp) pq (by rw [low q mt]; decide)
  exact ⟨pq, atH.resolve_right (fun k => k.1 touch)⟩

include geo in
theorem shared_bound (mp : p ∈ T) (ma : a ∈ T) (pa : G.Adj p a)
    (qp : ¬ Sends G F T p) (qa : ¬ Sends G F T a)
    (o : Offers G p h) (ah : G.Adj a h) : G.degree h ≤ 7 := by
  have sub : atHead G F T h ⊆ ({p, a} : Finset W) := by
    intro v mv
    by_contra out
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at out
    obtain ⟨pv, vh⟩ := held safe low full mp qp o mv (Ne.symm out.1)
    have av := (held safe low full ma qa ⟨ah, o.2⟩ mv (Ne.symm out.2)).1
    exact no_four geo (low p mp) pa pv av o.1 ah vh
  have bound := Finset.card_le_card sub
  simp [pa.ne] at bound
  have large := full (used mp o)
  omega

include geo in
theorem Cluster.depart (q : Cluster R p a b k x h e c f) (mp : p ∈ T)
    (ma : a ∈ T) (mb : b ∈ T) (choice : Fixed G p)
    (qp : ¬ Sends G F T p) (qa : ¬ Sends G F T a) (qb : ¬ Sends G F T b) : False := by
  obtain ⟨v, o, first⟩ := choice
  have many := full (used mp o)
  have eight : 8 ≤ G.degree v := by
    rcases first with ok | strict
    · exact ok
    have sub : atHead G F T v ⊆ ({p} : Finset W) := by
      intro i mi
      apply Finset.mem_singleton.mpr
      by_contra diff
      obtain ⟨pi, iv⟩ := held safe low full mp qp o mi (Ne.symm diff)
      exact strict i pi (low i (Finset.mem_filter.mp mi).1) iv
    have bound := Finset.card_le_card sub
    rw [Finset.card_singleton] at bound
    have := o.2
    omega
  have sub : atHead G F T v ⊆ ({p, x} : Finset W) := by
    intro i mi
    by_cases same : p = i
    · exact Finset.mem_insert.mpr (.inl same.symm)
    obtain ⟨pi, iv⟩ := held safe low full mp qp o mi same
    refine Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr
      (q.outside geo safe pi (low i (Finset.mem_filter.mp mi).1) ?_ ?_)))
    · intro eq
      exact (show 7 < G.degree v from eight).not_ge
        (shared_bound geo safe low full mp ma (q.first.spoke 0) qp qa o (eq ▸ iv))
    intro eq
    exact (show 7 < G.degree v from eight).not_ge
      (shared_bound geo safe low full mp mb (q.first.spoke 1) qp qb o (eq ▸ iv))
  have bound := Finset.card_le_card sub
  have cap : ({p, x} : Finset W).card ≤ 2 := by
    by_cases eq : p = x <;> simp [eq]
  omega

include geo in
theorem Cluster.outgoing (q : Cluster R p a b k x h e c f) (s : CornerSupply G)
    (mp : p ∈ T) (ma : a ∈ T) (mb : b ∈ T) :
    Sends G F T p ∨ Sends G F T a ∨ Sends G F T b := by
  by_contra! none
  obtain ⟨np, na, nb⟩ := none
  rcases s q.dp q.da q.db (q.first.spoke 0) (q.first.spoke 1)
      (q.first.edge geo.triangular 0) with win | win | win
  · exact q.depart geo safe low full mp ma mb win np na nb
  · exact q.rotate.depart geo safe low full ma mb mp win na nb np
  exact q.rotate.rotate.depart geo safe low full mb mp ma win nb np na

include geo in
theorem outgoing (s : CornerSupply G) (mp : p ∈ T) (ma : a ∈ T) (mb : b ∈ T)
    (pa : G.Adj p a) (pb : G.Adj p b) (ab : G.Adj a b) :
    Sends G F T p ∨ Sends G F T a ∨ Sends G F T b := by
  rcases geo.triangle_facial _ _ _ pa ab pb.symm with turn | turn
  · obtain ⟨_, _, _, _, _, _, q⟩ := cluster geo (low _ mp) (low _ mb) (low _ ma) turn
    exact (q.outgoing geo safe low full s mp mb ma).imp_right Or.symm
  obtain ⟨_, _, _, _, _, _, q⟩ := cluster geo (low _ mp) (low _ ma) (low _ mb) turn
  exact q.outgoing geo safe low full s mp ma mb

end Flower
end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
