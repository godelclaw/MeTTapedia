import MettapediaFourColor.StraightRelayGap

/-! # Charging the two sides of a five independently -/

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

def flag (G : SimpleGraph W) [G.LocallyFinite] (p : W) : ℕ :=
  if Private G p then 1 else 0

def side (G : SimpleGraph W) [G.LocallyFinite] (p x : W) : ℕ :=
  if OpenSide G p x then 1 else 0

def lost (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  if Private G p then (rim_fives G p).card else 0

omit [Fintype W] in
theorem side_le : side G p x ≤ 1 := by unfold side; split <;> decide

omit [Fintype W] in
theorem closed (pv : Private G p) (e : G.Adj p x) (no : ¬OpenSide G p x) :
    ∃ t ∈ rim_fives G p, x = t ∨ G.Adj x t := by
  by_cases f : G.degree x = 5
  · exact ⟨_,Finset.mem_filter.mpr ⟨G.mem_neighborFinset p x |>.mpr e,f⟩,.inl rfl⟩
  have off : ¬ ∀ ⦃t⦄, G.Adj p t → G.Adj x t → G.degree t ≠ 5 :=
    fun h => no ⟨pv,f,h⟩
  push Not at off
  obtain ⟨t,pt,xt,dt⟩ := off
  exact ⟨_,Finset.mem_filter.mpr ⟨G.mem_neighborFinset p t |>.mpr pt,dt⟩,.inr xt⟩

include geo
omit [Fintype W] in
/-- The two pairs of positions following a in the two directions
are disjoint in a pentagon. -/
theorem apart [Finite W] (d : G.degree p = 5) (high : 7 ≤ G.degree a)
    (pa : G.Adj p a) (px : G.Adj p x) (py : G.Adj p y)
    (ax : G.Adj a x) (ay : G.Adj a y) (ne : x ≠ y)
    (m : t ∈ rim_fives G p) (l : x = t ∨ G.Adj x t) (r : y = t ∨ G.Adj y t) : False := by
  obtain ⟨w,o,rfl⟩ := RimAt.around geo d pa
  obtain ⟨e,dt⟩ := Finset.mem_filter.mp m
  obtain ⟨i,rfl⟩ := o.covers px
  obtain ⟨j,rfl⟩ := o.covers py
  obtain ⟨k,rfl⟩ := o.covers (G.mem_neighborFinset _ _ |>.mp e)
  have link {i j} (adj : G.Adj (w i) (w j)) : i + 1 = j ∨ j + 1 = i := by
    by_contra! h
    exact o.no_chord geo i j h.1 h.2 adj
  have rule : ∀ i j k : Fin 5, i ≠ j → k ≠ 0 →
      (0 + 1 = i ∨ i + 1 = 0) → (0 + 1 = j ∨ j + 1 = 0) →
      (i = k ∨ i + 1 = k ∨ k + 1 = i) → (j = k ∨ j + 1 = k ∨ k + 1 = j) → False :=
    by decide +kernel
  exact rule i j k (fun h => ne (congrArg w h)) (by rintro rfl; omega) (link ax) (link ay)
    (l.imp (fun h => o.dist h) link) (r.imp (fun h => o.dist h) link)

omit [Fintype W] in
theorem discounts [Finite W] (high : 7 ≤ G.degree a) (pa : G.Adj p a)
    (px : G.Adj p x) (py : G.Adj p y) (ax : G.Adj a x) (ay : G.Adj a y) (ne : x ≠ y) :
    2 * flag G p ≤ side G p x + side G p y + lost G p := by
  by_cases v : Private G p
  · simp only [flag,lost,ite_eq_left v]
    by_cases lx : OpenSide G p x
    · have l : side G p x = 1 := ite_eq_left lx
      by_cases ry : OpenSide G p y
      · have : side G p y = 1 := ite_eq_left ry
        omega
      obtain ⟨t,m,_⟩ := closed v py ry
      have := Finset.card_pos.mpr (show (rim_fives G p).Nonempty from ⟨t,m⟩)
      omega
    obtain ⟨t,mt,l⟩ := closed v px lx
    by_cases ry : OpenSide G p y
    · have : side G p y = 1 := ite_eq_left ry
      have := Finset.card_pos.mpr (show (rim_fives G p).Nonempty from ⟨t,mt⟩)
      omega
    obtain ⟨u,mu,r⟩ := closed v py ry
    have tu : t ≠ u := by
      rintro rfl
      exact apart geo v.1 high pa px py ax ay ne mt l r
    have := Finset.one_lt_card.mpr ⟨t,mt,u,mu,tu⟩
    omega
  simp [flag,v]

end Relay
end
end FourColor.Augment.Local.Straight.Surround
