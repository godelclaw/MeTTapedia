import MettapediaFourColor.LocalPortTollCorner

/-!
# An edge can draw payment from only one end
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Dual.Moment Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W} {n m : ℕ} [NeZero n] [NeZero m] {r : Fin n → W} {s : Fin m → W}

structure Quiet (R : Data G) : Prop where
  star : ∀ ⦃k⦄ [NeZero k] ⦃u⦄ ⦃l : Fin k → W⦄,
    G.degree u = k → k ≤ 7 → RimAt R u l → clear (tags G l)
  line : ∀ ⦃u v⦄, G.degree u = 6 → G.degree v = 6 → G.Adj u v →
    ¬traverses (read R u v) (read R v u)
  crown : ∀ ⦃u v⦄, G.degree u = 7 → G.degree v = 6 → G.Adj u v →
    ¬enters (read R u v) (read R v u)

def price (R : Data G) (x y : W) : ℤ :=
  if G.degree x ≤ 7 then (read R x y).meet (read R y x) else -21

def cap (d e l r : ℕ) : ℤ :=
  if 8 ≤ d then -21 else if 8 ≤ e then 21 else ceiling d e l r

variable [Finite W] (geo : WheelGeometricDomain.Data R) (quiet : Quiet R)
include geo quiet

omit geo quiet [Finite W] in
theorem ceiling_limit (d e l r : ℕ) : ceiling d e l r ≤ 21 := by
  have a := tip_bound e l r
  have b := tip_bound d l r
  unfold ceiling
  split_ifs <;> omega

theorem limit (edge : G.Adj x y) :
    price R x y ≤ cap (G.degree x) (G.degree y) (read R x y).a (read R x y).x := by
  by_cases high : 8 ≤ G.degree x
  · simp [cap,price,high,show ¬ G.degree x ≤ 7 by omega]
  have low : G.degree x ≤ 7 := by omega
  obtain ⟨k,_,r,h,hr,_,e⟩ := reading geo edge
  have one := (score (reading_tags geo r) (quiet.star h (by omega) hr)
    (h ▸ geo.minimum_degree x) (by omega)).2
  change (atEdge G r 0).bound ≤ allowance (atEdge G r 0) at one
  rw [e] at one
  rw [price,ite_eq_left low,cap,ite_eq_right high]
  apply le_trans ((read R x y).fee_le _ _)
  apply le_trans one
  unfold allowance
  rw [(measure geo edge).1,(measure geo edge).2]
  split
  · exact ceiling_limit _ _ _ _
  rw [min_eq_left (by omega)]

theorem short_edge (edge : G.Adj x y) (a : G.degree x = n) (b : G.degree y = m)
    (lo : n ≤ 7) (hi : m ≤ 7)
    {P : View → View → Prop} [∀ v u, Decidable (P v u)] (test : along n m P)
    (absent : ¬ P (read R x y) (read R y x)) : price R x y + price R y x ≤ 0 := by
  have nx := measure geo edge
  have ny := measure geo edge.symm
  have ap := neighbours geo edge
  have link : (read R x y).across (read R y x) := by
    refine ⟨nx.1.trans ?_,ny.1.trans ?_,ap⟩
    · rw [ny.2,min_eq_left (by omega)]
    rw [nx.2,min_eq_left (by omega)]
  obtain ⟨w,hr,_,p⟩ := rows geo a edge
  obtain ⟨t,hs,_,q⟩ := rows geo b edge.symm
  rw [price,price,ite_eq_left (show G.degree x ≤ 7 by omega),
    ite_eq_left (show G.degree y ≤ 7 by omega),p,q]
  rw [p,q] at link absent
  exact (compared test (reading_tags geo w) (quiet.star a lo hr)
    (reading_tags geo t) (quiet.star b hi hs) link).resolve_right absent

theorem compatible (edge : G.Adj x y) : price R x y + price R y x ≤ 0 := by
  by_cases l : G.degree x = 6 ∧ G.degree y = 6
  · exact short_edge geo quiet edge l.1 l.2 (by decide) (by decide)
      sixes (quiet.line l.1 l.2 edge)
  by_cases u : G.degree x = 7 ∧ G.degree y = 6
  · exact short_edge geo quiet edge u.1 u.2 (by decide) (by decide)
      sevens (quiet.crown u.1 u.2 edge)
  by_cases v : G.degree y = 7 ∧ G.degree x = 6
  · rw [add_comm]
    exact short_edge geo quiet edge.symm v.1 v.2 (by decide) (by decide)
      sevens (quiet.crown v.1 v.2 edge.symm)
  obtain ⟨ea,eb⟩ := neighbours geo edge
  have h := add_le_add (limit geo quiet edge) (limit geo quiet edge.symm)
  apply h.trans
  rw [← ea,← eb]
  have lo := geo.minimum_degree x
  have hi := geo.minimum_degree y
  unfold cap
  by_cases a : 8 ≤ G.degree x
  · rw [ite_eq_left a]
    split_ifs <;> omega
  by_cases b : 8 ≤ G.degree y
  · rw [ite_eq_right a,ite_eq_left b,ite_eq_left b]
    omega
  rw [ite_eq_right a,ite_eq_right b,ite_eq_right b,ite_eq_right a]
  rw [show ∀ l r, ceiling (G.degree y) (G.degree x) l r =
        ceiling (G.degree y) (G.degree x) r l by
        intro l r; unfold ceiling; rw [tip_swap _ l r,tip_swap _ l r]]
  by_cases f : G.degree x = 5 ∧ G.degree y = 5
  · rw [f.1,f.2]
    simp [ceiling,tip]
  unfold ceiling
  split_ifs <;> omega

end

end FourColor.Augment.Local.Straight.Surround.Toll
