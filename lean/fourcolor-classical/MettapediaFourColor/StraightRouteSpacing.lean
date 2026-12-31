import MettapediaFourColor.StraightRouteSupply
import MettapediaFourColor.StraightPoleBeforeLast

/-!
# Each reserved arrival blocks two positions on the rim

The two positions are the last contact of a bare pentagon and the
preceding vertex. Neither can be a pentagon. Last contacts cannot
be consecutive, so these reservations are disjoint.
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
open Port.Wheel Parallel Ternary Surround.Incidence

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W}
  {S T U : Finset W}

include geo in
theorem arrival_space (rules : LastRules R) (high : 7 ≤ G.degree h) :
    2 * arrivals G h + (rim_fives G h).card ≤ G.degree h := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  let d : G.Dart := ⟨(h,x),e⟩
  let n := G.degree h - 5
  have num : G.degree h = n + 5 := (Nat.sub_add_cancel (by omega)).symm
  let z : Index n → W := petal R d
  let f (i) := LastSite G (z i) (z (i+1))
  have small : arrivals G h ≤ (Finset.univ.filter f).card := last_count geo rules d num high
  let b (i) : ℕ := if f i then 1 else 0
  let c (v) : ℕ := if G.degree v = 5 then 1 else 0
  have pair (i) : Corner R h (z i) (z (i+1)) := hub_corner R d geo.cyclic num i
  have one (i) : b i + b (i+1) + c (z i) ≤ 1 := by
    have st : f i → f (i+1) → False := last_spaced geo d num rules.alone high rules.shut i
    unfold b c
    by_cases v : f (i+1)
    · have off : ¬ f i := fun m => st m v
      simp [v,off,before_last geo rules high (pair i) (pair _) v]
    by_cases u : f i
    · obtain ⟨p,hp,zp,_⟩ := show LastSite G (z i) (z (i+1)) from u
      simp [u,v,bare_hex geo rules.cov hp.1 hp.2 zp.symm]
    simp only [u,v,ite_false,add_zero,zero_add]
    split <;> decide
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => one i
  have step : (∑ i, b (i+1)) = ∑ i, b i := Equiv.sum_comp (Equiv.addRight (1 : Index n)) b
  have cnt : (∑ i, b i) = (Finset.univ.filter f).card := by
    simp [b,Finset.sum_boole]
  have rim : (∑ i, c (z i)) = (rim_fives G h).card := by
    rw [← sum_petals d num geo.cyclic c]
    simp [c,Finset.sum_boole,rim_fives,d]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,step,cnt,rim,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,Fintype.card_fin] at sum
  omega

def spokeSet (G : SimpleGraph W) (S : Finset W) (h : W) :=
  S.filter (fun p => G.Adj p h)

omit [Fintype W] in
theorem direct_subset (test : Tested G S) (h : W) :
    spokeSet G S h ⊆ rim_fives G h := by
  intro p m
  obtain ⟨mp,ph⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ph.symm,test p mp⟩

variable {F : W → W}

theorem Routed.add (s : Routed G F) (test : Tested G S) (h : W) :
    (atHead G F S h).card ≤ (spokeSet G S h).card + quota G h := by
  classical
  have sub : atHead G F S h ⊆ spokeSet G S h ∪ ((holes G).filter fun p => F p = h) := by
    intro p m
    obtain ⟨mp,edge|⟨no,eq⟩⟩ := Finset.mem_filter.mp m
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨mp,edge⟩))
    exact Finset.mem_union.mpr
      (.inr (Finset.mem_filter.mpr ⟨mem_holes.mpr ⟨test _ mp,no⟩,eq⟩))
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (s.reserve h) _))

include geo in
theorem Routed.dense (s : Routed G F) (rules : LastRules R)
    (test : Tested G S) (high : 7 ≤ G.degree h)
    (full : G.degree h - 6 < (atHead G F S h).card) :
    G.degree h ≤ (spokeSet G S h).card + 6 ∧ quota G h ≤ 1 := by
  have bill := s.add test h
  have space := arrival_space geo rules high
  have sub := Finset.card_le_card (direct_subset test h)
  unfold quota at *
  omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
