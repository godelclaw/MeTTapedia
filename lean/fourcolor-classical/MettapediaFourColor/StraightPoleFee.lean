import MettapediaFourColor.StraightPoleHot

/-!
# Charging the pentagons of a branch to its degree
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

include geo in
theorem low_profile (low : ∀ {y}, G.Adj v y → G.degree y ≤ 6)
    (gap : ∀ {p y q}, G.Adj v p → G.Adj v y → G.Adj v q → G.Adj y p → G.Adj y q →
      p ≠ q → G.degree p = 5 → G.degree y = 6 → G.degree q = 5 → False)
    (no : ¬Fan G v)
    (high : 7 ≤ G.degree v) (bad : ¬Seven G v) :
    (rim_fives G v).card + 6 ≤ G.degree v + fee (G.degree v) ∧
      (G.degree v < (rim_fives G v).card + 6 → HotRim R v) := by
  classical
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  let n := G.degree v - 5
  have deg : G.degree v = n + 5 := (Nat.sub_add_cancel (by omega)).symm
  let z : Index n → W := petal R d
  let f (i) := G.degree (z i) = 5
  have adj := petal_edge_iff R d geo.cyclic (n := n) deg geo.triangular geo.triangle_facial
  have near (i) : G.Adj v (z i) := petal_adjacent R d i
  have edge (i) : G.Adj (z i) (z (i + 1)) := (adj _ _).mpr (.inl rfl)
  have inj := petal_injective R d geo.cyclic (n := n) deg
  have skip : SkipTwo f := by
    intro i a b
    have ne : z i ≠ z (i+2) := by
      intro eq
      have u := steps (i+1)
      rw [add_sub_cancel_right,show i+1+1 = i+2 by abel] at u
      exact u (inj eq)
    have k : G.Adj (z (i+1)) (z (i+2)) := by
      rw [show i+2 = i+1+1 by abel]
      exact edge _
    have six : G.degree (z (i+1)) = 6 := by
      have l := geo.minimum_degree (z (i+1))
      have t := low (near (i+1))
      by_contra x
      exact no ⟨_,_,_,near (i+1),near i,near (i+2),(edge i).symm,k,ne,by omega,a,b⟩
    exact gap (near i) (near _) (near _) (edge i).symm k ne a six b
  have miss (t : n = 2) (i) (a : f i) (b : f (i+1)) : False :=
    bad ⟨by omega,fun _ e => low e,_,_,near i,near _,edge i,a,b⟩
  have sub : rim_fives G v ⊆ (Finset.univ.filter f).image z := by
    intro a ha
    obtain ⟨m,s⟩ := Finset.mem_filter.mp ha
    obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n+5) deg
      ((G.mem_neighborFinset _ _).mp m)
    have t : z i = a := hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold f; rwa [t]⟩,t⟩
  have card := (Finset.card_le_card sub).trans Finset.card_image_le
  have price := fee_bound f skip (by omega) miss
  constructor
  · rw [deg]
    exact (Nat.add_le_add_right card 6).trans price
  intro pos
  refine ⟨d,n,rfl,deg,?_,hot_of_positive f skip (by omega) miss (by omega)⟩
  intro i
  have h := low (near i)
  have l := geo.minimum_degree (z i)
  change G.degree (z i) = 5 ∨ G.degree (z i) = 6
  omega

include geo in
theorem price_and_profile (cov : Covered G) (wid : FanDistance G v 4)
    (branch : Fork G v) (no : ¬Fan G v)
    (high : 7 ≤ G.degree v) (bad : ¬Seven G v) :
    (rim_fives G v).card + 6 ≤ G.degree v + fee (G.degree v) ∧
      (G.degree v < (rim_fives G v).card + 6 → HotRim R v) :=
  low_profile geo (fun e => wid.low branch e) (forbid_gap geo cov wid) no high bad

end
end FourColor.Augment.Local.Straight.Surround
