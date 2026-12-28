import MettapediaFourColor.StraightPoleTriplePayment
import MettapediaFourColor.StraightPoleSixTotal

/-!
# Count actual paid positions and pentagons together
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

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

def outlay (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  ∑ z ∈ G.neighborFinset v, tokenAt G v z

include geo in
theorem paid_profile (cov : Covered G) (free : NoTriangle G)
    (low : ∀ {y}, G.Adj v y → G.degree y ≤ 6)
    (gap : ∀ {p y q}, G.Adj v p → G.Adj v y → G.Adj v q → G.Adj y p → G.Adj y q →
      p ≠ q → G.degree p = 5 → G.degree y = 6 → G.degree q = 5 → False)
    (no : ¬Fan G v)
    (high : 7 ≤ G.degree v) :
    2 * (rim_fives G v).card ≤ G.degree v ∧
    3 * (rim_fives G v).card + outlay G v ≤ 2 * G.degree v := by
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
  have sub : rim_fives G v ⊆ (Finset.univ.filter f).image z := by
    intro a ha
    obtain ⟨m,s⟩ := Finset.mem_filter.mp ha
    obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n+5) deg
      ((G.mem_neighborFinset _ _).mp m)
    have t : z i = a := hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold f; rwa [t]⟩,t⟩
  have card := (Finset.card_le_card sub).trans Finset.card_image_le
  have off (i) (eq : f i) : tokenAt G v (z i) = 0 := by
    by_contra miss
    have hex {p} (hp : BareFive G p) (e : G.Adj (z i) p) : False := by
      have h := bare_hex geo cov hp.1 hp.2 e.symm
      change G.degree (z i) = 5 at eq
      omega
    rcases token_pos (Nat.pos_of_ne_zero miss) with ⟨p,hp,e,_⟩|⟨_,p,hp,e⟩ <;> exact hex hp e
  have pay := rim_payment f (fun i => tokenAt G v (z i)) skip off
    (fun i => adjacent_tokens geo cov free high (near i) (near _) (edge i))
  have amount : outlay G v = ∑ i, tokenAt G v (z i) :=
    sum_petals (R := R) d deg geo.cyclic _
  have bound := half_bound f skip
  omega

end
end FourColor.Augment.Local.Straight.Surround
