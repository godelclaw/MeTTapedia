import MettapediaFourColor.StraightPoleSpaces

/-!
# A private pentagon charges either a wheel or the high degree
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

def Seven (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  G.degree v = 7 ∧ (∀ t, G.Adj v t → G.degree t ≤ 6) ∧
  ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y ∧ G.degree x = 5 ∧ G.degree y = 5

variable (cov : Covered G) (only : Only G v w) (ap : Apart G v w)
  (no : ¬Fan G v)
include geo cov only ap no

section
omit only ap
variable (wide : FanDistance G v 5) (far : Distant G v)
include wide far

theorem distant_price (high : 7 ≤ G.degree v) (bad : ¬Seven G v) :
    (rim_fives G v).card + 6 ≤ G.degree v := by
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
  have h : Spaced f := spaced_wide geo cov no wide far z near edge
    (petal_injective R d geo.cyclic deg)
  have sub : rim_fives G v ⊆ (Finset.univ.filter f).image z := by
    intro a ha
    obtain ⟨m,s⟩ := Finset.mem_filter.mp ha
    obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n+5) deg
      ((G.mem_neighborFinset _ _).mp m)
    have t : z i = a := hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold f; rwa [t]⟩,t⟩
  have card := (Finset.card_le_card sub).trans Finset.card_image_le
  by_contra! pos
  obtain ⟨eq,i,a,b⟩ := contributing f h (by omega) (by omega)
  exact bad ⟨by omega,fun _ e => far.low e,_,_,near i,near _,edge i,a,b⟩

end

theorem private_price (high : 7 ≤ G.degree v) (bad : ¬Seven G v) :
    (rim_fives G v).card + 6 ≤ G.degree v :=
  distant_price geo cov no only.wide (only.distant ap) high bad

end
end FourColor.Augment.Local.Straight.Surround
