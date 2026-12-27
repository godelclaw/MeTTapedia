import MettapediaFourColor.StraightPolePayRun

/-!
# Six units at each bare pentagon
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}


include geo in
theorem six_received (cov : Covered G) (free : NoTriangle G) (hp : BareFive G p) :
    6 ≤ ∑ z ∈ G.neighborFinset p, received G z := by
  have five := hp.1
  obtain ⟨v,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
  let d : G.Dart := ⟨(p,v),e⟩
  let u := fun i : Fin 5 => WheelNeighborhood.neighbor R d i
  have cyc := WheelNeighborhood.rim_adj_iff R d geo.triangular geo.cyclic (n := 5)
    five (by decide) geo.triangle_facial
  have link (i) : G.Adj p (u i) := WheelNeighborhood.adjacent R d i
  have edge (i) : G.Adj (u i) (u (i + 1)) := by
    apply (cyc _ _).mpr
    exact .inl (by fin_cases i <;> rfl)
  let F := fun i => FreeEdge G (u i) (u (i + 1))
  have side (i) (l : F i) (r : F (i + 1)) : AloneAt G p (u (i + 1)) := by
    intro y py zy
    obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic (n := 5) five py
    have idx := (cyc (i + 1) j).mp zy
    have rule : ∀ i j : Fin 5, (j = WheelNeighborhood.next (by decide) (i + 1) ∨
        i + 1 = WheelNeighborhood.next (by decide) j) → j = i ∨ j = i + 1 + 1 := by
      decide +kernel
    rcases rule i j idx with rfl|rfl
    · exact fun a e₁ e₂ => l a e₂ e₁
    exact r
  have h := sum_petals (R := R) (n := 0) d five geo.cyclic (received G)
  change ∑ z ∈ G.neighborFinset p, received G z = _ at h
  rw [h]
  refine pay_run F (fun i => received G (u i)) ?_ ?_ (rim_run geo cov free five hp.2 d rfl)
  · intro i l m r
    rw [show i + 2 = i + 1 + 1 by abel] at r ⊢
    have a := side i l m
    have b := side (i + 1) m r
    exact ⟨consecutive_receives geo cov free hp (link _) (link _) (edge _) a b,
      consecutive_receives geo cov free hp (link _) (link _) (edge _).symm b a⟩
  intro i l r
  have diff : u i ≠ u (i + 1 + 1) := by
    intro eq
    exact (by decide +kernel : ∀ j : Fin 5, j ≠ j + 1 + 1) i
      (WheelNeighborhood.neighbor_injective R d geo.cyclic (n := 5) five (by decide) eq)
  exact between_receives geo cov free hp (link _) (link _) (link _)
    (edge i) (edge (i + 1)) diff l r

end
end FourColor.Augment.Local.Straight.Surround
