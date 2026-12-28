import MettapediaFourColor.StraightPoleFreeRun

/-!
# Adjacent spokes which cannot share a large endpoint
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

/-- No large neighbour of z sees a second site next to z on the rim of p. -/
def AloneAt (G : SimpleGraph W) [G.LocallyFinite] (p z : W) :=
  ∀ y, G.Adj p y → G.Adj z y → FreeEdge G z y

include geo in
theorem alone_of_run (five : G.degree p = 5) (d : G.Dart) (hx : d.fst = p)
    (run : let u := fun i : Fin 5 => WheelNeighborhood.neighbor R d i
           let F := fun i => FreeEdge G (u i) (u (i + 1))
           ∃ i, F i ∧ F (i + 1) ∧ F (i + 2)) :
    ∃ z t, G.Adj p z ∧ G.Adj p t ∧ G.Adj z t ∧ AloneAt G p z ∧ AloneAt G p t := by
  subst p
  let u := fun i : Fin 5 => WheelNeighborhood.neighbor R d i
  have cyc := WheelNeighborhood.rim_adj_iff R d geo.triangular geo.cyclic (n := 5)
    five (by decide) geo.triangle_facial
  have link (i) : G.Adj d.fst (u i) := WheelNeighborhood.adjacent R d i
  let F := fun i => FreeEdge G (u i) (u (i + 1))
  have side (i) (l : F i) (r : F (i + 1)) : AloneAt G d.fst (u (i + 1)) := by
    intro y py zy
    obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic (n := 5) five py
    have idx := (cyc (i + 1) j).mp zy
    have rule : ∀ i j : Fin 5, (j = WheelNeighborhood.next (by decide) (i + 1) ∨
        i + 1 = WheelNeighborhood.next (by decide) j) → j = i ∨ j = i + 1 + 1 := by
      decide +kernel
    rcases rule i j idx with rfl|rfl
    · exact fun a e₁ e₂ => l a e₂ e₁
    exact r
  obtain ⟨i,l,m,r⟩ := run
  change F (i + 2) at r
  rw [show i + 2 = i + 1 + 1 by abel] at r
  refine ⟨_,_,link _,link _,?_,side i l m,side (i + 1) m r⟩
  exact (cyc _ _).mpr (.inl (by fin_cases i <;> rfl))

include geo in
theorem alone_pair (cover : Covered G) (free : NoTriangle G)
    (five : G.degree p = 5) (bare : ¬Touch G p) :
    ∃ z t, G.Adj p z ∧ G.Adj p t ∧ G.Adj z t ∧ AloneAt G p z ∧ AloneAt G p t := by
  obtain ⟨v,e⟩ := (G.degree_pos_iff_exists_adj p).mp (by omega)
  let d : G.Dart := ⟨(p,v),e⟩
  exact alone_of_run geo five d rfl (rim_run geo cover free five bare d rfl)

end
end FourColor.Augment.Local.Straight.Surround
