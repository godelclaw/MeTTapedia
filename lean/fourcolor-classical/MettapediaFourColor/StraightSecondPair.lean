import MettapediaFourColor.StraightSecondRing

/-!
# Three distinct large faces and a pair close to the same pentagon
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W]

/-- At least three distinct witnesses at distance exactly two. -/
theorem third (geo : WheelGeometricDomain.Data R) (cover : Covered G)
    (five : G.degree x = 5) (bare : ¬Touch G x) (a b : W) :
    ∃ z, Two G x z ∧ z ≠ a ∧ z ≠ b := by
  obtain ⟨z,t,d,_⟩ := ring geo cover five bare
  by_contra! h
  have two (i) : z i = a ∨ z i = b := or_iff_not_imp_left.mpr (h _ (t i))
  have force (i) : z i = a ↔ z (i+2) ≠ a := by
    constructor
    · exact fun e f => d i (e.trans f.symm)
    intro ne
    exact (two i).resolve_right (fun e => d i (e.trans ((two _).resolve_left ne).symm))
  have pair (i) : z i = a ↔ z (i+2+2) = a :=
    (force i).trans ((not_congr (force (i+2))).trans not_not)
  have f : z 0 = a ↔ z 3 = a := (pair 0).trans (pair 4)
  exact iff_not_self (f.trans (force 3) : z 0 = a ↔ ¬z 0 = a)

def Near (G : SimpleGraph W) [G.LocallyFinite] (x z : W) :=
  7 ≤ G.degree z ∧ (G.Adj x z ∨ ∃ u, G.Adj x u ∧ G.Adj u z)

def Close (G : SimpleGraph W) [G.LocallyFinite] (x : W) :=
  ∃ a b, Near G x a ∧ Near G x b ∧ a ≠ b ∧ ∃ w : G.Walk a b, w.length ≤ 3

omit [Finite W] in
theorem Two.near {z : W} (h : Two G x z) : Near G x z :=
  ⟨h.1,.inr h.2.2.2⟩

theorem close_bare (geo : WheelGeometricDomain.Data R) (cover : Covered G)
    (five : G.degree x = 5) (bare : ¬Touch G x) : Close G x := by
  obtain ⟨z,t,d,adj⟩ := ring geo cover five bare
  have change : ∃ i, z i ≠ z (i+1) := by
    by_contra! h
    exact d 0 ((h 0).trans (h 1))
  obtain ⟨i,ne⟩ := change
  obtain ⟨u,v,e,f,h⟩ := adj i
  exact ⟨_,_,(t i).near,(t _).near,ne,.cons e (.cons f (.cons h .nil)),by simp⟩

theorem close_touch (geo : WheelGeometricDomain.Data R) (cover : Covered G)
    (five : G.degree x = 5) (touch : Touch G x) : Close G x := by
  obtain ⟨a,link,big⟩ := touch
  let d : G.Dart := ⟨(x,a),link⟩
  let u := WheelNeighborhood.neighbor R d (2 : Fin 5)
  have e : G.Adj x u := WheelNeighborhood.adjacent R d _
  have far : ¬G.Adj a u := by
    intro h
    have l := (WheelNeighborhood.rim_adj_iff R d geo.triangular geo.cyclic (n := 5)
      five (by decide) geo.triangle_facial 0 2).mp h
    exact absurd l (by decide +kernel)
  have ma : Near G x a := ⟨big,.inl link⟩
  by_cases sm : G.degree u ≤ 6
  · obtain ⟨b,t,bd⟩ := cover five e sm
    have ne : a ≠ b := fun eq => far (eq.symm ▸ t.symm)
    exact ⟨a,b,ma,⟨bd,.inr ⟨u,e,t⟩⟩,ne,.cons link.symm (.cons e (.cons t .nil)),by simp⟩
  have ne : a ≠ u := fun h =>
    (show (0 : Fin 5) ≠ 2 by decide) (WheelNeighborhood.neighbor_injective R d geo.cyclic
      (n := 5) five (by decide) (a₁ := 0) (a₂ := 2) h)
  exact ⟨a,u,ma,⟨Nat.lt_of_not_ge sm,.inl e⟩,ne,.cons link.symm (.cons e .nil),by simp⟩

theorem close (geo : WheelGeometricDomain.Data R) (cover : Covered G)
    (five : G.degree x = 5) : Close G x := by
  by_cases h : Touch G x
  · exact close_touch geo cover five h
  exact close_bare geo cover five h

end
end FourColor.Augment.Local.Straight.Surround
