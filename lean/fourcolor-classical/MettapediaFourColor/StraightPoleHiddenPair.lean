import MettapediaFourColor.StraightPoleCrossPair

/-!
# The two available places behind a large neighbour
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

include geo

/-- In a hexagonal link, two nonadjacent sites away from a occupy
positions two and four. They identify both the common middle and
the side next to the first one. -/
theorem hidden_pair {z a : W} (dz : G.degree z = 6)
    (za : G.Adj z a) (zp : G.Adj z p) (zq : G.Adj z q)
    (ap : a ≠ p) (aq : a ≠ q) (ne : p ≠ q)
    (mp : ¬G.Adj a p) (mq : ¬G.Adj a q) (miss : ¬G.Adj p q) :
    ∃ r d, G.Adj z r ∧ G.Adj p r ∧ G.Adj q r ∧ ¬G.Adj a r ∧
      G.Adj z d ∧ G.Adj p d ∧ G.Adj a d ∧ ¬G.Adj r d ∧
      ∀ t, G.Adj z t → G.Adj p t → G.Adj q t → t = r := by
  let e : G.Dart := ⟨(z,a),za⟩
  let N := @WheelNeighborhood.next 6 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  have cyc := WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 6)
    dz (by decide) geo.triangle_facial
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dz zp
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dz zq
  have rule : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → i ≠ j → ¬C 0 i → ¬C 0 j → ¬C i j →
      C i 3 ∧ C j 3 ∧ ¬C 0 3 ∧ (∃ k, C i k ∧ C 0 k ∧ ¬C 3 k) ∧
      ∀ k, C i k → C j k → k = 3 := by
    unfold C N
    decide +kernel
  obtain ⟨ir,jr,ar,⟨k,id,ad,rd⟩,uni⟩ := rule i j
    (by rintro rfl; exact ap rfl) (by rintro rfl; exact aq rfl)
    (fun s => ne (s ▸ rfl)) (fun s => mp ((cyc _ _).mpr s))
    (fun s => mq ((cyc _ _).mpr s)) (fun s => miss ((cyc _ _).mpr s))
  refine ⟨_,_,WheelNeighborhood.adjacent R e (3 : Fin 6),(cyc _ _).mpr ir,
    (cyc _ _).mpr jr,fun t => ar ((cyc 0 3).mp t),WheelNeighborhood.adjacent R e k,
    (cyc _ _).mpr id,(cyc _ _).mpr ad,fun t => rd ((cyc _ _).mp t),?_⟩
  intro t zt pt qt
  obtain ⟨l,rfl⟩ := WheelNeighborhood.covers R e geo.cyclic (n := 6) dz zt
  rw [uni l ((cyc _ _).mp pt) ((cyc _ _).mp qt)]

end
end FourColor.Augment.Local.Straight.Surround
