import MettapediaFourColor.StraightPoleAlonePair

/-!
# A single incidence crosses a hexagon along its diameter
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

/-- At the site z, p and a are neither adjacent nor separated by one
neighbour in the cyclic list. The edge zt thus has its far face at a
neighbour of a. -/
theorem diameter_site {z a t : W} (sm : G.degree z ≤ 6)
    (pz : G.Adj p z) (pa : p ≠ a) (za : G.Adj z a)
    (apart : ¬G.Adj p a) (alone : ∀ y, G.Adj p y → G.Adj z y → ¬G.Adj y a)
    (pt : G.Adj p t) (zt : G.Adj z t) :
    G.degree z = 6 ∧ (∃ y, G.Adj z y ∧ G.Adj t y ∧ y ≠ p) ∧
      ∀ y, G.Adj z y → G.Adj t y → y ≠ p → G.Adj y a := by
  let d : G.Dart := ⟨(z,p),pz.symm⟩
  have lo := geo.minimum_degree z
  have gap (n : ℕ) (dz : G.degree z = n) (pos : 2 ≤ n) :
      ∃ i : Fin n, WheelNeighborhood.neighbor R d i = a ∧ i ≠ ⟨0,Nat.lt_of_lt_of_le (by decide : 0 < 2) pos⟩ ∧
      ¬G.Adj p (WheelNeighborhood.neighbor R d i) ∧
      ∀ j : Fin n, G.Adj p (WheelNeighborhood.neighbor R d j) →
        ¬G.Adj (WheelNeighborhood.neighbor R d j) (WheelNeighborhood.neighbor R d i) := by
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n) dz za
    refine ⟨i,rfl,?_,apart,?_⟩
    · rintro rfl
      exact pa rfl
    intro j py ya
    exact alone _ py (WheelNeighborhood.adjacent R d j) ya
  have six : G.degree z = 6 := by
    by_contra miss
    have dz : G.degree z = 5 := by omega
    obtain ⟨i,_,ne,na,m⟩ := gap 5 dz (by decide)
    have cyc := WheelNeighborhood.rim_adj_iff R d geo.triangular geo.cyclic (n := 5)
      dz (by decide) geo.triangle_facial
    let N := @WheelNeighborhood.next 5 (by decide)
    let C := fun i j => j = N i ∨ i = N j
    have rule : ∀ i : Fin 5, i ≠ 0 → ¬C 0 i → ∃ j, C 0 j ∧ C j i := by
      unfold C N
      decide +kernel
    obtain ⟨j,l,r⟩ := rule i ne (fun h => na ((cyc _ _).mpr h))
    exact m j ((cyc _ _).mpr l) ((cyc _ _).mpr r)
  obtain ⟨i,rfl,ne,na,m⟩ := gap 6 six (by decide)
  have cyc := WheelNeighborhood.rim_adj_iff R d geo.triangular geo.cyclic (n := 6)
    six (by decide) geo.triangle_facial
  let N := @WheelNeighborhood.next 6 (by decide)
  let C := fun i j => j = N i ∨ i = N j
  have rule : ∀ i : Fin 6, i ≠ 0 → ¬C 0 i → (∀ j, C 0 j → ¬C j i) →
      ∀ j, C 0 j → (∃ k, C j k ∧ k ≠ 0) ∧ (∀ k, C j k → k ≠ 0 → C k i) := by
    unfold C N
    decide +kernel
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic (n := 6) six zt
  obtain ⟨⟨k,c,b⟩,f⟩ := rule i ne (fun h => na ((cyc _ _).mpr h))
    (fun l h g => m l ((cyc 0 l).mpr h) ((cyc l i).mpr g)) j ((cyc 0 j).mp pt)
  have inj := WheelNeighborhood.neighbor_injective R d geo.cyclic (n := 6) six (by decide)
  refine ⟨six,⟨_,WheelNeighborhood.adjacent R d k,(cyc j k).mpr c,?_⟩,?_⟩
  · exact fun h => b (inj (show WheelNeighborhood.neighbor R d k =
        WheelNeighborhood.neighbor R d (0 : Fin 6) from h))
  intro y zy ty diff
  obtain ⟨l,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic (n := 6) six zy
  exact (cyc l i).mpr (f l ((cyc _ _).mp ty) (fun e => diff (e ▸ rfl)))

end
end FourColor.Augment.Local.Straight.Surround
