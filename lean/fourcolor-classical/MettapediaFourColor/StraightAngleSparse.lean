import MettapediaFourColor.StraightAngleTight
import MettapediaFourColor.IndependentThreeColourExtension

/-!
# Removing independent vertices with a subcubic remainder
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

private theorem flank_ne {n : ℕ} :
    ¬ ((0 : Index n)+1 = 0-1+1 ∨ (0 : Index n)-1 = 0+1+1) := by
  rw [sub_add_cancel]
  rintro (t|t)
  · have := congrArg Fin.val t
    simp at this
  have v := congrArg Fin.val (sub_eq_iff_eq_add.mp t)
  simp only [zero_add,Fin.val_zero,Fin.val_add,Fin.val_one, Nat.mod_eq_of_lt
    (by omega : 2 < n+5),Nat.mod_eq_of_lt (by omega : 3 < n+5)] at v
  omega

include geo

theorem no_four {x y z u : W} (xy : G.Adj x y)
    (xz : G.Adj x z) (yz : G.Adj y z) (xu : G.Adj x u) (yu : G.Adj y u) (zu : G.Adj z u) :
    False := by
  let d : G.Dart := ⟨(x,y),xy⟩
  let n := G.degree x - 5
  have num : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (geo.minimum_degree x)).symm
  have edge := petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial
  have flank {w} (a : G.Adj x w) (b : G.Adj y w) :
      w = petal R d ((0 : Index n)-1) ∨ w = petal R d ((0 : Index n)+1) := by
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic (n := n+5) num a
    rcases (edge 0 i).mp b with h|h
    · exact .inr (congrArg (petal R d) h)
    exact .inl (congrArg (petal R d) (eq_sub_iff_add_eq.mpr h.symm))
  rcases flank xz yz with h|h <;> rcases flank xu yu with k|k <;> rw [h,k] at zu
  · exact zu.ne rfl
  · exact flank_ne ((edge _ _).mp zu)
  · exact flank_ne ((edge _ _).mp zu.symm)
  exact zu.ne rfl

/-- Deleting all large vertices leaves at most three incident edges
per retained vertex. No bound on the number of large vertices is used. -/
theorem sparse (sep : ∀ x, 7 ≤ G.degree x → ¬ Touch G x)
    (small : ∀ x, G.degree x ≤ 6 → G.degree x ≤ 3 + largeDegree G x) :
    G.Colorable 4 := by
  let _ := Fintype.ofFinite W
  classical
  let H := {x | 7 ≤ G.degree x}
  let K := G.induce Hᶜ
  have ub (x : ↥(Hᶜ)) : K.degree x ≤ 3 := by
    let j : ↥(Hᶜ) ↪ W := ⟨Subtype.val,Subtype.val_injective⟩
    have sub : (K.neighborFinset x).map j ⊆
        (G.neighborFinset x.val).filter fun z => ¬7 ≤ G.degree z := by
      intro z m
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp m
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        ((K.mem_neighborFinset _ _).mp hw), w.property⟩
    have a := Finset.card_le_card sub
    rw [Finset.card_map,card_neighborFinset_eq_degree] at a
    have b := Finset.card_filter_add_card_filter_not (s := G.neighborFinset x.val)
      (fun z => 7 ≤ G.degree z)
    rw [card_neighborFinset_eq_degree] at b
    have c := small x.val (Nat.le_of_not_gt x.property)
    unfold largeDegree at c
    omega
  have free : K.CliqueFree 4 := by
    intro s hs
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < s.card by rw [hs.card_eq]; decide)
    have size : 1 < ((s.erase x).erase y).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,hy⟩),
        Finset.card_erase_of_mem hx,hs.card_eq]
      decide
    obtain ⟨z,hz,u,hu,nu⟩ := Finset.one_lt_card.mp size
    obtain ⟨zy,zx,hz⟩ := (show z ≠ y ∧ z ≠ x ∧ z ∈ s by simpa only [Finset.mem_erase] using hz)
    obtain ⟨uy,ux,hu⟩ := (show u ≠ y ∧ u ≠ x ∧ u ∈ s by simpa only [Finset.mem_erase] using hu)
    exact no_four geo (x := x.val) (y := y.val) (z := z.val) (u := u.val)
      (hs.isClique hx hy ne) (hs.isClique hx hz zx.symm) (hs.isClique hy hz zy.symm)
      (hs.isClique hx hu ux.symm) (hs.isClique hy hu uy.symm) (hs.isClique hz hu nu)
  obtain ⟨c⟩ := Mettapedia.GraphTheory.SubcubicThreeColouring.colourable K
    (fun x => (degree_instance_independent (G := K) x _ _).trans_le (ub x)) free
  exact ⟨IndependentThreeColourExtension.reconstruct G H
    (fun x hx y hy a => sep x hx ⟨y,a,hy⟩) c⟩

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle
