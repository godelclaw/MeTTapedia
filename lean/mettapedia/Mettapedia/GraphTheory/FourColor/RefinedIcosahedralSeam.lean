import Mettapedia.GraphTheory.FourColor.RefinedIcosahedralRow

/-!
# Actual hexagonal seams in the refined belt

The six facial steps are computed from the literal rows and rungs. The
first three reach the next row, so no return at a proper divisor of six is
possible. The resulting initial seam feeds the existing all-width
two-row reduction. Spherical, bridgeless and short-face ambient geometry
remain explicit in that reduction consumer.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedIcosahedralSeam

open RefinedIcosahedralBelt RefinedIcosahedralRow
open GoertzelV24HexFaceRungType GoertzelV24TwoEdgeCutMinimality

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ} [NeZero k]

abbrev a (r : Fin k) (c : Fin (5*k)) := rowA (column c).1 r (column c).2
abbrev b (r : Fin k) (c : Fin (5*k)) := rowB (column c).1 r (column c).2

theorem phi_rung (r : Fin k) (c : Fin (5*k)) (h : r.val+1 < k) :
    (map k).phi (dart (b r c) (outSide r (column c).2)) =
      dart (a ⟨r.val+1,h⟩ c) 0 := by
  rw [RotationSystem.phi_apply]
  change (map k).rho (TriangularRefinement.flip coarse _) = _
  rw [row_rung _ _ _ h]
  rfl

theorem phi_left (r : Fin k) (c : Fin (5*k)) :
    (map k).phi (dart (a r c) 0) =
      dart (b r (c-1)) (pairSide r (column (c-1)).2) := by
  rw [RotationSystem.phi_apply,row_left]
  change dart (b r (c-1)) (nextSide r (column (c-1)).2+1) = _
  rw [b_rotation_pair]

theorem phi_pair_B (r : Fin k) (c : Fin (5*k)) :
    (map k).phi (dart (b r c) (pairSide r (column c).2)) = dart (a r c) 2 := by
  rw [RotationSystem.phi_apply,row_pair_reverse]
  rfl

theorem phi_rung_back (r : Fin k) (c : Fin (5*k)) (h : r.val+1 < k) :
    (map k).phi (dart (a ⟨r.val+1,h⟩ c) 2) =
      dart (b r c) (nextSide r (column c).2) := by
  have flipback := congrArg (TriangularRefinement.flip coarse)
    (row_rung (column c).1 r (column c).2 h)
  rw [TriangularRefinement.flip_involutive] at flipback
  rw [RotationSystem.phi_apply]
  change (map k).rho (TriangularRefinement.flip coarse _) = _
  rw [← flipback]
  change dart (b r c) (outSide r (column c).2+1) = _
  rw [b_rotation_next]

theorem phi_next (r : Fin k) (c : Fin (5*k)) :
    (map k).phi (dart (b r c) (nextSide r (column c).2)) = dart (a r (c+1)) 1 := by
  rw [RotationSystem.phi_apply]
  change (map k).rho (TriangularRefinement.flip coarse _) = _
  rw [row_next,column_next]
  rfl

theorem phi_pair_A (r : Fin k) (c : Fin (5*k)) :
    (map k).phi (dart (a r c) 1) = dart (b r c) (outSide r (column c).2) := by
  rw [RotationSystem.phi_apply]
  change (map k).rho (TriangularRefinement.flip coarse _) = _
  rw [row_pair]
  change dart (b r c) (pairSide r (column c).2+1) = _
  rw [b_rotation_output]

theorem six_steps (r : Fin k) (c : Fin (5*k)) (h : r.val+1 < k) :
    ((map k).phi ^ 6) (dart (b r c) (outSide r (column c).2)) =
      dart (b r c) (outSide r (column c).2) := by
  simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
  rw [phi_rung _ _ h,phi_left,phi_pair_B,phi_rung_back _ _ h,phi_next,
    sub_add_cancel,phi_pair_A]

theorem three_steps (r : Fin k) (c : Fin (5*k)) (h : r.val+1 < k) :
    ((map k).phi ^ 3) (dart (b r c) (outSide r (column c).2)) =
      dart (a ⟨r.val+1,h⟩ (c-1)) 2 := by
  simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
  rw [phi_rung _ _ h,phi_left,phi_pair_B]

/-- The facial orbit has exactly six darts, rather than only dividing six. -/
theorem hexagonal_face (r : Fin k) (c : Fin (5*k)) (h : r.val+1 < k) :
    ((map k).faceOrbit (dart (b r c) (outSide r (column c).2))).card = 6 := by
  let d : (map k).D := dart (b r c) (outSide r (column c).2)
  have cycle := faceOrbit_isCycleOn (map k) d
  have mem := (map k).mem_faceOrbit_self d
  have divisible : ((map k).faceOrbit d).card ∣ 6 :=
    (cycle.pow_apply_eq mem).mp (six_steps r c h)
  have positive : 0 < ((map k).faceOrbit d).card := Finset.card_pos.mpr ⟨d,mem⟩
  have bounded : ((map k).faceOrbit d).card ≤ 6 := Nat.le_of_dvd (by decide) divisible
  have closed := cycle.pow_card_apply mem
  interval_cases hc : ((map k).faceOrbit d).card
  · simp only [pow_one,d] at closed
    rw [phi_rung r c h] at closed
    have bad := congrArg (fun d : FineDart k => (decode (d.1,d.2.1)).2.1.val) closed
    simp only [a,b,dart,Prod.eta,decode_rowA,decode_rowB] at bad
    change r.val+1 = r.val at bad
    omega
  · simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply,d] at closed
    rw [phi_rung r c h,phi_left] at closed
    have bad := congrArg (fun d : FineDart k => (decode (d.1,d.2.1)).2.1.val) closed
    simp only [b,dart,Prod.eta,decode_rowB] at bad
    change r.val+1 = r.val at bad
    omega
  · change ((map k).phi ^ 3) (dart (b r c) (outSide r (column c).2)) = d at closed
    rw [three_steps r c h] at closed
    have bad := congrArg (fun d : FineDart k => (decode (d.1,d.2.1)).2.1.val) closed
    simp only [a,b,dart,d,Prod.eta,decode_rowA,decode_rowB] at bad
    change r.val+1 = r.val at bad
    omega
  · norm_num [hc] at divisible
  · norm_num [hc] at divisible
  · rfl

theorem initial_hexagonal (hk : 2 ≤ k) : (RefinedIcosahedralRow.row hk).HexagonalSeam := by
  intro i
  change ((map k).faceOrbit (RefinedIcosahedralRow.cut.dart (.inr (.inr i)))).card = 6
  rw [cut_output]
  exact hexagonal_face 0 (-i-1) (by simp; omega)


/-- Global end-face geometry required by the existing wiring law. -/
abbrev ShortFaces := ∀ d : (map k).D,
  ((map k).faceOrbit d).card = 5 ∨ ((map k).faceOrbit d).card = 6

abbrev initialSlab (hk : 2 ≤ k) (short : ShortFaces (k := k)) :=
  (RefinedIcosahedralRow.row hk).twoRowSlab (TriangularRefinement.map_cubic3 coarse)
    (row_rotation hk) (initial_hexagonal hk)
    ((RefinedIcosahedralRow.row hk).collarShortFaces_of_all short)

abbrev initialWiring (hk : 2 ≤ k) (short : ShortFaces (k := k))
    (ambient : BridgelessSphericalCubicMapData (map k)) :=
  (initialSlab hk short).wireTwoShores
    ((RefinedIcosahedralRow.row hk).twoRowSlab_rotation
      (TriangularRefinement.map_cubic3 coarse) (row_rotation hk) (initial_hexagonal hk)
      ((RefinedIcosahedralRow.row hk).collarShortFaces_of_all short))
    ((RefinedIcosahedralRow.row hk).twoRowSlab_short_end_faces
      (TriangularRefinement.map_cubic3 coarse) (row_rotation hk) (initial_hexagonal hk)
      ((RefinedIcosahedralRow.row hk).collarShortFaces_of_all short) short)
    ambient.primalConnected

/-- At belt width `5*k`, the literal two-row deletion removes `20*k` vertices. -/
theorem initial_vertex_loss (hk : 2 ≤ k) (short : ShortFaces (k := k)) :
    Fintype.card (FineVertex k) =
      Fintype.card {v : FineVertex k // (initialSlab hk short).outsideKeep v} + 20*k := by
  simpa only [← Nat.mul_assoc] using (initialSlab hk short).wire_vertex_loss

/-- Every specified smaller colouring reconstructs, with pointwise readback
on all retained exterior darts. No recolouring search is repeated. -/
theorem every_smaller_input (hk : 2 ≤ k) (short : ShortFaces (k := k))
    (ambient : BridgelessSphericalCubicMapData (map k))
    (c : ((initialSlab hk short).wireShortened (initialWiring hk short ambient)).EdgeColoring
      Color)
    (hc : ((initialSlab hk short).wireShortened (initialWiring hk short ambient)).IsTaitEdgeColoring c) :
    ∃ result : (map k).EdgeColoring Color,
      (map k).IsTaitEdgeColoring result ∧
      ∀ d, result ((map k).edgeOf ((initialSlab hk short).exteriorDart
        (GoertzelV24OpenTangleComposition.OpenTangleData.boundaryReindexDartEquiv
          (initialSlab hk short).outsideBoundaryEquiv d))) =
        c (((initialSlab hk short).wireShortened (initialWiring hk short ambient)).edgeOf d) := by
  exact (initialSlab hk short).wire_reconstruct (by omega)
    (initialWiring hk short ambient) c hc

/-- Initial occurrence and its hexagonal successor are independently
derived. The ambient class and short end faces are the remaining inputs. -/
theorem initial_reduction (hk : 2 ≤ k)
    (ambient : BridgelessSphericalCubicMapData (map k))
    (short : ∀ d : (map k).D,
      ((map k).faceOrbit d).card = 5 ∨ ((map k).faceOrbit d).card = 6) :
    let S := RefinedIcosahedralRow.row hk
    let hC := TriangularRefinement.map_cubic3 coarse
    let hS := row_rotation hk
    let hh := initial_hexagonal hk
    let hs := S.collarShortFaces_of_all short
    let U := S.twoRowSlab hC hS hh hs
    let H := U.wireTwoShores (S.twoRowSlab_rotation hC hS hh hs)
      (S.twoRowSlab_short_end_faces hC hS hh hs short) ambient.primalConnected
    Fintype.card {v : FineVertex k // U.outsideKeep v} < Fintype.card (FineVertex k) ∧
      BridgelessSphericalCubicMapData (U.wireShortened H) ∧
      (RotationSystemTaitColorable (U.wireShortened H) → RotationSystemTaitColorable (map k)) := by
  exact (RefinedIcosahedralRow.row hk).constructed_two_row_reduction
    (TriangularRefinement.map_cubic3 coarse) (row_rotation hk) (initial_hexagonal hk)
    ((RefinedIcosahedralRow.row hk).collarShortFaces_of_all short) short
    (by omega) ambient

end
end Mettapedia.GraphTheory.FourColor.RefinedIcosahedralSeam
