import MettapediaFourColor.CappedBandEdges

/-!
# Strict native band shortening with arbitrary fixed caps

Both source and target spherical geometries are constructed from the
same original disk caps. A full column period makes the noncollapsing
fold fix both interfaces, so every complete smaller colouring pulls back
over every source edge. Actual dart decrease is computed independently.
-/
namespace FourColor.CappedBand
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {I : Type*} {V E : Bool → Type*}
  [Fintype I] [DecidableEq I]
  [∀ side, Fintype (V side)] [∀ side, DecidableEq (V side)]
  [∀ side, Fintype (E side)] [∀ side, DecidableEq (E side)]
  (c : Perm I) (R : ∀ side, RotationSystem (V side) (E side))
  (caps : ∀ side, Cap (R side) (capStep c side)) (root : I)
  (noFixed : ∀ i, c i ≠ i) (k p : ℕ)

def map : Vertex (k+2*p) V I → Vertex k V I
  | .inl cap => .inl cap
  | .inr (r,i) =>
      let w := CyclicBandFold.map c k p (⟨r.val+1,by have bound := r.isLt; omega⟩,i)
      rowVertex c R caps k w.1 w.2

@[simp] theorem map_cap (side : Bool) (v : V side) :
    map c R caps k p (.inl ⟨side,v⟩) = .inl ⟨side,v⟩ := rfl

theorem map_row (period : ∀ i, (c^[p]) i = i) (r : Row (k+2*p)) (i : I) :
    map c R caps k p (rowVertex c R caps (k+2*p) r i) =
      rowVertex c R caps k (CyclicBandFold.map c k p (r,i)).1
        (CyclicBandFold.map c k p (r,i)).2 := by
  by_cases zero : r.val = 0
  · have same : r = 0 := Fin.ext zero
    subst r
    rw [row_first,CyclicBandFold.first_fixed,row_first]
    rfl
  · by_cases last : r.val = k+2*p+1
    · have same : r = Fin.last (k+2*p+1) := Fin.ext last
      subst r
      rw [row_last,CyclicBandFold.last_fixed c k p period,row_last]
      rfl
    · let inner : Fin (k+2*p) := ⟨r.val-1,by have bound := r.isLt; omega⟩
      have source : rowVertex c R caps (k+2*p) r i = .inr (inner,i) := by
        simp only [rowVertex,dite_eq_right zero,dite_eq_right last]
        rfl
      rw [source]
      have equal : (⟨inner.val+1,by have bound := inner.isLt; omega⟩ : Row (k+2*p)) = r := by
        apply Fin.ext
        change r.val-1+1 = r.val
        omega
      change rowVertex c R caps k
        (CyclicBandFold.map c k p (⟨inner.val+1,by have bound := inner.isLt; omega⟩,i)).1
        (CyclicBandFold.map c k p (⟨inner.val+1,by have bound := inner.isLt; omega⟩,i)).2 = _
      rw [equal]

theorem image_face_edge (period : ∀ i, (c^[p]) i = i) (d : Dart (I := I) R (k+2*p)) :
    (primal c R caps root noFixed k).Adj
      (map c R caps k p (source c R caps (k+2*p) d))
      (map c R caps k p (source c R caps (k+2*p) (face R (k+2*p) d))) := by
  rcases d with ⟨side,d⟩ | d
  · exact face_adj c R caps root noFixed k (.inl ⟨side,d⟩)
  · change (primal c R caps root noFixed k).Adj
      (map c R caps k p (source c R caps (k+2*p) (.inr d)))
      (map c R caps k p (source c R caps (k+2*p) (.inr ((d.1.1,d.1.2+1),d.2))))
    rw [source_band,source_band,map_row c R caps k p period,map_row c R caps k p period]
    exact (bandHom c R caps root noFixed k).map_adj
      ((CyclicBandFold.hom c noFixed k p).map_adj (band_point_adj c noFixed (k+2*p) d))

def hom (period : ∀ i, (c^[p]) i = i) :
    primal c R caps root noFixed (k+2*p) →g primal c R caps root noFixed k where
  toFun := map c R caps k p
  map_rel' := by
    rintro v w ⟨d,rfl,rfl⟩
    change (primal c R caps root noFixed k).Adj
      (map c R caps k p (source c R caps (k+2*p) d))
      (map c R caps k p (source c R caps (k+2*p) (flip c R caps (k+2*p) d)))
    rw [reverse_source_target]
    exact image_face_edge c R caps root noFixed k p period d

def colouring {α : Type*} (period : ∀ i, (c^[p]) i = i)
    (C : (primal c R caps root noFixed k).Coloring α) :
    (primal c R caps root noFixed (k+2*p)).Coloring α :=
  .mk (fun v => C (map c R caps k p v))
    (fun edge => C.valid ((hom c R caps root noFixed k p period).map_adj edge))

theorem cap_colour {α : Type*} (period : ∀ i, (c^[p]) i = i)
    (C : (primal c R caps root noFixed k).Coloring α) (side : Bool) (v : V side) :
    colouring c R caps root noFixed k p period C (.inl ⟨side,v⟩) = C (.inl ⟨side,v⟩) := rfl

theorem exact_dart_drop :
    Fintype.card (system c R caps k root noFixed).D+12*p*Fintype.card I =
      Fintype.card (system c R caps (k+2*p) root noFixed).D := by
  change Fintype.card (Dart (I := I) R k)+12*p*Fintype.card I =
    Fintype.card (Dart (I := I) R (k+2*p))
  rw [dart_count,dart_count]
  ring

theorem strict_darts (positive : 0 < p) :
    Fintype.card (system c R caps k root noFixed).D <
      Fintype.card (system c R caps (k+2*p) root noFixed).D := by
  have width : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨root⟩
  have count := exact_dart_drop c R caps root noFixed k p
  have drop : 0 < 12*p*Fintype.card I := by positivity
  omega

end
end FourColor.CappedBand
