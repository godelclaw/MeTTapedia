import MettapediaFourColor.CappedBandFold

/-!
# Shortening any row pair by compensating the far cap attachment

The target's right disk is reindexed by the inverse column shift. The
original cap vertices, all cap edges and every complete cap colour stay
fixed. Thus no full-turn period or cap symmetry is needed. Both native
spherical maps come from the same independently admitted disk geometries.
-/
namespace FourColor.CappedBandTwist
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts CappedBand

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
  (caps : ∀ side, Cap (R side) (capStep c side))

def twisted (p : ℕ) : ∀ side, Cap (R side) (capStep c side)
  | false => caps false
  | true => (caps true).reindex (capStep c true) (c^p).symm (by
      intro i
      change (((c^p)⁻¹*c⁻¹) i) = ((c⁻¹*(c^p)⁻¹) i)
      exact congrArg (fun f : Perm I => f i)
        ((Commute.pow_self c p).inv_left.inv_right.eq))

def map (k p : ℕ) : Vertex (k+2*p) V I → Vertex k V I
  | .inl cap => .inl cap
  | .inr (r,i) =>
      let w := CyclicBandFold.map c k p (⟨r.val+1,by have bound := r.isLt; omega⟩,i)
      rowVertex c R (twisted c R caps p) k w.1 w.2

theorem map_row (k p : ℕ) (r : Row (k+2*p)) (i : I) :
    map c R caps k p (rowVertex c R caps (k+2*p) r i) =
      rowVertex c R (twisted c R caps p) k (CyclicBandFold.map c k p (r,i)).1
        (CyclicBandFold.map c k p (r,i)).2 := by
  by_cases zero : r.val = 0
  · have same : r = 0 := Fin.ext zero
    subst r
    rw [row_first,CyclicBandFold.first_fixed,row_first]
    rfl
  · by_cases last : r.val = k+2*p+1
    · have same : r = Fin.last (k+2*p+1) := Fin.ext last
      subst r
      rw [row_last,CyclicBandFold.last_image,row_last]
      change (Sum.inl ⟨true,(caps true).port i⟩ : Vertex k V I) =
        Sum.inl ⟨true,(caps true).port ((c^p).symm ((c^[p]) i))⟩
      simp only [Perm.iterate_eq_pow,Equiv.symm_apply_apply]
    · let inner : Fin (k+2*p) := ⟨r.val-1,by have bound := r.isLt; omega⟩
      have source : rowVertex c R caps (k+2*p) r i = .inr (inner,i) := by
        simp only [rowVertex,dite_eq_right zero,dite_eq_right last]
        rfl
      rw [source]
      have equal : (⟨inner.val+1,by have bound := inner.isLt; omega⟩ : Row (k+2*p)) = r := by
        apply Fin.ext
        change r.val-1+1 = r.val
        omega
      change rowVertex c R (twisted c R caps p) k
        (CyclicBandFold.map c k p (⟨inner.val+1,by have bound := inner.isLt; omega⟩,i)).1
        (CyclicBandFold.map c k p (⟨inner.val+1,by have bound := inner.isLt; omega⟩,i)).2 = _
      rw [equal]

variable (root : I) (noFixed : ∀ i, c i ≠ i) (k p : ℕ)

theorem target_geometry : EulerianSphere.Geometry
    (system c R (twisted c R caps p) k root noFixed) :=
  CappedBand.geometry c R (twisted c R caps p) k root noFixed

theorem image_face_edge (d : Dart (I := I) R (k+2*p)) :
    (primal c R (twisted c R caps p) root noFixed k).Adj
      (map c R caps k p (source c R caps (k+2*p) d))
      (map c R caps k p (source c R caps (k+2*p) (face R (k+2*p) d))) := by
  rcases d with ⟨side,d⟩ | d
  · exact face_adj c R (twisted c R caps p) root noFixed k (.inl ⟨side,d⟩)
  · change (primal c R (twisted c R caps p) root noFixed k).Adj
      (map c R caps k p (source c R caps (k+2*p) (.inr d)))
      (map c R caps k p (source c R caps (k+2*p) (.inr ((d.1.1,d.1.2+1),d.2))))
    rw [source_band,source_band,map_row,map_row]
    exact (bandHom c R (twisted c R caps p) root noFixed k).map_adj
      ((CyclicBandFold.hom c noFixed k p).map_adj (band_point_adj c noFixed (k+2*p) d))

def hom : primal c R caps root noFixed (k+2*p) →g
    primal c R (twisted c R caps p) root noFixed k where
  toFun := map c R caps k p
  map_rel' := by
    rintro v w ⟨d,rfl,rfl⟩
    change (primal c R (twisted c R caps p) root noFixed k).Adj
      (map c R caps k p (source c R caps (k+2*p) d))
      (map c R caps k p (source c R caps (k+2*p) (flip c R caps (k+2*p) d)))
    rw [CappedBand.reverse_source_target]
    exact image_face_edge c R caps root noFixed k p d

def colouring {α : Type*}
    (C : (primal c R (twisted c R caps p) root noFixed k).Coloring α) :
    (primal c R caps root noFixed (k+2*p)).Coloring α :=
  .mk (fun v => C (map c R caps k p v))
    (fun edge => C.valid ((hom c R caps root noFixed k p).map_adj edge))

theorem cap_colour {α : Type*}
    (C : (primal c R (twisted c R caps p) root noFixed k).Coloring α)
    (side : Bool) (v : V side) :
    colouring c R caps root noFixed k p C (.inl ⟨side,v⟩) = C (.inl ⟨side,v⟩) := rfl

theorem exact_dart_drop :
    Fintype.card (system c R (twisted c R caps p) k root noFixed).D+12*p*Fintype.card I =
      Fintype.card (system c R caps (k+2*p) root noFixed).D := by
  change Fintype.card (Dart (I := I) R k)+12*p*Fintype.card I =
    Fintype.card (Dart (I := I) R (k+2*p))
  rw [dart_count,dart_count]
  ring

theorem strict_darts (positive : 0 < p) :
    Fintype.card (system c R (twisted c R caps p) k root noFixed).D <
      Fintype.card (system c R caps (k+2*p) root noFixed).D := by
  have width : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨root⟩
  have count := exact_dart_drop c R caps root noFixed k p
  have drop : 0 < 12*p*Fintype.card I := by positivity
  omega

end
end FourColor.CappedBandTwist
