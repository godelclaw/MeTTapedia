import MettapediaFourColor.CyclicBandFold
import MettapediaFourColor.CylinderSimplicity

/-!
# The cyclic fold on actual capped spherical cylinders

The band map is read against every actual face dart, including both end
caps. Spherical geometry comes from the native cylinder rotations. Every
complete smaller colouring lifts, fixing the first row and both poles.
The last row undergoes the explicit cyclic shift; a full period fixes it.
This is a supplied cylindrical family, not universal annulus recognition.
-/
namespace FourColor.CyclicBandNativeFold
open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor EulerianSphere
open GoertzelV24FaceDualConnectedness
open CylinderDarts

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I]
  (c : Perm I) (root : I) (noFixed : ∀ i, c i ≠ i)

abbrev primal (k : ℕ) := rotationPrimalGraph (system k c root noFixed)

theorem face_adj (k : ℕ) (d : Dart k I) :
    (primal c root noFixed k).Adj (source k c d) (source k c (face k d)) := by
  refine ⟨d,rfl,?_⟩
  change source k c (flip k c d) = source k c (face k d)
  exact reverse_source_target k c d

theorem vertical (k : ℕ) (r : Band k) (i : I) :
    (primal c root noFixed k).Adj (.inl (lower r,i)) (.inl (upper r,i)) := by
  simpa [source,face] using face_adj c root noFixed k ((.inr (false,r),1),i)

theorem diagonal (k : ℕ) (r : Band k) (i : I) :
    (primal c root noFixed k).Adj (.inl (lower r,c i)) (.inl (upper r,i)) := by
  simpa [source,face] using face_adj c root noFixed k ((.inr (true,r),0),i)

theorem horizontal (k : ℕ) (r : Row k) (i : I) :
    (primal c root noFixed k).Adj (.inl (r,c i)) (.inl (r,i)) := by
  by_cases last : r.val = k+1
  · have same : r = Fin.last (k+1) := Fin.ext last
    subst r
    simpa [source,face] using face_adj c root noFixed k ((.inl true,1),i)
  · let b : Band k := ⟨r.val,by have bound := r.isLt; omega⟩
    have same : lower b = r := Fin.ext rfl
    rw [← same]
    simpa [source,face] using face_adj c root noFixed k ((.inr (false,b),0),i)

theorem north (k : ℕ) (i : I) :
    (primal c root noFixed k).Adj (.inr false) (.inl (0,i)) := by
  simpa [source,face] using face_adj c root noFixed k ((.inl false,0),i)

theorem south (k : ℕ) (i : I) :
    (primal c root noFixed k).Adj (.inr true) (.inl (Fin.last (k+1),i)) := by
  simpa [source,face] using
    face_adj c root noFixed k ((.inl true,0),c.symm i)

theorem band_rel (k : ℕ) {v w : CyclicBandFold.Vertex k I}
    (edge : CyclicBandFold.rel c k v w) :
    (primal c root noFixed k).Adj (.inl v) (.inl w) := by
  rcases v with ⟨r,i⟩
  rcases w with ⟨s,j⟩
  simp only [CyclicBandFold.rel] at edge
  rcases edge with ⟨same,next⟩ | ⟨next,columns⟩
  · subst s
    subst j
    exact (horizontal c root noFixed k r i).symm
  · let b : Band k := ⟨r.val,by have bound := s.isLt; omega⟩
    have lo : lower b = r := Fin.ext rfl
    have hi : upper b = s := Fin.ext next
    rw [← lo,← hi]
    rcases columns with same | same
    · subst j
      exact vertical c root noFixed k b i
    · subst i
      exact diagonal c root noFixed k b j

def bandHom (k : ℕ) : CyclicBandFold.graph c k →g primal c root noFixed k where
  toFun := Sum.inl
  map_rel' := by
    intro v w edge
    rcases edge with ⟨_,h | h⟩
    · exact band_rel c root noFixed k h
    · exact (band_rel c root noFixed k h).symm

def map (k p : ℕ) : Vertex (k+2*p) I → Vertex k I
  | .inl v => .inl (CyclicBandFold.map c k p v)
  | .inr pole => .inr pole

omit [Fintype I] [DecidableEq I] in
theorem first_fixed (k p : ℕ) (i : I) : map c k p (.inl (0,i)) = .inl (0,i) := by
  rw [map,CyclicBandFold.first_fixed]

omit [Fintype I] [DecidableEq I] in
theorem last_fixed (k p : ℕ) (period : ∀ i, (c^[p]) i = i) (i : I) :
    map c k p (.inl (Fin.last (k+2*p+1),i)) = .inl (Fin.last (k+1),i) := by
  rw [map,CyclicBandFold.last_fixed c k p period]

omit [Fintype I] [DecidableEq I] in
theorem last_image (k p : ℕ) (i : I) :
    map c k p (.inl (Fin.last (k+2*p+1),i)) =
      .inl (Fin.last (k+1),(c^[p]) i) := by
  rw [map,CyclicBandFold.last_image]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem pole_fixed (k p : ℕ) (pole : Bool) :
    map c k p (.inr pole) = .inr pole := rfl

theorem image_rel (k p : ℕ) {v w : CyclicBandFold.Vertex (k+2*p) I}
    (edge : CyclicBandFold.rel c (k+2*p) v w) :
    (primal c root noFixed k).Adj (map c k p (.inl v)) (map c k p (.inl w)) := by
  rcases CyclicBandFold.mapped_rel c k p edge with h | h
  · exact band_rel c root noFixed k h
  · exact (band_rel c root noFixed k h).symm

theorem image_edge (k p : ℕ) (d : Dart (k+2*p) I) :
    (primal c root noFixed k).Adj
      (map c k p (source (k+2*p) c d))
      (map c k p (source (k+2*p) c (face (k+2*p) d))) := by
  have comm (i : I) : (c^[p]) (c i) = c ((c^[p]) i) :=
    (Function.iterate_succ_apply c p i).symm.trans (Function.iterate_succ_apply' c p i)
  rcases d with ⟨⟨kind, q⟩, i⟩
  rcases kind with cap | ⟨side, r⟩
  · cases cap <;> fin_cases q
    · simpa [source,face,first_fixed] using north c root noFixed k i
    · simpa [source,face,first_fixed] using (horizontal c root noFixed k 0 i).symm
    · simpa [source,face,first_fixed] using (north c root noFixed k (c i)).symm
    · simpa [source,face,last_image,comm] using south c root noFixed k (c ((c^[p]) i))
    · simpa [source,face,last_image,comm] using
        horizontal c root noFixed k (Fin.last (k+1)) ((c^[p]) i)
    · simpa [source,face,last_image] using (south c root noFixed k ((c^[p]) i)).symm
  · cases side <;> fin_cases q
    · simpa [source,face] using (image_rel c root noFixed k p
        (v := (lower r,i)) (w := (lower r,c i)) (Or.inl ⟨rfl,rfl⟩)).symm
    · simpa [source,face] using image_rel c root noFixed k p
        (v := (lower r,i)) (w := (upper r,i)) (Or.inr ⟨rfl,Or.inl rfl⟩)
    · simpa [source,face] using (image_rel c root noFixed k p
        (v := (lower r,c i)) (w := (upper r,i)) (Or.inr ⟨rfl,Or.inr rfl⟩)).symm
    · simpa [source,face] using image_rel c root noFixed k p
        (v := (lower r,c i)) (w := (upper r,i)) (Or.inr ⟨rfl,Or.inr rfl⟩)
    · simpa [source,face] using image_rel c root noFixed k p
        (v := (upper r,i)) (w := (upper r,c i)) (Or.inl ⟨rfl,rfl⟩)
    · simpa [source,face] using (image_rel c root noFixed k p
        (v := (lower r,c i)) (w := (upper r,c i)) (Or.inr ⟨rfl,Or.inl rfl⟩)).symm

def hom (k p : ℕ) :
    primal c root noFixed (k+2*p) →g primal c root noFixed k where
  toFun := map c k p
  map_rel' := by
    rintro v w ⟨d,rfl,rfl⟩
    change (primal c root noFixed k).Adj
      (map c k p (source (k+2*p) c d))
      (map c k p (source (k+2*p) c (CylinderDarts.flip (k+2*p) c d)))
    rw [reverse_source_target]
    exact image_edge c root noFixed k p d

def colouring {α : Type*} (k p : ℕ)
    (C : (primal c root noFixed k).Coloring α) :
    (primal c root noFixed (k+2*p)).Coloring α :=
  .mk (fun v => C (map c k p v)) (fun e => C.valid ((hom c root noFixed k p).map_adj e))

theorem exact_dart_drop (k p : ℕ) :
    Fintype.card (system k c root noFixed).D + 12*p*Fintype.card I =
      Fintype.card (system (k+2*p) c root noFixed).D := by
  rw [CylinderDarts.dart_count,CylinderDarts.dart_count]
  ring

theorem strict_darts (k p : ℕ) (positive : 0 < p) :
    Fintype.card (system k c root noFixed).D <
      Fintype.card (system (k+2*p) c root noFixed).D := by
  have nonempty : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨root⟩
  have drop := exact_dart_drop c root noFixed k p
  have cost : 0 < 12*p*Fintype.card I := by positivity
  omega

theorem degrees_five_six (k : ℕ) (width : Fintype.card I = 5 ∨ Fintype.card I = 6)
    (v : Vertex k I) :
    degree (system k c root noFixed) v = 5 ∨ degree (system k c root noFixed) v = 6 := by
  rcases v with ⟨r,i⟩ | pole
  · rw [row_degree]
    split_ifs <;> simp
  · rwa [degree_pole]

theorem first_colour {α : Type*} (k p : ℕ)
    (C : (primal c root noFixed k).Coloring α) (i : I) :
    colouring c root noFixed k p C (.inl (0,i)) = C (.inl (0,i)) := by
  change C (map c k p (.inl (0,i))) = _
  rw [first_fixed]

theorem last_colour {α : Type*} (k p : ℕ) (period : ∀ i, (c^[p]) i = i)
    (C : (primal c root noFixed k).Coloring α) (i : I) :
    colouring c root noFixed k p C (.inl (Fin.last (k+2*p+1),i)) =
      C (.inl (Fin.last (k+1),i)) := by
  change C (map c k p (.inl (Fin.last (k+2*p+1),i))) = _
  rw [last_fixed c k p period]

end
end FourColor.CyclicBandNativeFold
