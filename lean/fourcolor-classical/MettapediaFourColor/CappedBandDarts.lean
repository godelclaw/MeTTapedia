import MettapediaFourColor.CappedBandVertices

/-!
# Native face darts for arbitrary disk caps joined by a triangular band

Cap faces keep their original darts and permutations. Exposed cap darts
pair with the actual extreme band edges; all other edge occurrences keep
their identities. The construction is independent of every colouring.
-/
namespace FourColor.CappedBand
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts TriangularDiskDouble

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} {V E : Bool → Type*}
  [∀ side, Fintype (V side)] [∀ side, DecidableEq (V side)]
  [∀ side, Fintype (E side)] [∀ side, DecidableEq (E side)]
  (c : Perm I) (R : ∀ side, RotationSystem (V side) (E side))
  (caps : ∀ side, Cap (R side) (capStep c side)) (k : ℕ)

abbrev BandDart (k : ℕ) (I : Type*) := ((Bool × Band k) × Fin 3) × I
abbrev Dart := (Σ side, Inner (R side)) ⊕ BandDart k I

def face : Dart (I := I) R k → Dart (I := I) R k
  | .inl ⟨side,d⟩ => .inl ⟨side,innerPhi (R side) d⟩
  | .inr ((kind,q),i) => .inr ((kind,q+1),i)

def flip : Dart (I := I) R k → Dart (I := I) R k
  | .inl ⟨side,d⟩ =>
      if h : exposed (R side) d then
        let i := (caps side).index d h
        if side then .inr (((true,Fin.last k),1),c.symm i)
        else .inr (((false,0),0),i)
      else .inl ⟨side,⟨(R side).alpha d.val,h⟩⟩
  | .inr (((false,r),0),i) =>
      if zero : r.val = 0 then .inl ⟨false,(caps false).seamDart i⟩
      else .inr (((true,previous r zero),1),i)
  | .inr (((false,r),1),i) => .inr (((true,r),2),c.symm i)
  | .inr (((false,r),2),i) => .inr (((true,r),0),i)
  | .inr (((true,r),0),i) => .inr (((false,r),2),i)
  | .inr (((true,r),1),i) =>
      if last : r.val = k then .inl ⟨true,(caps true).seamDart (c i)⟩
      else .inr (((false,next r last),0),i)
  | .inr (((true,r),2),i) => .inr (((false,r),1),c i)

@[simp] theorem flip_left_seam (i : I) :
    flip c R caps k (.inl ⟨false,(caps false).seamDart i⟩) =
      .inr (((false,0),0),i) := by simp [flip]

@[simp] theorem flip_right_seam (i : I) :
    flip c R caps k (.inl ⟨true,(caps true).seamDart i⟩) =
      .inr (((true,Fin.last k),1),c.symm i) := by simp [flip]

theorem flip_flip (d : Dart (I := I) R k) : flip c R caps k (flip c R caps k d) = d := by
  rcases d with ⟨side,d⟩ | ⟨⟨⟨side,r⟩,q⟩,i⟩
  · by_cases h : exposed (R side) d
    · cases side <;> simp [flip,h]
    · have inner : ¬ exposed (R side) (⟨(R side).alpha d.val,h⟩ : Inner (R side)) := by
        change _ ≠ _
        simpa only [(R side).alpha_involutive] using d.property
      rw [flip,dite_eq_right h]
      simp only [flip,dite_eq_right inner]
      apply congrArg Sum.inl
      apply congrArg (Sigma.mk side)
      exact Subtype.ext ((R side).alpha_involutive d.val)
  · cases side <;> fin_cases q
    · by_cases zero : r.val = 0
      · have same := eq_zero_of_val r zero
        subst r
        simp [flip,-Fin.val_eq_zero_iff]
      · simp [flip,zero,previous_not_last,next_previous,-Fin.val_eq_zero_iff]
    · simp [flip]
    · rfl
    · rfl
    · by_cases last : r.val = k
      · have same := eq_last_of_val r last
        subst r
        simp [flip,-Fin.val_eq_zero_iff]
      · have nonzero : (next r last).val ≠ 0 := next_positive r last
        simp [flip,last,nonzero,previous_next,-Fin.val_eq_zero_iff]
    · simp [flip]

def source : Dart (I := I) R k → Vertex k V I
  | .inl ⟨side,d⟩ => .inl ⟨side,(R side).vertOf d.val⟩
  | .inr (((false,r),0),i) => rowVertex c R caps k (lower r) (c i)
  | .inr (((false,r),1),i) => rowVertex c R caps k (lower r) i
  | .inr (((false,r),2),i) => rowVertex c R caps k (upper r) i
  | .inr (((true,r),0),i) => rowVertex c R caps k (lower r) (c i)
  | .inr (((true,r),1),i) => rowVertex c R caps k (upper r) i
  | .inr (((true,r),2),i) => rowVertex c R caps k (upper r) (c i)

include caps in
theorem face_cube (d : Dart (I := I) R k) : face R k (face R k (face R k d)) = d := by
  rcases d with ⟨side,d⟩ | ⟨⟨kind,q⟩,i⟩
  · exact congrArg Sum.inl (congrArg (Sigma.mk side)
      (inner_cube (R side) (caps side).geometry.triangles d))
  · fin_cases q <;> rfl

def alpha : Perm (Dart (I := I) R k) := ⟨flip c R caps k,flip c R caps k,
  flip_flip c R caps k,flip_flip c R caps k⟩

def phi : Perm (Dart (I := I) R k) := ⟨face R k,fun d => face R k (face R k d),
  face_cube c R caps k,face_cube c R caps k⟩

end
end FourColor.CappedBand
