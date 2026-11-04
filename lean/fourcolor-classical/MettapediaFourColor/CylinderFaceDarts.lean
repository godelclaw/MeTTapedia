import MettapediaFourColor.CylinderRowIndices
import MettapediaFourColor.AntiprismDarts

/-!
# Face darts of capped triangular cylinders

Two cap triangles per column and two triangles per band describe the
whole embedded sphere. Face rotation is the three-position cycle. Edge
reversal pairs neighbouring faces, including both end interfaces.
-/

namespace FourColor.CylinderDarts

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor GoertzelV24RotationSpliceConstructor

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

abbrev Kind (k : ℕ) := Bool ⊕ (Bool × Band k)
abbrev Vertex (k : ℕ) (I : Type*) := (Row k × I) ⊕ Bool
abbrev Dart (k : ℕ) (I : Type*) := (Kind k × Fin 3) × I

variable {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (c : Equiv.Perm I)

def source : Dart k I → Vertex k I
  | ((.inl false,0),_) => .inr false
  | ((.inl false,1),i) => .inl (0,i)
  | ((.inl false,2),i) => .inl (0,c i)
  | ((.inl true,0),_) => .inr true
  | ((.inl true,1),i) => .inl (Fin.last (k+1),c i)
  | ((.inl true,2),i) => .inl (Fin.last (k+1),i)
  | ((.inr (false,r),0),i) => .inl (lower r,c i)
  | ((.inr (false,r),1),i) => .inl (lower r,i)
  | ((.inr (false,r),2),i) => .inl (upper r,i)
  | ((.inr (true,r),0),i) => .inl (lower r,c i)
  | ((.inr (true,r),1),i) => .inl (upper r,i)
  | ((.inr (true,r),2),i) => .inl (upper r,c i)

def face (d : Dart k I) : Dart k I := ((d.1.1,d.1.2+1),d.2)

def flip : Dart k I → Dart k I
  | ((.inl false,0),i) => ((.inl false,2),c.symm i)
  | ((.inl false,1),i) => ((.inr (false,0),0),i)
  | ((.inl false,2),i) => ((.inl false,0),c i)
  | ((.inl true,0),i) => ((.inl true,2),c i)
  | ((.inl true,1),i) => ((.inr (true,Fin.last k),1),i)
  | ((.inl true,2),i) => ((.inl true,0),c.symm i)
  | ((.inr (false,r),0),i) =>
      if zero : r.val = 0 then ((.inl false,1),i)
      else ((.inr (true,previous r zero),1),i)
  | ((.inr (false,r),1),i) => ((.inr (true,r),2),c.symm i)
  | ((.inr (false,r),2),i) => ((.inr (true,r),0),i)
  | ((.inr (true,r),0),i) => ((.inr (false,r),2),i)
  | ((.inr (true,r),1),i) =>
      if last : r.val = k then ((.inl true,1),i)
      else ((.inr (false,next r last),0),i)
  | ((.inr (true,r),2),i) => ((.inr (false,r),1),c i)

theorem flip_flip (d : Dart k I) : flip k c (flip k c d) = d := by
  rcases d with ⟨⟨kind,p⟩,i⟩
  rcases kind with cap | ⟨side,r⟩
  · cases cap <;> fin_cases p <;> simp [flip]
  · cases side <;> fin_cases p <;> simp only [flip]
    · split_ifs with zero
      · have equal := eq_zero_of_val r zero
        simp [flip,equal]
      · simp [flip,previous_not_last,next_previous]
    · simp
    · rfl
    · rfl
    · split_ifs with last
      · have equal := eq_last_of_val r last
        simp [flip,equal]
      · have nonzero : next r last ≠ 0 := by
          intro equal
          exact next_positive r last (congrArg Fin.val equal)
        simp [flip,nonzero,previous_next]
    · simp

theorem reverse_source_target (d : Dart k I) : source k c (flip k c d) = source k c (face k d) := by
  rcases d with ⟨⟨kind,p⟩,i⟩
  rcases kind with cap | ⟨side,r⟩
  · cases cap <;> fin_cases p <;> simp [flip,source,face,lower_zero,upper_last]
  · cases side <;> fin_cases p <;> simp only [flip]
    · split_ifs with zero
      · have equal := eq_zero_of_val r zero
        simp [source,face,equal,lower_zero]
      · simp [source,face,upper_previous]
    · simp [source,face]
    · simp [source,face]
    · simp [source,face]
    · split_ifs with last
      · have equal := eq_last_of_val r last
        simp [source,face,equal,upper_last]
      · simp [source,face,lower_next]
    · simp [source,face]

theorem face_cube (d : Dart k I) : face k (face k (face k d)) = d := by
  rcases d with ⟨⟨kind,p⟩,i⟩
  fin_cases p <;> simp [face]

def alpha : Equiv.Perm (Dart k I) := ⟨flip k c,flip k c,flip_flip k c,flip_flip k c⟩

def phi : Equiv.Perm (Dart k I) where
  toFun := face k
  invFun := fun d => face k (face k d)
  left_inv := face_cube k
  right_inv := face_cube k

def rho : Equiv.Perm (Dart k I) := phi k * alpha k c

theorem source_turn (d : Dart k I) : source k c (rho k c d) = source k c d := by
  change source k c (face k (flip k c d)) = _
  rw [← reverse_source_target,flip_flip]

theorem no_self_loops (noFixed : ∀ i, c i ≠ i) (d : Dart k I) :
    source k c d ≠ source k c (flip k c d) := by
  rw [reverse_source_target]
  rcases d with ⟨⟨kind,p⟩,i⟩
  rcases kind with cap | ⟨side,r⟩
  · cases cap <;> fin_cases p <;> simp [source,face,noFixed,Ne.symm (noFixed i)]
  · cases side <;> fin_cases p <;>
      simp [source,face,noFixed,Ne.symm (noFixed i),lower_ne_upper,Ne.symm (lower_ne_upper r)]

def raw (root : I) (noFixed : ∀ i, c i ≠ i) : RewiredDartSystem (Vertex k I) (Dart k I) where
  vertOf := source k c
  alpha := alpha k c
  rho := rho k c
  alpha_involutive := flip_flip k c
  alpha_fixfree d equal := no_self_loops k c noFixed d (congrArg (source k c) equal).symm
  vert_rho := source_turn k c
  outer := ((.inl false,0),root)
  no_self_loops := no_self_loops k c noFixed

def system (root : I) (noFixed : ∀ i, c i ≠ i) :
    RotationSystem (Vertex k I) (raw k c root noFixed).Edge :=
  (raw k c root noFixed).toRotationSystem

theorem native_face (root : I) (noFixed : ∀ i, c i ≠ i) (d : Dart k I) :
    (system k c root noFixed).phi d = face k d := by
  change face k (flip k c (flip k c d)) = _
  rw [flip_flip]

end
end FourColor.CylinderDarts
