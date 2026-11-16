import MettapediaFourColor.CappedBandDarts

/-!
# The actual loopless triangular rotation for arbitrary capped bands

Each paired dart has the reversed ordered endpoints, including both
cap interfaces. Thus the face-based construction gives a genuine native
rotation system. Its spherical Euler balance and connectedness are proved
separately, rather than assumed as properties of the output.
-/
namespace FourColor.CappedBand
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts TriangularDiskDouble
open GoertzelV24RotationSpliceConstructor

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {I : Type*} {V E : Bool → Type*}
  [∀ side, Fintype (V side)] [∀ side, DecidableEq (V side)]
  [∀ side, Fintype (E side)] [∀ side, DecidableEq (E side)]
  (c : Perm I) (R : ∀ side, RotationSystem (V side) (E side))
  (caps : ∀ side, Cap (R side) (capStep c side)) (k : ℕ)

theorem reverse_source_target (d : Dart (I := I) R k) :
    source c R caps k (flip c R caps k d) = source c R caps k (face R k d) := by
  rcases d with ⟨side,d⟩ | ⟨⟨⟨side,r⟩,q⟩,i⟩
  · by_cases h : exposed (R side) d
    · have same := (caps side).seamDart_index d h
      have sources := (caps side).target_seam ((caps side).index d h)
      rw [same] at sources
      cases side
      · simp only [flip,dite_eq_left h,Bool.false_eq_true,ite_false,source,
          lower_zero,row_first,face,phi_val,source_phi]
        exact congrArg Sum.inl (congrArg (Sigma.mk false) sources.symm)
      · simp only [flip,dite_eq_left h,ite_true,source,upper_last,row_last,
          face,phi_val,source_phi]
        exact congrArg Sum.inl (congrArg (Sigma.mk true) sources.symm)
    · simp only [flip,dite_eq_right h,source,face,phi_val,source_phi]
  · cases side <;> fin_cases q
    · by_cases zero : r.val = 0
      · have same := eq_zero_of_val r zero
        subst r
        simp [flip,source,face,lower_zero]
      · simp [flip,zero,source,face,upper_previous]
    · simp [flip,source,face]
    · rfl
    · rfl
    · by_cases last : r.val = k
      · have same := eq_last_of_val r last
        subst r
        simp [flip,source,face,upper_last]
      · simp [flip,last,source,face,lower_next]
    · simp [flip,source,face]

def bandPoint : BandDart k I → Row k × I
  | (((false,r),0),i) => (lower r,c i)
  | (((false,r),1),i) => (lower r,i)
  | (((false,r),2),i) => (upper r,i)
  | (((true,r),0),i) => (lower r,c i)
  | (((true,r),1),i) => (upper r,i)
  | (((true,r),2),i) => (upper r,c i)

theorem source_band (d : BandDart k I) :
    source c R caps k (.inr d) = rowVertex c R caps k
      (bandPoint c k d).1 (bandPoint c k d).2 := by
  rcases d with ⟨⟨⟨side,r⟩,q⟩,i⟩
  cases side <;> fin_cases q <;> rfl

theorem band_point_distinct (noFixed : ∀ i, c i ≠ i) (d : BandDart k I) :
    bandPoint c k d ≠ bandPoint c k ((d.1.1,d.1.2+1),d.2) := by
  rcases d with ⟨⟨⟨side,r⟩,q⟩,i⟩
  cases side <;> fin_cases q <;>
    simp [bandPoint,noFixed,Ne.symm (noFixed i),lower_ne_upper,Ne.symm (lower_ne_upper r)]

theorem no_self_loops [Nonempty I] (noFixed : ∀ i, c i ≠ i) (d : Dart (I := I) R k) :
    source c R caps k d ≠ source c R caps k (flip c R caps k d) := by
  rw [reverse_source_target]
  rcases d with ⟨side,d⟩ | d
  · intro same
    have eq : (R side).vertOf d.val = (R side).vertOf ((R side).alpha d.val) := by
      have raw := Sum.inl.inj same
      simpa only [source,face,phi_val,source_phi,Sigma.mk.inj_iff,heq_eq_eq,
        true_and] using raw
    exact (R side).no_self_loops d.val eq
  · change source c R caps k (.inr d) ≠
      source c R caps k (.inr ((d.1.1,d.1.2+1),d.2))
    rw [source_band,source_band]
    exact fun same => band_point_distinct c k noFixed d (row_injective c R caps k same)

def rho : Perm (Dart (I := I) R k) := phi c R caps k * alpha c R caps k

theorem source_turn (d : Dart (I := I) R k) :
    source c R caps k (rho c R caps k d) = source c R caps k d := by
  change source c R caps k (face R k (flip c R caps k d)) = _
  rw [← reverse_source_target,flip_flip]

variable [Fintype I] [DecidableEq I]

def raw (root : I) (noFixed : ∀ i, c i ≠ i) :
    RewiredDartSystem (Vertex k V I) (Dart (I := I) R k) := by
  letI : Nonempty I := ⟨root⟩
  exact {
    vertOf := source c R caps k
    alpha := alpha c R caps k
    rho := rho c R caps k
    alpha_involutive := flip_flip c R caps k
    alpha_fixfree := fun d same => no_self_loops c R caps k noFixed d
      (congrArg (source c R caps k) same).symm
    vert_rho := source_turn c R caps k
    outer := .inr (((false,0),0),root)
    no_self_loops := no_self_loops c R caps k noFixed }

def system (root : I) (noFixed : ∀ i, c i ≠ i) :
    RotationSystem (Vertex k V I) (raw c R caps k root noFixed).Edge :=
  (raw c R caps k root noFixed).toRotationSystem

theorem native_face (root : I) (noFixed : ∀ i, c i ≠ i) (d : Dart (I := I) R k) :
    (system c R caps k root noFixed).phi d = face R k d := by
  change face R k (flip c R caps k (flip c R caps k d)) = _
  rw [flip_flip]

end
end FourColor.CappedBand
