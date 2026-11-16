import MettapediaFourColor.CappedBandRotation
import Mettapedia.GraphTheory.Hypermap.Connectivity

/-!
# Dart connectedness derived from the two cap geometries

Each cap's inner faces are connected by the disk theorem. Every band
triangle reaches its column's left seam, while the right cap crosses its
own seam into that band. These are paths in the actual new permutations.
-/
namespace FourColor.CappedBand
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts TriangularDiskDouble
open GoertzelV24WordReachability

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {I : Type*} {V E : Bool → Type*} [Fintype I]
  [∀ side, Fintype (V side)] [∀ side, DecidableEq (V side)]
  [∀ side, Fintype (E side)] [∀ side, DecidableEq (E side)]
  (c : Perm I) (R : ∀ side, RotationSystem (V side) (E side))
  (caps : ∀ side, Cap (R side) (capStep c side)) (k : ℕ)

def moves : List (Perm (Dart (I := I) R k)) := [phi c R caps k,alpha c R caps k]

theorem face_move (d : Dart (I := I) R k) :
    WordReachable (moves c R caps k) d (face R k d) :=
  wordReachable_step (g := phi c R caps k) (by simp [moves]) d

theorem flip_move (d : Dart (I := I) R k) :
    WordReachable (moves c R caps k) d (flip c R caps k d) :=
  wordReachable_step (g := alpha c R caps k) (by simp [moves]) d

theorem cap_phi (side : Bool) (d : Inner (R side)) :
    WordReachable (moves c R caps k) (.inl ⟨side,d⟩)
      (.inl ⟨side,innerPhi (R side) d⟩) := face_move c R caps k _

theorem cap_alpha (side : Bool) (d : Inner (R side)) :
    WordReachable (moves c R caps k) (.inl ⟨side,d⟩)
      (.inl ⟨side,innerAlpha (R side) d⟩) := by
  by_cases exposed : TriangularDiskDouble.exposed (R side) d
  · have same : innerAlpha (R side) d = d := by
      simp only [innerAlpha,mate,Equiv.coe_fn_mk,dite_eq_left exposed]
    rw [same]
    exact .refl _ _
  · simpa only [flip,dite_eq_right exposed,innerAlpha,mate,Equiv.coe_fn_mk]
      using flip_move c R caps k (.inl ⟨side,d⟩)

theorem cap_path (side : Bool) {d e : Inner (R side)}
    (path : WordReachable (innerMoves (R side)) d e) :
    WordReachable (moves c R caps k) (.inl ⟨side,d⟩) (.inl ⟨side,e⟩) := by
  induction path with
  | refl => exact .refl _ _
  | @tail d e prior edge ih =>
    obtain ⟨g,member,rfl⟩ := edge
    simp only [innerMoves,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ih.trans (cap_phi c R caps k side d)
    · exact ih.trans (cap_alpha c R caps k side d)

theorem triangle_base (side : Bool) (r : Band k) (q : Fin 3) (i : I) :
    WordReachable (moves c R caps k) (.inr (((side,r),q),i))
      (.inr (((side,r),0),i)) := by
  fin_cases q
  · exact .refl _ _
  · exact (face_move c R caps k (.inr (((side,r),0),i))).symm
  · exact face_move c R caps k (.inr (((side,r),2),i))

theorem twin_triangles (r : Band k) (i : I) :
    WordReachable (moves c R caps k) (.inr (((false,r),0),i))
      (.inr (((true,r),0),i)) := by
  exact (triangle_base c R caps k false r 2 i).symm.trans
    (flip_move c R caps k (.inr (((false,r),2),i)))

theorem column_down (r : Band k) (positive : r.val ≠ 0) (i : I) :
    WordReachable (moves c R caps k) (.inr (((false,r),0),i))
      (.inr (((false,previous r positive),0),i)) := by
  have first := flip_move c R caps k (.inr (((false,r),0),i))
  have first' : WordReachable (moves c R caps k) (.inr (((false,r),0),i))
      (.inr (((true,previous r positive),1),i)) := by
    simpa only [flip,dite_eq_right positive] using first
  exact first'.trans ((triangle_base c R caps k true (previous r positive) 1 i).trans
    (twin_triangles c R caps k (previous r positive) i).symm)

theorem column_zero (r : Band k) (i : I) :
    WordReachable (moves c R caps k) (.inr (((false,r),0),i))
      (.inr (((false,0),0),i)) := by
  have descend : ∀ n : ℕ, ∀ r : Band k, r.val = n →
      WordReachable (moves c R caps k) (.inr (((false,r),0),i))
        (.inr (((false,0),0),i)) := by
    intro n
    induction n with
    | zero =>
      intro r value
      have same : r = 0 := Fin.ext value
      subst r
      exact .refl _ _
    | succ n ih =>
      intro r value
      have positive : r.val ≠ 0 := by omega
      have previous_value : (previous r positive).val = n := by
        change r.val-1 = n
        omega
      exact (column_down c R caps k r positive i).trans
        (ih (previous r positive) previous_value)
  exact descend r.val r rfl

theorem band_to_left (d : BandDart k I) :
    WordReachable (moves c R caps k) (.inr d)
      (.inl ⟨false,(caps false).seamDart d.2⟩) := by
  rcases d with ⟨⟨⟨side,r⟩,q⟩,i⟩
  have first : WordReachable (moves c R caps k) (.inr (((side,r),q),i))
      (.inr (((false,r),0),i)) := by
    cases side
    · exact triangle_base c R caps k false r q i
    · exact (triangle_base c R caps k true r q i).trans (twin_triangles c R caps k r i).symm
  have last := flip_move c R caps k (.inr (((false,0),0),i))
  have last' : WordReachable (moves c R caps k) (.inr (((false,0),0),i))
      (.inl ⟨false,(caps false).seamDart i⟩) := by
    simpa only [flip,Fin.val_zero,dite_eq_left] using last
  exact first.trans ((column_zero c R caps k r i).trans last')

theorem dart_connected (root : I) (a b : Dart (I := I) R k) :
    WordReachable (moves c R caps k) a b := by
  have inside (side : Bool) (d e : Inner (R side)) :
      WordReachable (moves c R caps k) (.inl ⟨side,d⟩) (.inl ⟨side,e⟩) :=
    cap_path c R caps k side (inner_connected (R side) (caps side).geometry.cyclic
      (caps side).geometry.outer_simple (caps side).geometry.minimum
      (caps side).geometry.connected d e)
  have to_root (d : Dart (I := I) R k) : WordReachable (moves c R caps k) d
      (.inl ⟨false,(caps false).seamDart root⟩) := by
    rcases d with ⟨side,d⟩ | d
    · cases side
      · exact inside false d _
      · have first := inside true d ((caps true).seamDart root)
        have seam := flip_move c R caps k (.inl ⟨true,(caps true).seamDart root⟩)
        rw [flip_right_seam] at seam
        exact first.trans (seam.trans ((band_to_left c R caps k _).trans (inside false _ _)))
    · exact (band_to_left c R caps k d).trans (inside false _ _)
  exact (to_root a).trans (to_root b).symm

variable [DecidableEq I]

theorem component_count (root : I) (noFixed : ∀ i, c i ≠ i) :
    Mettapedia.GraphTheory.Hypermap.compCount
      (Mettapedia.GraphTheory.Hypermap.ofRotationSystem (system c R caps k root noFixed)) = 1 := by
  rw [Mettapedia.GraphTheory.Hypermap.compCount_eq_pair]
  have native : (system c R caps k root noFixed).phi = phi c R caps k :=
    Equiv.ext (native_face c R caps k root noFixed)
  change wordOrbitCount [(system c R caps k root noFixed).phi,alpha c R caps k] = 1
  rw [native]
  change Fintype.card (Quotient (wordSetoid (moves c R caps k))) = 1
  rw [Fintype.card_eq_one_iff]
  refine ⟨Quotient.mk _ (.inl ⟨false,(caps false).seamDart root⟩),?_⟩
  intro q
  induction q using Quotient.inductionOn with
  | h d => exact Quotient.sound (dart_connected c R caps k root d _)

end
end FourColor.CappedBand
