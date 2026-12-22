import Mettapedia.GraphTheory.FourColor.GoertzelV24SimpleGraphFaceDualConnectedness
import Mettapedia.GraphTheory.FourColor.GoertzelV24OrderedCutFaceReturnProfile
import Mettapedia.GraphTheory.FourColor.GoertzelV24OrbitFaceTwoSided
import MettapediaFourColor.LocalLadderGeometry

/-! # Rotation and darts for the folded ladders -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
variable {k : ℕ}

open SimpleGraphDartRotation GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrderedCutFaceReturnProfile

instance (k : ℕ) : DecidableEq ↑(graph k).edgeSet :=
  @Subtype.instDecidableEq (Sym2 (V k)) _ inferInstance

abbrev D (k : ℕ) := V k × T

def dart (d : D k) : (graph k).Dart := ⟨(d.1,port d.1 d.2),hit _ _⟩

def number (k : ℕ) : D k ≃ (graph k).Dart := by
  refine Equiv.ofBijective dart ⟨?_,?_⟩
  · rintro ⟨u,i⟩ ⟨v,j⟩ h
    have t : u = v := congrArg (fun z : (graph k).Dart => z.fst) h
    subst v
    exact Prod.ext rfl (port_inj u (congrArg (fun z : (graph k).Dart => z.snd) h))
  rintro ⟨⟨u,v⟩,a⟩
  obtain ⟨j,rfl⟩ := (show ∃ j, port u j = v from a)
  exact ⟨(u,j),rfl⟩

def flip (d : D k) : D k := (port d.1 d.2,back d.1 d.2)

theorem reversal (d : D k) : (number k d).symm = number k (flip d) := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl (rev d.1 d.2).symm

def clockwise : V k → Prop
  | .inl (t,j) => east t j
  | .inr (.inl (_,q,_)) => q
  | .inr (.inr (_,q,_)) => ¬q

attribute [local instance] Classical.propDecidable

def step (v : V k) : T := if clockwise v then 1 else 2

def spin (k : ℕ) : Equiv.Perm (D k) where
  toFun x := (x.1,x.2 + step x.1)
  invFun x := (x.1,x.2 - step x.1)
  left_inv := fun _ => Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv := fun _ => Prod.ext rfl (sub_add_cancel _ _)

def data (k : ℕ) : Data (graph k) where
  vertexRotation := (number k).permCongr (spin k)
  vertexRotation_fst := by
    intro x
    obtain ⟨d,rfl⟩ := (number k).surjective x
    change (number k (spin k ((number k).symm (number k d)))).fst = _
    rw [Equiv.symm_apply_apply]
    rfl
  outer := number k (foot false false (first k),0)

theorem vertex_step (d : D k) :
    (data k).vertexRotation (number k d) = number k (spin k d) := by
  change number k (spin k ((number k).symm (number k d))) = _
  rw [Equiv.symm_apply_apply]

theorem vertex_cycle (k : ℕ) : VertexRotationCyclic (data k).toRotationSystem := by
  intro x y
  obtain ⟨⟨u,i⟩,rfl⟩ := (number k).surjective x
  obtain ⟨⟨v,j⟩,rfl⟩ := (number k).surjective y
  intro h
  change u = v at h
  subst v
  apply (permCongr_sameCycle_iff (number k) (spin k) _ _).mpr
  have m : j = i ∨ i + step u = j ∨ i + step u + step u = j := by
    unfold step
    split <;> exact (by revert i j; decide)
  rcases m with rfl|e|e
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ⟨1,by rw [zpow_one]; exact Prod.ext rfl e⟩
  · exact ⟨2,by rw [show (2 : ℤ) = 1+1 by rfl,zpow_add,zpow_one]; exact Prod.ext rfl e⟩

theorem face_step (d : D k) :
    (data k).toRotationSystem.phi (number k d) = number k (spin k (flip d)) := by
  change (data k).vertexRotation (number k d).symm = _
  rw [reversal,vertex_step]

end
end FourColor.Augment.Local.Ladder
