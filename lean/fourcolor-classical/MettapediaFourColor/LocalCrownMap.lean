import MettapediaFourColor.LocalCrownSix
import Mettapedia.GraphTheory.FourColor.GoertzelV24ConnectedMapEulerBound
import Mettapedia.GraphTheory.FourColor.GoertzelV24StellarDualStructure
import MettapediaFourColor.LocalCylinderMap

/-!
# The rotation system of a crown

Darts are numbered by sheet, vertex and port. Reversal changes
the sheet exactly on the three cut edges. A face step then advances
the reverse port by one.
-/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrderedCutFaceReturnProfile
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type} (σ : Equiv.Perm I)

abbrev D (I : Type) := (I × X) × Fin 3

def dart (d : D I) : (graph σ).Dart := ⟨(d.1,tip σ d.1 d.2),tip_edge _ _⟩

def number : D I ≃ (graph σ).Dart := by
  refine Equiv.ofBijective (dart σ) ⟨?_,?_⟩
  · rintro ⟨u,i⟩ ⟨v,j⟩ h
    have t : u = v := congrArg (fun z : (graph σ).Dart => z.fst) h
    subst v
    exact Prod.ext rfl (tip_inj u (congrArg (fun z : (graph σ).Dart => z.snd) h))
  rintro ⟨⟨u,v⟩,a⟩
  obtain ⟨j,rfl⟩ := tips (show (graph σ).Adj u v from a)
  exact ⟨(u,j),rfl⟩

def back (x : X) (j : Fin 3) : Fin 3 :=
  let y := port x j
  if port y 0 = x then 0 else if port y 1 = x then 1 else 2

theorem back_table : ∀ x j, port (port x j) (back x j) = x := by decide +kernel

def opposite (d : D I) : D I := (tip σ d.1 d.2,back d.1.2 d.2)

theorem reversal (d : D I) : (number σ d).symm = number σ (opposite σ d) := by
  obtain ⟨⟨i,x⟩,j⟩ := d
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl (by
    change (i,x) = (jump σ (port x j) (port (port x j) (back x j)) (jump σ x (port x j) i),
      port (port x j) (back x j))
    rw [back_table,jump_rev σ x (port x j),Equiv.symm_apply_apply])

variable [Nonempty I]
def spin (I : Type) := (Equiv.refl (I × X)).prodCongr (finRotate 3)

def data : Data (graph σ) where
  vertexRotation := (number σ).permCongr (spin I)
  vertexRotation_fst := by
    intro x
    obtain ⟨d,rfl⟩ := (number σ).surjective x
    change ((number σ) (spin I ((number σ).symm (number σ d)))).fst = _
    rw [Equiv.symm_apply_apply]
    rfl
  outer := number σ ((Classical.arbitrary I,0),0)

theorem vertex_step (d : D I) :
    (data σ).vertexRotation (number σ d) = number σ (spin I d) := by
  change number σ (spin I ((number σ).symm (number σ d))) = _
  rw [Equiv.symm_apply_apply]

variable [Fintype I]

theorem vertex_cycle : VertexRotationCyclic (data σ).toRotationSystem := by
  intro x y
  obtain ⟨⟨u,i⟩,rfl⟩ := (number σ).surjective x
  obtain ⟨⟨v,j⟩,rfl⟩ := (number σ).surjective y
  intro h
  change u = v at h
  subst v
  apply (permCongr_sameCycle_iff (number σ) (spin I) _ _).mpr
  exact BipyramidDarts.sameCycle_intertwine (finRotate 3) (spin I) (fun k => (u,k))
    (fun _ => rfl) (x := i) (y := j) (rotate 2 i j)

theorem face_step (d : D I) :
    (data σ).toRotationSystem.phi (number σ d) = number σ (spin I (opposite σ d)) := by
  change (data σ).vertexRotation (number σ d).symm = _
  rw [reversal,vertex_step]

end
end FourColor.Augment.Local.Crown
