import MettapediaFourColor.IndexedTriangularDisk

/-!
# A complete ordered outer face supplies all indexed cap data

The cap ports and exposed darts are derived from the original outer
facial orbit. The ordering reverses the inner boundary orientation.
Every exposed dart is accounted for; no attachment is omitted.
-/
namespace FourColor.IndexedTriangularDisk
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence TriangularDiskDouble

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (disk : DiskGeometry R) (step : Perm I)
  (rim : I ≃ OuterDart R)

def seamFromRim (i : I) : Exposed R :=
  ⟨⟨R.alpha (rim (step i)).val,
    (edges_have_inner_face R disk.cyclic disk.outer_simple disk.minimum
      (rim (step i)).val).resolve_left (fun wrong => wrong (rim (step i)).property)⟩,
    by simpa only [exposed,R.alpha_involutive] using (rim (step i)).property⟩

def seamEquiv : I ≃ Exposed R := Equiv.ofBijective (seamFromRim R disk step rim) (by
  constructor
  · intro i j same
    apply step.injective
    apply rim.injective
    apply Subtype.ext
    apply R.alpha.injective
    exact congrArg (fun d : Exposed R => d.val.val) same
  · intro d
    let j := rim.symm ⟨R.alpha d.val.val,d.property⟩
    refine ⟨step.symm j,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change R.alpha (rim (step (step.symm j))).val = d.val.val
    have value : (rim j).val = R.alpha d.val.val :=
      congrArg Subtype.val (rim.apply_symm_apply ⟨R.alpha d.val.val,d.property⟩)
    rw [step.apply_symm_apply,value,R.alpha_involutive])

def ofBoundary (ordered : ∀ i, R.phi (rim (step i)).val = (rim i).val) : Cap R step where
  geometry := disk
  port := {
    toFun := fun i => R.vertOf (rim i).val
    inj' := fun _ _ same => rim.injective (disk.outer_simple same) }
  seam := seamEquiv R disk step rim
  source i := by
    change R.vertOf (R.alpha (rim (step i)).val) = R.vertOf (rim i).val
    exact (source_phi R (rim (step i)).val).symm.trans (congrArg R.vertOf (ordered i))
  target i := by
    change R.vertOf (R.alpha (R.alpha (rim (step i)).val)) = R.vertOf (rim (step i)).val
    rw [R.alpha_involutive]

end
end FourColor.IndexedTriangularDisk
