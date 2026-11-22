import MettapediaFourColor.DiskBoundaryChordExclusion

/-!
# Reflection preserves the actual indexed disk

Invert each vertex rotation and reverse the orientation of each face by
flipping its darts. The boundary ports are then traversed in reverse,
with the same degrees, adjacency and simple dart endpoints.
-/
namespace FourColor.IndexedDiskReflection

open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence TriangularDiskDouble IndexedTriangularDisk
open DiskBoundaryChordExclusion
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E)

abbrev reflect : RotationSystem V E :=
  { R with
    rho := R.rho.symm
    vert_rho := fun d => by simpa only [apply_symm_apply] using (R.vert_rho (R.rho.symm d)).symm
    outer := R.alpha R.outer }

private theorem flip_inverse : R.alpha⁻¹ = R.alpha := by
  ext d
  apply R.alpha.injective
  exact (R.alpha.apply_symm_apply d).trans (R.alpha_involutive d).symm

private theorem conjugate : (reflect R).phi = R.alpha * R.phi⁻¹ * R.alpha⁻¹ := by
  simp only [RotationSystem.phi,mul_inv_rev,flip_inverse,mul_assoc]
  change R.rho⁻¹ * R.alpha = R.alpha * (R.alpha * (R.rho⁻¹ * R.alpha))
  have cancel : R.alpha * R.alpha = 1 := by
    calc
      _ = R.alpha⁻¹ * R.alpha := congrArg (· * R.alpha) (flip_inverse R).symm
      _ = 1 := inv_mul_cancel _
  rw [← mul_assoc R.alpha R.alpha,cancel,one_mul]

def faces : OrbitFace (reflect R) ≃ OrbitFace R :=
  Quotient.congr R.alpha (fun a b => by
    change (reflect R).phi.SameCycle a b ↔ R.phi.SameCycle (R.alpha a) (R.alpha b)
    rw [conjugate,sameCycle_conj,flip_inverse,sameCycle_inv])

theorem outer_iff (d : R.D) :
    dartOrbitFace (reflect R) d = outer (reflect R) ↔ dartOrbitFace R (R.alpha d) = outer R := by
  rw [← (faces R).injective.eq_iff]
  change dartOrbitFace R (R.alpha d) = dartOrbitFace R (R.alpha (R.alpha R.outer)) ↔ _
  rw [R.alpha_involutive]
  rfl

theorem geometry (disk : DiskGeometry R) : DiskGeometry (reflect R) where
  connected := disk.connected
  cyclic := fun _ _ same => (disk.cyclic _ _ same).inv
  euler := by rw [Fintype.card_congr (faces R)]; exact disk.euler
  outer_simple := by
    intro a b same
    have first : dartOrbitFace R (R.phi (R.alpha a.val)) = outer R :=
      (dartOrbitFace_phi_eq R _).trans ((outer_iff R _).mp a.property)
    have second : dartOrbitFace R (R.phi (R.alpha b.val)) = outer R :=
      (dartOrbitFace_phi_eq R _).trans ((outer_iff R _).mp b.property)
    have equal := disk.outer_simple (a₁ := ⟨_,first⟩) (a₂ := ⟨_,second⟩) (by
      change R.vertOf (R.phi (R.alpha a.val)) = R.vertOf (R.phi (R.alpha b.val))
      simpa only [R.vert_phi_eq_vert_alpha,R.alpha_involutive] using same)
    exact Subtype.ext (R.alpha.injective (R.phi.injective (congrArg Subtype.val equal)))
  triangles := by
    intro f inner
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (reflect R) f
    have old := disk.triangles _ (fun same => inner ((outer_iff R d).mpr same))
    rw [← old,← Finset.card_map R.alpha.toEmbedding]
    congr 1
    ext e
    simp only [Finset.mem_map,mem_orbitFaceDarts_iff,← (faces R).injective.eq_iff]
    constructor
    · rintro ⟨a,onFace,rfl⟩
      exact onFace
    · intro onFace
      refine ⟨R.alpha e,?_,R.alpha_involutive e⟩
      change dartOrbitFace R (R.alpha (R.alpha e)) = dartOrbitFace R (R.alpha d)
      rwa [R.alpha_involutive]
  minimum := disk.minimum

private def exposedEquiv : Exposed R ≃ Exposed (reflect R) where
  toFun d := ⟨⟨R.alpha d.val.val, fun h =>
    d.val.property (by simpa only [R.alpha_involutive] using (outer_iff R _).mp h)⟩,
    (outer_iff R (R.alpha (R.alpha d.val.val))).mpr (by
      rw [R.alpha_involutive]
      exact d.property)⟩
  invFun d := ⟨⟨R.alpha d.val.val,fun h => d.val.property ((outer_iff R _).mpr h)⟩,
    by exact (outer_iff R (R.alpha d.val.val)).mp d.property⟩
  left_inv d := Subtype.ext (Subtype.ext (R.alpha_involutive d.val.val))
  right_inv d := Subtype.ext (Subtype.ext (R.alpha_involutive d.val.val))

variable {n : ℕ} (C : Cap R (step n))

def cap : Cap (reflect R) (step n) where
  geometry := geometry R C.geometry
  port := (Equiv.neg (Fin (n+3))).toEmbedding.trans C.port
  seam := ((Equiv.addRight (1 : Fin (n+3))).trans (Equiv.neg (Fin (n+3)))).trans
    (C.seam.trans (exposedEquiv R))
  source i := by
    change R.vertOf (R.alpha (C.seamDart (-(i+1))).val) = C.port (-i)
    rw [C.target_seam]
    congr 1
    change -(i+1)+1 = -i
    abel
  target i := by
    change R.vertOf (R.alpha (R.alpha (C.seamDart (-(i+1))).val)) = C.port (-(i+1))
    rw [R.alpha_involutive,C.source_seam]

theorem edge_eq (i : Fin (n + 3)) : edge (reflect R) (cap R C) i = finish R C (-i) := by
  change R.alpha (R.alpha (C.seamDart (-((i-1)+1))).val) =
    R.alpha (R.alpha (C.seamDart ((-i+1)-1)).val)
  rw [sub_add_cancel,add_sub_cancel_right]

end
end FourColor.IndexedDiskReflection
