import MettapediaFourColor.RefinedIcosahedralCorridors
import Mettapedia.GraphTheory.FourColor.TriangularRefinementCurvature

/-!
# The twelve actual odd vertices are the matching endpoints

At every positive refinement frequency the only odd vertices are original
icosahedral corners. The six selected coarse edges represent each of
these vertices exactly once, using actual facial-orbit identities.
-/

namespace FourColor.RefinedIcosahedralCorridors

open Mettapedia.GraphTheory.FourColor RefinedIcosahedralBelt
open TriangularRefinementCoordinates TriangularRefinementFaces
open GoertzelV24FaceOrbitIncidence EulerianSphere

noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem coarse_label_complete : ∀ q r : CoarseVertex × Fin 3,
    RefinedIcosahedralLabels.vertex q = RefinedIcosahedralLabels.vertex r →
      (coarsePhi coarse).SameCycle q r := by
  decide +kernel

variable (k : ℕ) [NeZero k]

def endpoint (q : Fin 6 × Fin 2) : OrbitFace (map k) :=
  dartOrbitFace (map k) (corner (k := k) (cell q.1,q.2.castSucc))

theorem corner_reading (q : CoarseVertex × Fin 3) (v : Fin 12) :
    faceReading RefinedIcosahedralLabels.labels
      (dartOrbitFace (map k) (corner (k := k) q)) v =
      k * weight (RefinedIcosahedralLabels.vertex q) v := by
  change localReading (fun s => RefinedIcosahedralLabels.vertex (q.1,s))
    (TriangularCellSubdivision.boundaryDart q.2 0) v = _
  rw [local_boundary]
  simp

theorem corner_eq_of_label {q r : CoarseVertex × Fin 3}
    (same : RefinedIcosahedralLabels.vertex q = RefinedIcosahedralLabels.vertex r) :
    dartOrbitFace (map k) (corner (k := k) q) = dartOrbitFace (map k) (corner (k := k) r) := by
  obtain ⟨n,_bound,eq⟩ := (coarse_label_complete q r same).exists_pow_eq'
  have unchanged (n : ℕ) :
      dartOrbitFace (map k) (((map k).phi ^ n) (corner (k := k) q)) =
        dartOrbitFace (map k) (corner (k := k) q) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ',Equiv.Perm.mul_apply]
      rw [dartOrbitFace_phi_eq,ih]
  have fine := unchanged n
  change dartOrbitFace (map k)
    (((TriangularRefinement.map (k := k) coarse).phi ^ n) (corner (k := k) q)) = _ at fine
  rw [corner_pow,eq] at fine
  exact fine.symm

theorem endpoints_injective : Function.Injective (endpoint k) := by
  intro q r same
  apply matching
  by_contra different
  have read := congrArg
    (fun v => faceReading RefinedIcosahedralLabels.labels v (matchedEnds RefinedIcosahedralLabels.labels cell q)) same
  change faceReading RefinedIcosahedralLabels.labels
    (dartOrbitFace (map k) (corner (k := k) (cell q.1,q.2.castSucc)))
      (matchedEnds RefinedIcosahedralLabels.labels cell q) =
    faceReading RefinedIcosahedralLabels.labels
      (dartOrbitFace (map k) (corner (k := k) (cell r.1,r.2.castSucc)))
        (matchedEnds RefinedIcosahedralLabels.labels cell q) at read
  rw [corner_reading,corner_reading] at read
  have nonzero := NeZero.pos k
  change k * weight (matchedEnds RefinedIcosahedralLabels.labels cell q)
      (matchedEnds RefinedIcosahedralLabels.labels cell q) =
    k * weight (matchedEnds RefinedIcosahedralLabels.labels cell r)
      (matchedEnds RefinedIcosahedralLabels.labels cell q) at read
  simp [weight,Ne.symm different] at read
  omega

theorem endpoint_degree (q : Fin 6 × Fin 2) :
    degree (RefinedIcosahedralLabels.rotation k) (endpoint k q) = 5 := by
  unfold endpoint
  rw [RefinedIcosahedralLabels.degree_dart]
  exact (TriangularRefinementCurvature.five_iff_corner coarse
    RefinedIcosahedralFaceSupply.coarse_face_five _).mpr ⟨(cell q.1,q.2.castSucc),rfl⟩

theorem five_iff_endpoint (v : OrbitFace (map k)) :
    degree (RefinedIcosahedralLabels.rotation k) v = 5 ↔ ∃ q, endpoint k q = v := by
  constructor
  · intro five
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (map k) v
    rw [RefinedIcosahedralLabels.degree_dart] at five
    obtain ⟨q,eq⟩ := (TriangularRefinementCurvature.five_iff_corner coarse
      RefinedIcosahedralFaceSupply.coarse_face_five d).mp five
    obtain ⟨p,hp⟩ := endpoints_cover (RefinedIcosahedralLabels.vertex q)
    refine ⟨p,?_⟩
    rw [← eq]
    exact corner_eq_of_label k hp
  · rintro ⟨q,rfl⟩
    exact endpoint_degree k q

end
end FourColor.RefinedIcosahedralCorridors
