import Mettapedia.GraphTheory.FourColor.GoertzelV24DigonFaceExact
import Mettapedia.GraphTheory.FourColor.GoertzelV24DigonThetaColoring
import Mettapedia.GraphTheory.FourColor.GoertzelV24BridgelessFaceTwoSided

/-! # Endpoint simplicity from spherical cubic geometry

A parallel pair in a connected cubic map either bounds an exact digon or
belongs to the two-vertex three-edge dipole. The latter has three facial
orbits on the sphere, sharing only six darts. A lower bound of three on
every facial length excludes both possibilities.
-/
namespace Mettapedia.GraphTheory.FourColor.SphericalCubicEndpointSimplicity

open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceTwoSided

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E)

private theorem exists_third_incident (cubic : RS.IsCubic)
    {e f : E} (different : e ≠ f) (v : V)
    (he : e ∈ RS.incidentEdges v) (hf : f ∈ RS.incidentEdges v) :
    ∃ a : E, RS.incidentEdges v = {a,e,f} := by
  classical
  have card := RS.incidentEdges_card_eq_three_of_isCubic cubic v
  have less : ({e,f} : Finset E).card < (RS.incidentEdges v).card := by
    simp only [Finset.card_pair different,card]
    decide
  obtain ⟨a,ha,out⟩ := Finset.exists_mem_notMem_of_card_lt_card less
  have distinct : a ≠ e ∧ a ≠ f := by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using out
  refine ⟨a,?_⟩
  have subset : ({a,e,f} : Finset E) ⊆ RS.incidentEdges v := by
    intro x member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl <;> assumption
  apply (Finset.eq_of_subset_of_card_le subset ?_).symm
  rw [card]
  simp [distinct.1,distinct.2,different]

/-- The exact parallel pair supplies its complete two cubic endpoint stars.
No embedded patch or additional configuration recognition is assumed. -/
theorem parallel_supplies_digonPatch (cubic : RS.IsCubic) {e f : E}
    (parallel : RS.AreParallelEdges e f) :
    ∃ D : @RotationSystem.DigonPatchData V E,
      D.e = e ∧ D.f = f ∧ D.WellFormed RS := by
  obtain ⟨d,member⟩ := RS.dartsOn_nonempty e
  let u := RS.vertOf d
  let v := RS.vertOf (RS.alpha d)
  have different : u ≠ v := RS.no_self_loops d
  have ends : RS.endpoints e = {u,v} := RS.endpoints_eq_pair_of_mem member
  have eu : e ∈ RS.incidentEdges u := RS.mem_endpoints_iff_mem_incidentEdges.mp (by rw [ends]; simp)
  have ev : e ∈ RS.incidentEdges v := RS.mem_endpoints_iff_mem_incidentEdges.mp (by rw [ends]; simp)
  have fu : f ∈ RS.incidentEdges u := RS.mem_endpoints_iff_mem_incidentEdges.mp (by rw [← parallel.2,ends]; simp)
  have fv : f ∈ RS.incidentEdges v := RS.mem_endpoints_iff_mem_incidentEdges.mp (by rw [← parallel.2,ends]; simp)
  obtain ⟨a,starU⟩ := exists_third_incident RS cubic parallel.1 u eu fu
  obtain ⟨b,starV⟩ := exists_third_incident RS cubic parallel.1 v ev fv
  exact ⟨⟨u,v,e,f,a,b⟩,rfl,rfl,different,parallel,starU,starV⟩

private theorem no_exact_digon
    (faceLength : ∀ d : RS.D, 3 ≤ (RS.faceOrbit d).card)
    (D : @RotationSystem.DigonPatchData V E) (wellFormed : D.WellFormed RS)
    (exactDigon : D.HasExactDigonFace wellFormed) : False := by
  rcases exactDigon with first | second
  · have equal : RS.faceOrbit (D.q₁ wellFormed) = {D.q₁ wellFormed,D.p₂ wellFormed} := by
      ext d
      rw [RS.mem_faceOrbit]
      simpa only [Finset.mem_insert,Finset.mem_singleton] using first.2.2 d
    have lower := faceLength (D.q₁ wellFormed)
    rw [equal] at lower
    have upper : ({D.q₁ wellFormed,D.p₂ wellFormed} : Finset RS.D).card ≤ 2 := Finset.card_le_two
    omega
  · have equal : RS.faceOrbit (D.q₂ wellFormed) = {D.q₂ wellFormed,D.p₁ wellFormed} := by
      ext d
      rw [RS.mem_faceOrbit]
      simpa only [Finset.mem_insert,Finset.mem_singleton] using second.2.2 d
    have lower := faceLength (D.q₂ wellFormed)
    rw [equal] at lower
    have upper : ({D.q₂ wellFormed,D.p₁ wellFormed} : Finset RS.D).card ≤ 2 := Finset.card_le_two
    omega

/-- A spherical cubic map with every facial orbit of length at least
three cannot be the two-vertex dipole. The proof counts actual darts. -/
theorem vertices_not_two
    (sphere : GoertzelV24OrbitFaceCurvatureBulk.OrbitSphericalCubicMapData RS)
    (faceLength : ∀ d : RS.D, 3 ≤ (RS.faceOrbit d).card) :
    Fintype.card V ≠ 2 := by
  classical
  intro vertices
  have darts := RS.card_darts_eq_three_times_card_vertices sphere.cubic
  have edges := RS.card_darts_eq_twice_card_edges
  have dartsSix : Fintype.card RS.D = 6 := by omega
  have edgesThree : Fintype.card E = 3 := by omega
  have euler := sphere.euler
  rw [vertices,edgesThree] at euler
  have facesThree : Fintype.card (OrbitFace RS) = 3 := by omega
  have lower (face : OrbitFace RS) : 3 ≤ (orbitFaceDarts RS face).card := by
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq RS face
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact faceLength d
  have sumLower : 3 * Fintype.card (OrbitFace RS) ≤
      ∑ face : OrbitFace RS, (orbitFaceDarts RS face).card := by
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm] using
      (Finset.sum_le_sum (s := Finset.univ) (fun face _ => lower face))
  rw [sum_card_orbitFaceDarts_eq_card_darts,facesThree,dartsSix] at sumLower
  omega

/-- Endpoint simplicity follows from the original spherical cubic map
and its facial-length bound. Parallel pairs and the dipole are both derived
cases, rather than excluded through separate assumptions. -/
theorem endpoints_injective
    (sphere : BridgelessSphericalCubicMapData RS)
    (faceLength : ∀ d : RS.D, 3 ≤ (RS.faceOrbit d).card) :
    Function.Injective RS.endpoints := by
  intro e f equal
  by_contra different
  obtain ⟨D,_,_,wellFormed⟩ := parallel_supplies_digonPatch RS sphere.spherical.cubic ⟨different,equal⟩
  by_cases theta : D.vFar wellFormed = D.u
  · have vertices : (Finset.univ : Finset V) = {D.u,D.v} := by
      ext v
      simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
      exact D.mem_pair_of_theta wellFormed sphere.spherical.cubic theta sphere.primalConnected v
    apply vertices_not_two RS sphere.spherical faceLength
    rw [← Finset.card_univ,vertices,Finset.card_pair wellFormed.1]
  · exact no_exact_digon RS faceLength D wellFormed
      (D.hasExactDigonFace_of_twoSided wellFormed sphere.spherical.cubic sphere.vertexRotationCyclic
        (GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided RS sphere) theta)

end
end Mettapedia.GraphTheory.FourColor.SphericalCubicEndpointSimplicity
