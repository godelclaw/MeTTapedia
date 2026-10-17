import Mettapedia.GraphTheory.FourColor.AlternatingFaceRegionParity
import Mettapedia.GraphTheory.FourColor.NestedKempeRegionExchange

/-! # Pentagon parity on the literal rotation-system edge carrier

A binary facial boundary supported on red and blue has zero signed total:
give its red edges weight one and its blue edges weight minus one. Each
vertex has signed sum zero. Counting the two ends of each literal edge
then gives total weight zero. Reducing modulo two and retaining facial
dart multiplicity proves even pentagon count without converting or
identifying the edge carrier.
-/
namespace Mettapedia.GraphTheory.FourColor.RotationAlternatingFaceParity

open scoped BigOperators
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceBoundaryLinearAlgebra
open GoertzelV24OrbitFaceParityBoundary NestedKempeRegionExchange

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def signed (c : Color) (x : F2) : Int :=
  if x=0 then 0 else if c=red then 1 else -1

private theorem local_cancel : ∀ (a b c : Color) (x y z : F2),
    a≠b → a≠c → b≠c → x+y+z=0 →
    (x≠0 → a=red ∨ a=blue) →
    (y≠0 → b=red ∨ b=blue) →
    (z≠0 → c=red ∨ c=blue) →
    signed a x+signed b y+signed c z=0 := by decide +kernel

private theorem signed_mod_two : ∀ (c : Color) (x : F2),
    x≠0 → c=red ∨ c=blue → (signed c x : F2)=x := by decide +kernel

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E)

/-- Every literal edge contributes at both of its distinct endpoints.
Parallel edges remain separate summands. -/
theorem sum_incident_twice (f : E → Int) :
    (∑ v : V, ∑ e∈RS.incidentEdges v, f e)=2*∑ e : E, f e := by
  classical
  have expand (v : V) : (∑ e∈RS.incidentEdges v, f e)=
      ∑ e : E, if v∈RS.endpoints e then f e else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (RS.mem_endpoints_iff_mem_incidentEdges).symm
  simp_rw [expand]
  rw [Finset.sum_comm]
  calc
    _=∑ e : E, 2*f e := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      have filter : Finset.univ.filter (fun v => v∈RS.endpoints e)=RS.endpoints e := by
        ext v
        simp
      rw [filter,Finset.sum_const,RS.endpoints_card_two]
      simp
    _=2*∑ e : E, f e := (Finset.mul_sum _ _ _).symm

/-- Binary incidence conservation and two-colour support imply even total
support. This law is uniform in the number and lengths of components. -/
theorem scalar_sum_zero (cubic : RS.IsCubic) (C : RS.EdgeColoring Color)
    (f : E → F2)
    (flow : ∀ v, ∑ e∈RS.incidentEdges v, f e=0)
    (support : ∀ e, f e≠0 → C e=red ∨ C e=blue) :
    (∑ e : E, f e)=0 := by
  classical
  let weight : E → Int := fun e => signed (C e) (f e)
  have localZero (v : V) : ∑ e∈RS.incidentEdges v, weight e=0 := by
    obtain ⟨a,b,c,ab,ac,bc,edges⟩ := Finset.card_eq_three.mp
      (RS.incidentEdges_card_eq_three_of_isCubic cubic v)
    have atA : a∈RS.incidentEdges v := by rw [edges];simp
    have atB : b∈RS.incidentEdges v := by rw [edges];simp
    have atC : c∈RS.incidentEdges v := by rw [edges];simp
    have distinctAB := C.valid (RS.edgeAdjacencyGraph_adj_of_mem_incidentEdges ab atA atB)
    have distinctAC := C.valid (RS.edgeAdjacencyGraph_adj_of_mem_incidentEdges ac atA atC)
    have distinctBC := C.valid (RS.edgeAdjacencyGraph_adj_of_mem_incidentEdges bc atB atC)
    have scalar : f a+f b+f c=0 := by
      simpa [edges,ab,ac,bc,add_assoc] using flow v
    simpa [edges,ab,ac,bc,weight,add_assoc] using
      local_cancel (C a) (C b) (C c) (f a) (f b) (f c)
        distinctAB distinctAC distinctBC scalar (support a) (support b) (support c)
  have twice := sum_incident_twice RS weight
  simp only [localZero,Finset.sum_const_zero] at twice
  have total : ∑ e : E, weight e=0 := by omega
  have castWeight (e : E) : (weight e : F2)=f e := by
    by_cases zero : f e=0
    · simp [weight,signed,zero]
    · exact signed_mod_two (C e) (f e) zero (support e zero)
  calc
    _=∑ e : E, (weight e : F2) := Finset.sum_congr rfl (fun e _ => (castWeight e).symm)
    _=((∑ e : E, weight e : Int) : F2) := (Int.cast_sum _ _).symm
    _=0 := by rw [total,Int.cast_zero]

theorem even_pentagons (cubic : RS.IsCubic) (C : RS.EdgeColoring Color)
    (faces : Finset (OrbitFace RS))
    (lengths : ∀ f∈faces, (orbitFaceDarts RS f).card=5 ∨ (orbitFaceDarts RS f).card=6)
    (boundary : ∀ d, Separates RS faces d → C (RS.edgeOf d)=red ∨ C (RS.edgeOf d)=blue) :
    Even (faces.filter fun f => (orbitFaceDarts RS f).card=5).card := by
  classical
  let coefficients : OrbitFace RS → F2 := fun f => if f∈faces then 1 else 0
  let chain := orbitFaceParityBoundaryLinearMap RS coefficients
  have support (e : E) (active : chain e≠0) : C e=red ∨ C e=blue := by
    obtain ⟨d,hd⟩ := RS.dartsOn_nonempty e
    have edge := RS.mem_dartsOn.mp hd
    have value := orbitFaceParityBoundaryLinearMap_apply_edgeOf RS coefficients d
    rw [edge] at value
    have separates : Separates RS faces d := by
      unfold Separates
      change orbitFaceParityBoundaryLinearMap RS coefficients e≠0 at active
      rw [value] at active
      dsimp [coefficients] at active
      by_cases left : dartOrbitFace RS d∈faces <;>
        by_cases right : dartOrbitFace RS (RS.alpha d)∈faces <;> simp_all
    simpa only [edge] using boundary d separates
  have zero := scalar_sum_zero RS cubic C chain
    (sum_incidentEdges_orbitFaceParityBoundaryLinearMap_eq_zero RS coefficients) support
  have parity := AlternatingFaceRegionParity.perimeter_parity RS faces lengths
  exact ZMod.natCast_eq_zero_iff_even.mp (parity.symm.trans zero)

theorem another_pentagon (cubic : RS.IsCubic) (C : RS.EdgeColoring Color)
    (faces : Finset (OrbitFace RS))
    (lengths : ∀ f∈faces, (orbitFaceDarts RS f).card=5 ∨ (orbitFaceDarts RS f).card=6)
    (boundary : ∀ d, Separates RS faces d → C (RS.edgeOf d)=red ∨ C (RS.edgeOf d)=blue)
    (marked : OrbitFace RS) (inside : marked∈faces)
    (pentagon : (orbitFaceDarts RS marked).card=5) :
    ∃ other∈faces, other≠marked ∧ (orbitFaceDarts RS other).card=5 := by
  classical
  have parity := even_pentagons RS cubic C faces lengths boundary
  by_contra absent
  have only : (faces.filter fun f => (orbitFaceDarts RS f).card=5)={marked} := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · intro h
      by_contra different
      exact absent ⟨f,h.1,different,h.2⟩
    · rintro rfl
      exact ⟨inside,pentagon⟩
  rw [only,Finset.card_singleton] at parity
  exact (by decide : ¬ Even 1) parity

end
end Mettapedia.GraphTheory.FourColor.RotationAlternatingFaceParity
