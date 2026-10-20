import MettapediaFourColor.EvenWheelHatPaths
import MettapediaFourColor.ConnectedRegionBoundary

/-!
# The actual wheel quotient has connected exterior

Exposed hat stars join successive free vertices. A marked pentagon pair
uses the same free vertex, so it contributes equality instead. Together
these actual paths give one component containing every wheel attachment.
Ambient connectedness then connects the whole surviving exterior.
-/

namespace FourColor.EvenWheelExteriorConnected

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24FaceOrbitIncidence
open MinimalExceptionalEmbedding (graph rotation)
open EvenWheelHatPaths (petal hat free star hatBase outside)
open EvenWheelBoundaryReading (Index)
open EvenWheelNativeRepair (quotient)

noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (original : Data G) (minimal : GraphBackedVertexMinimalTaitCounterexample original)
  {n : ℕ} (d : (graph original minimal).Dart)
  (degree : (graph original minimal).degree d.fst = n + 5)
  (pairs : Finset (Index n))
  (profile : ∀ i : Index n, (graph original minimal).degree
    (EvenWheelIndependentHats.petal original minimal d i) =
      if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

abbrev Remaining := outside original minimal d degree pairs profile

def freeVertex (i : Index n) : Remaining original minimal d degree pairs profile :=
  ⟨free original minimal d degree pairs profile i,
    EvenWheelHatPaths.free_survives original minimal d degree pairs profile i⟩

theorem consecutive_free (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) (i : Index n) :
    ((graph original minimal).induce (Remaining original minimal d degree pairs profile)).Reachable
      (freeVertex original minimal d degree pairs profile i)
      (freeVertex original minimal d degree pairs profile (i + 1)) := by
  by_cases marked : i ∈ pairs
  · have paired := EvenWheelNativeRepair.paired_free original minimal d degree pairs profile
      disjoint i marked
    have scalar := congrArg
      (fun x : EvenWheelNativeRepair.Exterior original minimal d (n := n) => x.val) paired
    have same : freeVertex original minimal d degree pairs profile i =
        freeVertex original minimal d degree pairs profile (i + 1) := by
      exact Subtype.ext scalar
    simpa only [same] using (SimpleGraph.Reachable.refl
      (G := (graph original minimal).induce (Remaining original minimal d degree pairs profile))
      (freeVertex original minimal d degree pairs profile i))
  · exact EvenWheelHatPaths.free_reachable original minimal d degree pairs profile i marked

/-- The cycle is traversed using actual paths or shared-vertex equalities.
No independent boundary colour choices are made at adjacent pieces. -/
theorem free_to_free (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) (i j : Index n) :
    ((graph original minimal).induce (Remaining original minimal d degree pairs profile)).Reachable
      (freeVertex original minimal d degree pairs profile i)
      (freeVertex original minimal d degree pairs profile j) := by
  have go : ∀ k (bound : k < n + 5),
      ((graph original minimal).induce
        (Remaining original minimal d degree pairs profile)).Reachable
        (freeVertex original minimal d degree pairs profile 0)
        (freeVertex original minimal d degree pairs profile ⟨k, bound⟩) := by
    intro k
    induction k with
    | zero => intro bound; exact .refl _
    | succ k ih =>
      intro bound
      have prior := ih (show k < n + 5 by omega)
      have step := consecutive_free original minimal d degree pairs profile disjoint
        (⟨k, by omega⟩ : Index n)
      have next : (⟨k, by omega⟩ : Index n) + 1 = ⟨k + 1, bound⟩ := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt bound]
      rw [next] at step
      exact prior.trans step
  exact (go i.val i.isLt).symm.trans (go j.val j.isLt)

theorem hat_neighbor_to_free (i : Index n) (kept : i ∉ pairs)
    (v : Remaining original minimal d degree pairs profile)
    (adj : (graph original minimal).Adj (hat original minimal d degree pairs profile i) v.val) :
    ((graph original minimal).induce (Remaining original minimal d degree pairs profile)).Reachable
      v (freeVertex original minimal d degree pairs profile i) := by
  obtain ⟨p, bound, eq⟩ := FacialStarCompletion.covers (rotation original minimal)
    (MinimalExceptionalEmbedding.cyclic original minimal)
    (hatBase original minimal d degree pairs profile i)
    (⟨(hat original minimal d degree pairs profile i, v.val), adj⟩ :
      (graph original minimal).Dart) rfl
  change p < (graph original minimal).degree
    (hat original minimal d degree pairs profile i) at bound
  have value : star original minimal d degree pairs profile i p = v.val :=
    congrArg (fun e : (graph original minimal).Dart => e.snd) eq
  have lower : 1 ≤ p := by
    by_contra hn
    have zero : p = 0 := by omega
    have bad : v.val = petal original minimal d i := value.symm.trans (by rw [zero]; rfl)
    exact EvenWheelHatPaths.outside_ne_petal original minimal d degree pairs profile
      v.val v.property i bad
  have upper : p + 1 < (graph original minimal).degree
      (hat original minimal d degree pairs profile i) := by
    by_contra hn
    have last : p = (graph original minimal).degree
        (hat original minimal d degree pairs profile i) - 1 := by omega
    have bad : v.val = petal original minimal d (i + 1) := value.symm.trans (by
      rw [last]
      exact EvenWheelHatPaths.star_last original minimal d degree pairs profile i kept)
    exact EvenWheelHatPaths.outside_ne_petal original minimal d degree pairs profile
      v.val v.property (i + 1) bad
  have path := RotationStarArc.reachable (rotation original minimal)
    (MinimalExceptionalEmbedding.triangular original minimal)
    (hatBase original minimal d degree pairs profile i)
    (Remaining original minimal d degree pairs profile) 1 p lower
    (fun q hq hqp => EvenWheelHatPaths.interior_survives
      original minimal d degree pairs profile i kept q hq (by omega))
  change ((graph original minimal).induce
    (Remaining original minimal d degree pairs profile)).Reachable
    ⟨star original minimal d degree pairs profile i 1, _⟩
    ⟨star original minimal d degree pairs profile i p, _⟩ at path
  simpa only [EvenWheelHatPaths.star_first original minimal d degree pairs profile i kept,
    value, freeVertex] using path.symm

/-- The collapsed fibre contains exactly the displayed hub, petals and
retained hats. There is no extra vertex hidden by the representation. -/
theorem erased_cases (v : OrbitFace original.toRotationSystem)
    (erased : quotient original minimal d degree pairs profile v = none) :
    v = d.fst ∨ (∃ i : Index n, v = petal original minimal d i) ∨
      v ∈ EvenWheelIndependentHats.retained original minimal d degree pairs profile := by
  by_cases hub : v = d.fst
  · exact Or.inl hub
  by_cases rim : ∃ i : Index n, v = petal original minimal d i
  · exact Or.inr (Or.inl rim)
  right; right
  by_contra not_hat
  have live := EvenWheelHatPaths.outside_of_noncore original minimal d degree pairs profile v
    hub (by simpa only [not_exists] using rim) not_hat
  exact live erased

/-- Every actual attachment of the contracted piece reaches the same
root inside the surviving exterior. -/
theorem boundary_to_root (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs)
    (u : OrbitFace original.toRotationSystem)
    (removed : u ∉ Remaining original minimal d degree pairs profile)
    (v : Remaining original minimal d degree pairs profile)
    (edge : (graph original minimal).Adj u v.val) :
    ((graph original minimal).induce (Remaining original minimal d degree pairs profile)).Reachable
      v (freeVertex original minimal d degree pairs profile 0) := by
  have erased : quotient original minimal d degree pairs profile u = none := not_ne_iff.mp removed
  rcases erased_cases original minimal d degree pairs profile u erased with hub | rim | kept
  · subst u
    obtain ⟨i, hi⟩ := WheelNeighborhood.covers (rotation original minimal) d
      (MinimalExceptionalEmbedding.cyclic original minimal) degree edge
    exact (EvenWheelHatPaths.outside_ne_petal original minimal d degree pairs profile
      v.val v.property i hi.symm).elim
  · obtain ⟨i, rfl⟩ := rim
    let exterior : EvenWheelNativeRepair.Exterior original minimal d (n := n) :=
      ⟨v.val, EvenWheelHatPaths.outside_ne_hub
        original minimal d degree pairs profile v.val v.property,
        fun j => EvenWheelHatPaths.outside_ne_petal original minimal d degree pairs profile
          v.val v.property j⟩
    rcases EvenWheelNativeRepair.attachments original minimal d degree pairs profile disjoint
        i exterior edge with hat | eq
    · exact (v.property (EvenWheelHatPaths.retained_erased
        original minimal d degree pairs profile v.val hat)).elim
    · have scalar := congrArg
        (fun x : EvenWheelNativeRepair.Exterior original minimal d (n := n) => x.val) eq
      have same : v = freeVertex original minimal d degree pairs profile i := Subtype.ext scalar
      rw [same]
      exact free_to_free original minimal d degree pairs profile disjoint i 0
  · rcases kept with ⟨i, hi, eq⟩
    change hat original minimal d degree pairs profile i = u at eq
    have actual : (graph original minimal).Adj
        (hat original minimal d degree pairs profile i) v.val := by
      rw [eq]
      exact edge
    exact (hat_neighbor_to_free original minimal d degree pairs profile i hi v actual).trans
      (free_to_free original minimal d degree pairs profile disjoint i 0)

theorem ambient_connected : (graph original minimal).Connected := by
  rw [MinimalExceptionalEmbedding.graph_eq_coverage_dual]
  exact GoertzelV24PrimalCycleFacialBond.orbitFaceDualGraph_connected original
    minimal.toBridgelessSphericalCubicMapData

/-- **Native complement connectedness.** The whole surviving exterior is
connected, uniformly in circumference and in the arbitrary hat degrees. -/
theorem connected (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) :
    ((graph original minimal).induce
      (Remaining original minimal d degree pairs profile)).Connected :=
  ConnectedRegionBoundary.connected (graph original minimal)
    (Remaining original minimal d degree pairs profile)
    (freeVertex original minimal d degree pairs profile 0) (ambient_connected original minimal)
    (boundary_to_root original minimal d degree pairs profile disjoint)

end
end FourColor.EvenWheelExteriorConnected
