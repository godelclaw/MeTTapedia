import MettapediaFourColor.LocalPortOccurrence
import MettapediaFourColor.LocalPortPaired
import MettapediaFourColor.LocalPortCrossing
import MettapediaFourColor.EvenWheelHatPaths

/-!
# A retained boundary vertex separates its two free neighbours

The proof reads just three successive corners of one petal. To
test the alleged crossing, colour the deleted hub and petals with
binary labels as extensions of the two proposed paths. No geometric
regularity of the rest of the sphere is needed.
-/
namespace FourColor.Augment.Local.Port.Wheel.Native
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24MinimalFaceIntersections
open MinimalExceptionalEmbedding (graph rotation cyclic triangular triangle_facial)
open FourColor.Augment.Local.Port.Dual ExceptionalCoreOrientation ExceptionalOverlap
open EvenWheelBoundaryReading (Index)
open EvenWheelNativeRepair (Exterior exterior free attach hats)
open EvenWheelIndependentHats (petal hat petal_hat_iff)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {n : ℕ} (d : (graph D sm).Dart) (degree : (graph D sm).degree d.fst = n + 5)
  (pairs : Finset (Index n))
  (profile : ∀ i : Index n, (graph D sm).degree (petal D sm d i) =
    if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

theorem corner {u v w : Face D} (h : Corner (rotation D sm) u v w) : cornerAt D u v w := by
  obtain ⟨e,_,step⟩ := h
  obtain ⟨z,hz⟩ := (Crown.Native.dual D sm).surjective ⟨(u,v),e⟩
  have turn : Crown.Native.dual D sm (advance D z) =
      (rotation D sm).vertexRotation (Crown.Native.dual D sm z) :=
    (ActualDualRotation.data_step D.toRotationSystem sm.facesTwoSided
      (pairwiseUniqueSharedInteriorEdges D sm) z).symm
  rw [hz,step] at turn
  exact ⟨z,congrArg (fun r : (graph D sm).Dart => r.fst) hz,
    congrArg (fun r : (graph D sm).Dart => r.snd) hz,
    congrArg (fun r : (graph D sm).Dart => r.snd) turn⟩

def vertex (i : Index n) : Exterior D sm d (n := n) :=
  ⟨hat D sm d degree pairs profile i,
    WheelHatReading.hat_ne_hub _ _ _ _ _ _ i,
    fun j => WheelHatReading.hat_ne_petal _ _ _ _ _ _
      (fun _ _ _ => triangle_facial D sm) i j⟩

theorem member (i : Index n) (keep : i ∉ pairs) :
    vertex D sm d degree pairs profile i ∈ hats D sm d degree pairs profile :=
  ⟨i,keep,rfl⟩

private theorem next2 (i : Index n) : i + 1 + 1 ≠ i := by
  intro eq
  have h := congrArg Fin.val eq
  simp only [Fin.val_add,Fin.val_one] at h
  have : i.val < n+5 := i.isLt
  have div (j : ℕ) (e : j ≤ n+5) : j % (n+5) = if j = n+5 then 0 else j := by
    split
    · subst j; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (by omega)
  rw [div (i.val+1) (by omega)] at h
  split at h
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  rw [div (i.val+1+1) (by omega)] at h
  split at h <;> omega

theorem bypass (k : Index n) (s : Exterior D sm d (n := n))
    (hs : s ∈ hats D sm d degree pairs profile)
    (ne : s ≠ vertex D sm d degree pairs profile k) :
    ∃ j : Index n, j ≠ k ∧ j ≠ k+1 ∧ s ∈ attach D sm d j := by
  obtain ⟨j,_,hj⟩ := hs
  have jk : j ≠ k := fun e => ne (Subtype.ext (hj.symm.trans (congrArg _ e)))
  have inc (l) (h : l = j ∨ l = j+1) : s ∈ attach D sm d l := by
    change (graph D sm).Adj (petal D sm d l) s.val
    rw [← hj]
    exact (petal_hat_iff D sm d degree pairs profile l j).mpr h
  by_cases e : j = k+1
  · exact ⟨j+1,by rw [e]; exact next2 _,fun h => jk (add_right_cancel h),inc _ (.inr rfl)⟩
  exact ⟨j,jk,e,inc _ (.inl rfl)⟩

include degree in
private theorem extend (k : Index n) (c : Exterior D sm d (n := n) → Ink) (a b : Ink) :
    ∃ lab : Face D → Ink, (∀ v : Exterior D sm d (n := n), lab v.val = c v) ∧
      lab d.fst = a ∧ lab (petal D sm d k) = b ∧
      ∀ j : Index n, j ≠ k → lab (petal D sm d j) = a := by
  let S := EvenWheelAmbientModel.exteriorSet (rotation D sm) d (n := n)
  refine ⟨fun v => if h : v ∈ S then c ⟨v,h⟩ else if v = petal D sm d k then b else a,
    fun v => dite_eq_left v.property,?_,?_,?_⟩
  · simp only [dite_eq_right (show d.fst ∉ S from fun h => h.1 rfl),
      ite_eq_right (EvenWheelBoundaryReading.petal_adjacent (rotation D sm) d k).ne]
  · simp only [dite_eq_right (show petal D sm d k ∉ S from fun h => h.2 k rfl),ite_true]
  intro j hj
  simp only [dite_eq_right (show petal D sm d j ∉ S from fun h => h.2 j rfl),
    ite_eq_right (fun h' =>
      hj (EvenWheelBoundaryReading.petal_injective _ _ (cyclic D sm) degree h'))]

/-- If the free neighbours of a retained hat are connected using
their colour pair, the other pair cannot reach any other retained
hat from it. Both paths refer to the same colouring. -/
theorem crossing (k : Index n) (keep : k ∉ pairs)
    (p : Exterior D sm d (n := n) → Ink) :
    Crossing (exterior D sm d) p (hats D sm d degree pairs profile)
      (vertex D sm d degree pairs profile k)
      (free D sm d degree pairs profile (k+1)) (free D sm d degree pairs profile k) := by
  intro t diff same path s hs colour route
  by_contra ne
  obtain ⟨j,jk,ji,adj⟩ := bypass D sm d degree pairs profile k s hs ne
  let x := petal D sm d (n := n)
  let r := vertex D sm d degree pairs profile k
  let f := free D sm d degree pairs profile
  let c := fun v => (bit t (p v), (0:F2))
  obtain ⟨lab,out,hub,base,rest⟩ := extend D sm d degree k c (c r) (c (f (k+1)))
  have diff' : lab d.fst ≠ lab (x k) := by
    rw [hub,base]
    exact fun h => diff (congrArg Prod.fst h)
  have turn {a b c} (h : Corner (rotation D sm) a b c) :=
    Corner.rotate (rotation D sm) (triangular D sm) h
  have h₁ := turn (turn (EvenWheelBoundaryReading.hub_corner _ _ (cyclic D sm) degree k))
  have h₂ := turn (EvenWheelHatPaths.hat_closing_corner D sm d degree pairs profile k keep)
  have h₃ := EvenWheelHatPaths.free_after_hat D sm d degree pairs profile k keep
  obtain ⟨q,flat,cut⟩ := break_chain sm.toBridgelessSphericalCubicMapData (geometry_of_minimal D sm)
    (corner D sm h₁) (corner D sm h₂) (corner D sm h₃) r.property.1.symm lab diff'
  have edge {v w : Face D} (a : (graph D sm).Adj v w) (l : v ≠ x (k+1))
      (r : w ≠ x (k+1)) : (disk D (x (k+1))).Adj v w := ⟨l,r,a.ne,a⟩
  have lift : ∀ ⦃v w⦄, (exterior D sm d (n := n)).Adj v w →
      (disk D (x (k+1))).Adj v.val w.val :=
    fun {v w} h => edge h (v.property.2 _) (w.property.2 _)
  have far (l : Index n) (h : l ≠ k+1) : x l ≠ x (k+1) :=
    fun h' => h (EvenWheelBoundaryReading.petal_injective _ _ (cyclic D sm) degree h')
  rcases cut with a|b
  · apply a
    have e₁ := edge (EvenWheelBoundaryReading.petal_adjacent (rotation D sm) d j)
      (EvenWheelBoundaryReading.petal_adjacent (rotation D sm) d (k+1)).ne (far j ji)
    have e₂ := edge (show (graph D sm).Adj (x j) s.val from adj) (far j ji) (s.property.2 _)
    have eq : c s = c r := congrArg (fun y => (bit t y, (0:F2))) colour
    exact (flat e₁ (hub.trans (rest j jk).symm)).trans
      ((flat e₂ ((rest j jk).trans (eq.symm.trans (out s).symm))).trans
        (flat.path (j := Subtype.val) lift out route).symm)
  apply b
  have e := edge (show (graph D sm).Adj (x k) (f k).val from
      EvenWheelNativeRepair.free_attached D sm d degree pairs profile k)
    (far k (by intro h; exact next2 k ((congrArg (· + 1) h.symm).trans h.symm)))
    ((f k).property.2 _)
  have eq : c (f (k+1)) = c (f k) := congrArg (fun y => (bit t y, (0:F2))) same
  exact (flat e (base.trans (eq.trans (out _).symm))).trans
    (flat.path (j := Subtype.val) lift out path).symm

end
end FourColor.Augment.Local.Port.Wheel.Native
