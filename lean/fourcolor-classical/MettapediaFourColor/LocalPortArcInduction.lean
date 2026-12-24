import MettapediaFourColor.LocalPortArcQuotient
import MettapediaFourColor.LocalPortArcRule

/-!
# Joint contraction at a wheel with an unrestricted neighbour

Choose the full wheel length from the actual degrees. Only the
remaining petals enter the shortened repair. Minimality is used
once to colour the simultaneous planar quotient.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance openPinsEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance openPinsAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance openPinsN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance openPinsF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

theorem open_rule {n s : ℕ} (O : Layout n (s + 2)) (h : Arc.Span O)
    {J : Type} {pins : Partition n (s + 2) J} (v : Arc.OpenPins pins O) (solve : Arc.Repairs pins O)
    (long : ∀ i : Fin (s + 2), i + 1 + 1 ≠ i)
    (d : (dualGraph A small pt).Dart)
    (degree : (dualGraph A small pt).degree d.fst = n + 5)
    (run : ∀ i : Index n, i ≠ Arc.last n → (dualGraph A small pt).degree
      (petal (rotation (original A small pt) (native A small pt)) d (-i)) = O.width i + 4) :
    False := by
  let D := original A small pt
  let sm := native A small pt
  let u := fun i : Index n => (dualGraph A small pt).degree (petal (rotation D sm) d (-i)) - 4
  have low (i : Index n) : 5 ≤ (dualGraph A small pt).degree (petal (rotation D sm) d (-i)) :=
    (Native.geometry D sm).minimum_degree _
  have pos (i) : 0 < u i := by
    have := low i
    unfold u
    omega
  have same (i) (hi : i ≠ Arc.last n) : u i = O.width i := by
    unfold u D sm
    rw [run i hi,Nat.add_sub_cancel]
  obtain ⟨k,nz,L,eq,a⟩ := Arc.fit O h u pos same
  have profile (i : Index n) : (dualGraph A small pt).degree
      (petal (rotation D sm) d (-i)) = L.width i + 4 := by
    rw [eq]
    exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) (low i))).symm
  obtain ⟨_,_,_,_,_,_,full,_⟩ := Arc.reopen v a (Native.geometry D sm)
    (EvenWheelExteriorConnected.ambient_connected D sm) d degree profile (Region.supply A small pt)
    solve (Native.arc_divides D sm a d degree profile long)
  apply ActualDualContract.not_colorable D sm
  refine ⟨fun e => full e.fst, fun e same => full.valid e.adj same.symm, ?_⟩
  exact fun e => congrArg full ((rotation D sm).vertexRotation_fst e)

end
end FourColor.Augment.Local.Port.Wheel
