import MettapediaFourColor.LocalPortArcDivision
import MettapediaFourColor.LocalPortWheelRule

/-!
# An open wheel rule with no upper bound at the retained petal

The actual degree of that petal determines the total length of
the full wheel. The shortened boundary and its strategy depend
only on the other degrees.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k s : ℕ} [NeZero k]
namespace Arc


theorem fit (O : Layout n (s + 2)) (h : Span O)
    (u : Index n → ℕ) (pos : ∀ i, 0 < u i)
    (same : ∀ i, i ≠ last n → u i = O.width i) :
    ∃ k : ℕ, ∃ _nz : NeZero k, ∃ L : Layout n k, L.width = u ∧ Align O L := by
  let k := ∑ i, u i
  have large : 0 < k := Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty
  have _ : NeZero k := ⟨large.ne'⟩
  exact ⟨k,inferInstance,Row.shell u k,rfl,h,⟨⟨pos,rfl⟩,fun _ => rfl⟩,same⟩

end Arc
end
end FourColor.Augment.Local.Port.Wheel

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
local instance retainedArcEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance retainedArcAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance retainedArcN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance retainedArcF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

theorem arc_rule {n s : ℕ} (O : Layout n (s + 2)) (h : Arc.Span O)
    {T} (t : Arc.Allowed O T) (solve : Arc.Solves O T)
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
  refine Native.arc_finish D sm a d degree ?_ t solve long (supply A small pt d.fst)
  intro i
  rw [eq]
  exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) (low i))).symm

end
end FourColor.Augment.Local.Port.Wheel
