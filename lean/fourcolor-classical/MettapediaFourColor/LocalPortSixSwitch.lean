import MettapediaFourColor.LocalPortSixChoice

/-!
# An exchange at three consecutive positions

One matching misses the middle position and a fourth position.
Another misses the two neighbours. Change the first matching on
the entire alternating path from the fourth position. The other
end is one of the three positions. Whichever it is, the new gaps
can be filled by at most one rim edge.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Moment.Phase.Region.Splice Moment.Phase.Region.Splice.Barrier
variable {V : Type} [Fintype V] [DecidableEq V] {G M N Q : SimpleGraph V}
  {w : Fin 6 ↪ V} {i j k l : Fin 6} {r : V → F2} {W : Finset V}

namespace Clean

def EndSet (G Q : SimpleGraph V) (w : Fin 6 ↪ V) :=
  OutsidePair G Q ∅ ∨ ∃ t, OutsidePair G Q {w t,w (t + 1)}

def togglePath (M N : SimpleGraph V) (x : V) :=
  Moment.Phase.Region.Cut.sew ((Bridge.diff M N).Reachable x) N M

attribute [local instance 2100] Subtype.fintype

theorem gaps (a : Clean G M w i j) (b : Clean G N w k l)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    let Q := togglePath M N (w i)
    OutsidePair G Q ∅ ∨ OutsidePair G Q {w j,w k} ∨ OutsidePair G Q {w j,w l} := by
  have li := leaf_right a.toOutsidePair b.toOutsidePair (i := w i)
    (by simp) (by simp [ik,il])
  have lj := leaf_right a.toOutsidePair b.toOutsidePair (i := w j)
    (by simp) (by simp [jk,jl])
  have lk := leaf_left a.toOutsidePair b.toOutsidePair (i := w k)
    (by simp [ik.symm,jk.symm]) (by simp)
  have ll := leaf_left a.toOutsidePair b.toOutsidePair (i := w l)
    (by simp [il.symm,jl.symm]) (by simp)
  let P := (Bridge.diff M N).Reachable (w i)
  have pi : P (w i) := .rfl
  have closed : Bridge.Closed M N P := Bridge.component M N _
  obtain ⟨t,⟨ti,dt,pt⟩,uniq⟩ :=
    Cap.other_leaf (change_cap a.toOutsidePair b.toOutsidePair) li
  have key := leaf_source a.toOutsidePair b.toOutsidePair dt
  have options : t = w j ∨ t = w k ∨ t = w l := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at key
    tauto
  have pj : P (w j) ↔ w j = t :=
    ⟨fun h => uniq _ ⟨w.injective.ne ij.symm,lj,h⟩,fun h => h.symm ▸ pt⟩
  have pk : P (w k) ↔ w k = t :=
    ⟨fun h => uniq _ ⟨w.injective.ne ik.symm,lk,h⟩,fun h => h.symm ▸ pt⟩
  have pl : P (w l) ↔ w l = t :=
    ⟨fun h => uniq _ ⟨w.injective.ne il.symm,ll,h⟩,fun h => h.symm ▸ pt⟩
  have read (x : V) :
      (@ite Prop (P x) (Classical.propDecidable _) (x ∈ ({w k,w l} : Finset V))
        (x ∈ ({w i,w j} : Finset V))) ↔
      (x = w j ∧ w j ≠ t) ∨ (x = w k ∧ w k = t) ∨ (x = w l ∧ w l = t) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    split <;> grind
  rcases options with rfl|rfl|rfl
  · left
    refine a.toOutsidePair.combine b.toOutsidePair closed (fun x => ?_)
    rw [read]
    simp [jk.symm,jl.symm]
  · right; left
    refine a.toOutsidePair.combine b.toOutsidePair closed (fun x => ?_)
    rw [read]
    simp [jk,kl.symm]
  right; right
  refine a.toOutsidePair.combine b.toOutsidePair closed (fun x => ?_)
  rw [read]
  simp [jl,kl]

theorem fork (a : Clean G M w i (j + 1)) (b : Clean G N w j (j + 2))
    (off : i ≠ j ∧ i ≠ j + 1 ∧ i ≠ j + 2) :
    EndSet G (togglePath M N (w i)) w := by
  obtain ⟨u,v,z⟩ := (show ∀ j : Fin 6,
    j + 1 ≠ j ∧ j + 1 ≠ j + 2 ∧ j ≠ j + 2 by decide) j
  rcases gaps a b off.2.1 off.1 off.2.2 u v z with done|one|two
  · exact .inl done
  · exact .inr ⟨j,by rwa [Finset.pair_comm]⟩
  exact .inr ⟨j + 1,by
    rwa [(show ∀ t : Fin 6, t + 1 + 1 = t + 2 by decide) j]⟩

theorem free_move (a : Clean G M w i j) (b : Clean G N w k l) (x : V) :
    ∀ t, ¬ (togglePath M N x).Adj (w t) (w (t + 1)) := by
  intro t e
  rw [togglePath,(Bridge.component M N x).incidence] at e
  split at e
  · exact b.free t e
  exact a.free t e

omit [Fintype V] in
theorem EndSet.pairs (h : EndSet G Q w) : PairingChange G Q := by
  rcases h with done|⟨_,one⟩
  · exact done.toPairingChange
  exact one.toPairingChange

variable [DecidableRel G.Adj]

theorem EndSet.gain (g : Geometry G) (state : Narrow G r W) (h : EndSet G Q w)
    (side : ∀ t, G.Adj (w t) (w (t + 1))) (free : ∀ t, ¬ Q.Adj (w t) (w (t + 1)))
    (safe : ¬Remote (G \ Q) w) : ∃ q', Better G r q' := by
  rcases h with done|⟨t,one⟩
  · have ar : Around G Q w := by
      exact ⟨⟨done.toPairingChange,fun x => done.meet x (by simp)⟩,
        connect (i := 0) (fun t _ => ⟨side t,free t⟩)⟩
    exact ar.gain g 0 state safe
  exact Clean.gain g ⟨one,free,safe⟩ side state

end Clean

end
end FourColor.Augment.Local.Port.Dual
