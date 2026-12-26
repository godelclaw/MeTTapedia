import MettapediaFourColor.LocalPortSixCommon

/-!
# Changing the majority colour while retaining the absent colour

One colour is absent from the spokes and pairs the whole exterior.
The other two each pair the exterior and use complementary sets of
spokes. Exchange the latter on any union of whole components.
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

variable {B : SimpleGraph V} {P : V → Prop}
open Moment.Phase.Region

def Avoids (B M : SimpleGraph V) := ∀ ⦃x y⦄, B.Adj x y → ¬M.Adj x y

def Hosts (G B : SimpleGraph V) (w : Fin 6 ↪ V) (i j : Fin 6) :=
  ∃ M, Clean G M w i j ∧ Avoids B M

structure Split (G B M N : SimpleGraph V) (w : Fin 6 ↪ V) (i j : Fin 6) : Prop where
  third : OutsidePair G B (rimSet w)
  first : OutsidePair G M {w i,w j}
  second : OutsidePair G N (rimSet w \ {w i,w j})
  one : Avoids B M
  two : Avoids B N
  free : ∀ t, ¬M.Adj (w t) (w (t + 1))
  other : ∀ t, ¬N.Adj (w t) (w (t + 1))

namespace Split
variable (s : Split G B M N w i j)
include s

omit [Fintype V] in
theorem retain (cl : Bridge.Closed M N P) :
    Avoids B (Cut.sew P N M) ∧ ∀ t, ¬(Cut.sew P N M).Adj (w t) (w (t + 1)) := by
  constructor
  · intro x y b e
    rw [cl.incidence] at e
    split at e
    · exact s.two b e
    exact s.one b e
  intro t e
  rw [cl.incidence] at e
  split at e
  · exact s.other t e
  exact s.free t e

omit [Fintype V] in
theorem switch (cl : Bridge.Closed M N P) (sub : W ⊆ rimSet w)
    (test : ∀ t, w t ∈ W ↔ if P (w t) then ¬(t = i ∨ t = j) else t = i ∨ t = j) :
    OutsidePair G (Cut.sew P N M) W := by
  refine s.first.combine s.second cl (fun x => ?_)
  by_cases on : x ∈ rimSet w
  · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp on
    simpa only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
      w.injective.eq_iff,on,true_and] using test t
  have off : x ∉ W := fun m => on (sub m)
  have miss (t) : x ≠ w t := fun e => on (e.symm ▸ Barrier.on_rim w t)
  simp [on,off,miss]

theorem offer (cl : Bridge.Closed M N P)
    (test : ∀ t, t = k ∨ t = l ↔ if P (w t) then ¬(t = i ∨ t = j) else t = i ∨ t = j) :
    Hosts G B w k l := by
  obtain ⟨av,free⟩ := s.retain cl
  refine ⟨_,⟨s.switch cl ?_ ?_,free,paired s.third av⟩,av⟩
  · intro x e
    rcases (show x = w k ∨ x = w l by simpa using e) with rfl|rfl <;> exact Barrier.on_rim w _
  intro t
  simpa only [Finset.mem_insert,Finset.mem_singleton,w.injective.eq_iff] using test t

theorem current : Hosts G B w i j :=
  ⟨_,⟨s.first,s.free,paired s.third s.one⟩,s.one⟩

attribute [local instance 2100] Subtype.fintype

omit [Fintype V] in
theorem partner [Finite V] (x : Fin 6) : ∃ t, t ≠ x ∧
    ∀ a, (Bridge.diff M N).Reachable (w x) (w a) ↔ a = x ∨ a = t := by
  let _ := Fintype.ofFinite V
  have leaf (a) : (Bridge.diff M N).degree (w a) = 1 := by
    by_cases h : w a ∈ ({w i,w j} : Finset V)
    · exact leaf_right s.first s.second h (by simp [h])
    exact leaf_left s.first s.second h (Finset.mem_sdiff.mpr ⟨Barrier.on_rim w a,h⟩)
  obtain ⟨z,⟨ne,d,path⟩,uniq⟩ := Cap.other_leaf (change_cap s.first s.second) (leaf x)
  have mem : z ∈ rimSet w := by
    by_contra off
    have miss (a) : z ≠ w a := fun e => off (e.symm ▸ Barrier.on_rim w a)
    exact leaf_source s.first s.second d (by simp [miss,off])
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp mem
  refine ⟨t,fun e => ne (congrArg w e),fun a => ⟨fun h => or_iff_not_imp_left.mpr ?_,?_⟩⟩
  · intro q
    exact w.injective (uniq _ ⟨w.injective.ne q,leaf a,h⟩)
  rintro (rfl|rfl)
  · exact .rfl
  exact path

end Split

end Clean

end
end FourColor.Augment.Local.Port.Dual
