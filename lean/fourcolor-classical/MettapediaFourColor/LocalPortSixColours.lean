import MettapediaFourColor.LocalPortSixStrands

/-!
# Three simultaneous matchings from one exterior field

The colour omitted on the spokes pairs precisely the vertices
outside the hexagon. The other two colours use four and two spokes.
All three are read from the same labelled edges before any switch.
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
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)
open Moment.Six (PairAt)

open Moment.Phase.Region.Splice Moment.Phase.Region.Splice.Barrier

namespace Cycle
variable (c : Cycle D u d)
include sphere g c

theorem gaps_for {a : Ink} (na : a ≠ 0) (onrim : left D m = u)
    (s : Opened G m.fst m.snd f) {W : Finset V}
    (sub : W ⊆ rimSet (bases sphere g c))
    (use : ∀ l, f (spoke D (d l)).edge = a ↔ (d l).snd ∉ W) :
    OutsidePair G (slice D u f a) W := by
  refine ⟨slice_pair sphere g onrim s a,?_,?_⟩
  · intro x y e h
    obtain ⟨l,_,eq⟩ := Finset.mem_image.mp (sub h)
    change (d l).snd = x at eq
    subst x
    obtain rfl := only_spoke sphere g (c.mem l) e.1 e.2.1
    exact (use l).mp e.2.2 h
  intro x ne
  by_cases on : present D u x
  · obtain ⟨e,r,rfl⟩ := on
    obtain ⟨l,rfl⟩ := c.onto e ((on_rim _).mpr r)
    exact ⟨_,(spoke D (d l)).adj,spoke_off sphere g (c.mem l),(use l).mpr ne⟩
  exact slice_meet g onrim s na on

theorem three_slices (onrim : left D m = u) (s : Opened G m.fst m.snd f)
    (sp : TwoSpokes D d f i j) :
    ∃ B M N, Clean.Split G B M N (bases sphere g c) i j := by
  obtain ⟨a,b,na,nb,diff,t⟩ := sp
  obtain ⟨z,nz,za,zb⟩ :=
    (show ∀ x y : Ink, ∃ z, z ≠ 0 ∧ z ≠ x ∧ z ≠ y by decide) a b
  let w := bases sphere g c
  have free (x : Ink) (k : Fin 6) : ¬(slice D u f x).Adj (w k) (w (k+1)) := by
    intro e
    apply e.2.1
    refine ⟨d (k+1),?_,c.mem _⟩
    change s((d (k+1)).fst,(d (k+1)).snd) = s((d k).snd,(d (k+1)).snd)
    rw [sides c]
  refine ⟨slice D u f z,slice D u f a,slice D u f b,
    ⟨gaps_for sphere g c nz onrim s (Finset.Subset.refl _) ?_,
      slice_outside sphere g c na onrim s ?_,
      gaps_for sphere g c nb onrim s Finset.sdiff_subset ?_,
      fun _ _ e v => za (e.2.2.symm.trans v.2.2),
      fun _ _ e v => zb (e.2.2.symm.trans v.2.2),free _,free _⟩⟩
  · intro k
    change _ ↔ w k ∉ rimSet w
    rw [t]
    split <;> simp [Barrier.on_rim,za.symm,zb.symm]
  · intro k
    rw [t]
    split <;> simp_all [diff.symm]
  intro k
  change _ ↔ w k ∉ rimSet w \ ({w i,w j} : Finset V)
  simp only [t,Finset.mem_sdiff,Barrier.on_rim,Finset.mem_insert,Finset.mem_singleton,
    w.injective.eq_iff,true_and,not_not]
  split <;> simp_all

end Cycle
end
end FourColor.Augment.Local.Port.Dual
