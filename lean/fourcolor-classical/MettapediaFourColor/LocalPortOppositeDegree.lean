import MettapediaFourColor.LocalPortOppositeJump

/-!
# The unselected faces have even length

Around each unselected face, the selection status of the
neighbour alternates at every turn. Counting darts, including
possible repeated neighbours, bounds the remaining degree.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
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

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

namespace Opposite

theorem alternate (s : Cover D A) (off : ¬A x) (h : left D m = x) :
    A (outer D (advance D m)) ↔ ¬A (outer D m) := by
  have t := s m
  unfold one uniqueOf tipAt at t
  rw [h] at t
  tauto

def bare (D : Data G) (A : Face D → Prop) (x : Face D) :=
  (Dual.rim D x).filter (fun l => ¬ A (outer D l))

theorem count_alternating (flip : ∀ l : G.Dart, left D l = x →
    (A (outer D (advance D l)) ↔ ¬A (outer D l))) :
    (Dual.rim D x).card = 2 * (bare D A x).card := by
  let B := bare D A x
  have atB (l : G.Dart) : l ∈ B ↔ left D l = x ∧ ¬ A (outer D l) := by
    unfold B
    rw [bare,Finset.mem_filter,Dual.on_rim]
  have dis : Disjoint B (B.image (advance D)) := by
    rw [Finset.disjoint_left]
    intro l mem h
    obtain ⟨k,w,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨p,q⟩ := (atB k).mp w
    exact ((atB _).mp mem).2 ((flip k p).mpr q)
  have both : Dual.rim D x = B ∪ B.image (advance D) := by
    ext l
    rw [Dual.on_rim,Finset.mem_union,Finset.mem_image]
    constructor
    · intro h
      by_cases a : A (outer D l)
      · let k := D.toRotationSystem.phi.symm l
        have t : advance D k = l := Equiv.apply_symm_apply _ _
        have e : left D k = x := (advance_left k).symm.trans ((congrArg (left D) t).trans h)
        have u := flip k e
        rw [t] at u
        exact .inr ⟨k,(atB _).mpr ⟨e,u.mp a⟩,t⟩
      exact .inl ((atB _).mpr ⟨h,a⟩)
    rintro (a|⟨k,w,rfl⟩)
    · exact ((atB _).mp a).1
    exact (advance_left k).trans ((atB _).mp w).1
  have inj : Function.Injective (advance D) := D.toRotationSystem.phi.injective
  rw [both,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective B inj,two_mul]

theorem double_count (s : Cover D A) (off : ¬ A x) :
    (Dual.rim D x).card = 2 * (bare D A x).card :=
  count_alternating (fun _ e => alternate s off e)

theorem even_outside (s : Cover D A) (off : ¬ A x) :
    Even (Dual.rim D x).card := ⟨_,(double_count s off).trans (two_mul _)⟩

theorem residual_degree (s : Cover D A) (off : ¬ A x) :
    2 * (rest (dualGraph D) A).degree x ≤ (Dual.rim D x).card := by
  rw [double_count s off,← card_neighborFinset_eq_degree]
  apply Nat.mul_le_mul_left
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := bare D A x) (f := outer D))
  intro y h
  obtain ⟨⟨_,m,_,a,rfl⟩,_,sy⟩ := (mem_neighborFinset _ _ _).mp h
  exact Finset.mem_image.mpr ⟨m,Finset.mem_filter.mpr ⟨(Dual.on_rim _).mpr a,sy⟩,rfl⟩

end Opposite


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
