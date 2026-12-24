import MettapediaFourColor.LocalPortRegionSpread

/-!
# Four arbitrary demands have one common matching

Use a nonzero coordinate of the demand sum. It suffices to hit
the corresponding binary test. If the two choices at every edge
both failed, exactly two of the four bits would change on every
edge. Two relative bits then distinguish every pair of adjacent
faces, yielding a complete colouring.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace FourTests

def bit (a : F2) : Ink := (a,0)

theorem project_bit (a : Demand D p) :
    ∃ r : Face D → F2, Demand D (fun u => bit (r u)) ∧
      ∀ u v, p u = p v → r u = r v := by
  have eq (S : Finset (Face D)) :
      (∑ u ∈ S, bit (p u).1) = bit (∑ u ∈ S, p u).1 ∧
      (∑ u ∈ S, bit (p u).2) = bit (∑ u ∈ S, p u).2 := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact ⟨rfl,rfl⟩
    | @insert i T h ih => simp only [Finset.sum_insert h,ih.1,ih.2]; simp [bit]
  obtain ⟨u,v⟩ := eq (oddFaces D)
  by_cases c : (∑ u ∈ oddFaces D, p u).1 = 0
  · refine ⟨fun i => (p i).2,fun e => a (Prod.ext c ?_), fun _ _ h => congrArg Prod.snd h⟩
    exact congrArg Prod.fst (v.symm.trans e)
  exact ⟨fun i => (p i).1,fun e => c (congrArg Prod.fst (u.symm.trans e)),
    fun _ _ h => congrArg Prod.fst h⟩

def paint (r : Fin 4 → Face D → F2) (u : Face D) : Ink :=
  (r 0 u + r 1 u,r 0 u + r 2 u)

theorem distinct (r : Fin 4 → Face D → F2) (u v : Face D)
    (h : width (fun i z => bit (r i z)) u v = 2) : paint r u ≠ paint r v := by
  have law : ∀ a b c d e f g h : F2,
      delta (bit a) (bit e) + (delta (bit b) (bit f) +
      (delta (bit c) (bit g) + delta (bit d) (bit h))) = 2 →
      ((a+b,a+c) : Ink) ≠ (e+f,e+g) := by decide +kernel
  simp only [width,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
  exact law (r 0 u) (r 1 u) (r 2 u) (r 3 u) (r 0 v) (r 1 v) (r 2 v) (r 3 v) h

include sphere g in
theorem colour (r : Fin 4 → Face D → F2)
    (lock : Locked D (fun i u => bit (r i u))) :
    Sound K (Clock.diff (Cap.side D (paint r))) := by
  refine ⟨conservation D sphere g _,?_⟩
  intro i j e eq
  let d : K.Dart := ⟨(i,j),e⟩
  exact distinct r _ _ (constant sphere g lock d)
    ((ink_zero _ _).mp ((diff_at D (paint r) d).symm.trans eq))

include sphere g in
theorem simultaneous (P : Fin 4 → Face D → Ink) (tests : ∀ i, Demand D (P i))
    (all : ∀ i j, K.Adj i j → ∃ F H, Partner K F H i j) :
    ∃ M, Local.Full K M ∧ ∀ i, Hits D M (P i) := by
  choose r a f using fun i => project_bit (tests i)
  by_contra fail
  have lock : Locked D (fun i u => bit (r i u)) := by
    apply locked sphere g a all
    rintro ⟨M,m,h⟩
    refine fail ⟨M,m,fun i => ?_⟩
    obtain ⟨d,e,n⟩ := h i
    exact ⟨d,e,fun k => n (congrArg bit (f i _ _ k))⟩
  have ok := colour sphere g r lock
  have y := ok.ready g (a := (1,0)) (b := (0,1)) (by decide) (by decide) (by decide)
  exact fail ⟨_,y.1,fun i => (tests i).forces ((clean_iff sphere g y.1).mpr y)⟩

end FourTests

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
