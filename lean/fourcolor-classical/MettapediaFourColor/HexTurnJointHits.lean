import MettapediaFourColor.HexTurnDouble
import MettapediaFourColor.HexTurnHits

/-!
# A cover with unrestricted multiplicity away from conflicting gaps
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

variable {S T : V → Prop}

/-- Missing both transversals. -/
def Miss (S T : V → Prop) (x : V) := ¬ S x ∧ ¬ T x

theorem gap_iff :
    Gap (levelFor S 0) (levelFor T 1) x ↔ Miss S T x := by
  by_cases a : S x <;> by_cases b : T x <;>
    simp [Miss,Gap,Mark,levelFor,a,b,zmod2_add_self]

theorem overlap_iff :
    OverlapAt (levelFor S 0) (levelFor T 1) x ↔ S x ∧ T x := by
  by_cases a : S x <;> by_cases b : T x <;>
    simp [OverlapAt,Mark,levelFor,a,b,zmod2_add_self]

variable [G.LocallyFinite]

/-- Every vertex above degree five belongs to at least one set. -/
def HighCovered (G : SimpleGraph V) [G.LocallyFinite] (S T : V → Prop) :=
  ∀ x, G.degree x ≠ 5 → S x ∨ T x

theorem HighCovered.gaps (h : HighCovered G S T) :
    PentagonalGaps G (levelFor S 0) (levelFor T 1) := by
  intro i d z
  have v := gap_iff.mp ⟨d,z⟩
  exact Classical.byContradiction fun k => (h i k).elim v.1 v.2

/-- A local obstruction only counts a missed neighbour of an actual
overlap. There is no condition on the number of overlaps. -/
def Crowd (G : SimpleGraph V) [G.LocallyFinite] (S T : V → Prop) (x : V) :=
  6 ≤ G.degree x ∧ S x ∧ T x ∧
  ∃ y u, y ≠ u ∧ G.Adj x y ∧ G.Adj x u ∧ Miss S T y ∧ Miss S T u

/-- Only two kinds of local interactions have to be avoided.
For the second, count the marked edges with unequal flanks. -/
def Interference (R : Data G) (S T : V → Prop) (x : V) :=
  DoubleAt G (levelFor S 0) (levelFor T 1) x ∨
    CollisionAt R (levelFor S 0) (levelFor T 1) x

theorem Interference.crowd (h : Interference R S T x) : Crowd G S T x := by
  rcases h with ⟨high,m,_,i,j,_,a,b,_,n,f,g,_⟩|⟨high,m,i,j,n,f,g,_⟩
  · exact ⟨high,(overlap_iff.mp m).1,(overlap_iff.mp m).2,i,j,n,f,g,gap_iff.mp a,gap_iff.mp b⟩
  exact ⟨high,(overlap_iff.mp m).1,(overlap_iff.mp m).2,i,j,n,f.1,g.1,
    gap_iff.mp f.2.1,gap_iff.mp g.2.1⟩

theorem no_crowd (h : Complementary G S T) (x) : ¬ Crowd G S T x := by
  rintro ⟨k,s,t,_⟩
  exact (h x (by omega)).mp s t

theorem Complementary.covered (h : Complementary G S T) : HighCovered G S T :=
  fun i k => or_iff_not_imp_right.mpr (h i k).mpr

/-- This includes every old pair, and permits arbitrary overlaps at
large vertices away from the missed sites. -/
def JointHits (R : Data G) :=
  ∃ S T, Transversal G S ∧ Transversal G T ∧ HighCovered G S T ∧
    ∀ x, ¬ Interference R S T x

theorem TwoHits.joint (h : TwoHits G) (R : Data G) : JointHits R := by
  obtain ⟨S,T,a,b,f⟩ := h
  exact ⟨_,_,a,b,f.covered,fun x k => no_crowd f x k.crowd⟩

variable [Finite V] (geo : WheelGeometricDomain.Data R) (disk : DiskCuts R)
include geo disk

/-- Keeping the palette bit wherever the transversals agree on it is
part of the conclusion. -/
theorem merge_hits (s : Transversal G S) (t : Transversal G T) (low : HighCovered G S T)
    (clear : ∀ i, ¬ Interference R S T i) (no : ∀ i, ¬ Plate.Twins G i) :
    ∃ p, Proper G p ∧ Aligned G (levelFor S 0) (levelFor T 1) (fun x => (p x).1) := by
  have a := s.field 0
  have b := t.field 1
  have w := web_of_clear geo a.1 b.1 low.gaps (fun i d => clear i (.inl d)) no
  have ends := w.single geo low.gaps (fun i d => clear i (.inr d))
  exact w.merge geo low.gaps.passages ends disk a b

theorem JointHits.complete (h : JointHits R) (no : ∀ i, ¬ Plate.Twins G i) :
    ∃ p, Proper G p := by
  obtain ⟨_,_,a,b,f,g⟩ := h
  obtain ⟨p,hp,_⟩ := merge_hits geo disk a b f g no
  exact ⟨p,hp⟩

end
end FourColor.HexTurn
