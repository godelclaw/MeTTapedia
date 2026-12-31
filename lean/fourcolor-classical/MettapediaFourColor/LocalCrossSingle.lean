import MettapediaFourColor.LocalCrossSimple
import MettapediaFourColor.LocalCrossCurrentSplit

/-!
# One simple circuit suffices for two fixed openings

Shrink a successful cut without adding even one oriented crossing.
The two inputs and their relative permutation are unchanged. The set
of faces assigned to each input may change.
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

namespace Moment

variable {H : SimpleGraph (Face D)}

namespace Bypass
open Sign.Net.Crossing

variable {x y i j : Face D} {S : Face D → Prop}

def rim (D : Data G) (S : Face D → Prop) : Set G.Dart :=
  {d | S (left D d) ∧ ¬ S (outer D d)}

def Simple (D : Data G) (S : Face D → Prop) :=
  Circuit D.toRotationSystem (rim D S)

include sphere in
theorem trim (hx : S x) (hi : ¬ S i) :
    ∃ B, B x ∧ ¬ B i ∧ Simple D B ∧ rim D B ⊆ rim D S := by
  let R := D.toRotationSystem
  have lt : (yes ∘ S) i < (yes ∘ S) x := by simp [yes,hi,hx]
  obtain ⟨t,h,l⟩ := least R lt
  let B (j : Face D) := t j = 1
  have e : rim D B = downs R t := by
    ext d
    change (B (left D d) ∧ ¬B (outer D d)) ↔ t (outer D d) < t (left D d)
    rcases h.2.1 (left D d) with s|s <;> rcases h.2.1 (outer D d) with r|r <;>
      norm_num [B,s,r]
  have k := h.1
  have r : B x ∧ ¬B i := by
    rcases h.2.1 x with s|s <;> rcases h.2.1 i with w|w <;>
      revert k <;> norm_num [B,s,w]
  refine ⟨B,r.1,r.2,?_,?_⟩
  · rw [Simple,e]
    exact circuit R sphere h
  rw [e]
  intro d u
  have a : yes (S (outer D d)) < yes (S (left D d)) := l u
  change S (left D d) ∧ ¬ S (outer D d)
  by_cases k : S (left D d) <;> by_cases b : S (outer D d) <;> norm_num [yes,k,b] at *

theorem boundary (a : ReadsGraph D H) :
    record D p q (rim D S) = Push.Table H p q S := by
  funext b c
  apply propext
  constructor
  · rintro ⟨d,h,rfl,rfl⟩
    exact ⟨_,_,h.1,h.2,(a _ _).mpr ⟨d,rfl,rfl⟩,rfl,rfl⟩
  rintro ⟨k,l,s,t,h,rfl,rfl⟩
  obtain ⟨d,rfl,rfl⟩ := (a _ _).mp h
  exact ⟨d,⟨s,t⟩,rfl,rfl⟩

theorem splice_iff (a : ReadsGraph D H) (first : Defect H x y p)
    (last : Defect H i j q) (hx : S x) (hi : ¬ S i) (σ : Equiv.Perm Ink) :
    Vertex.Proper H (Push.splice S p q σ) ↔
      ∀ d ∈ rim D S, σ (q (left D d)) ≠ p (outer D d) := by
  constructor
  · intro proper d on
    have := proper ((a _ _).mpr ⟨d,rfl,rfl⟩)
    simpa [Push.splice,on.1,on.2] using this
  intro allowed k l h
  unfold Push.splice
  split_ifs with b c c
  · intro same
    rcases last.2 h (σ.injective same) with ⟨rfl,_⟩|⟨_,rfl⟩
    · exact hi b
    exact hi c
  · obtain ⟨d,rfl,rfl⟩ := (a _ _).mp h
    exact allowed d ⟨b,c⟩
  · obtain ⟨d,rfl,rfl⟩ := (a _ _).mp h.symm
    exact (allowed d ⟨c,b⟩).symm
  intro same
  rcases first.2 h same with ⟨rfl,_⟩|⟨_,rfl⟩
  · exact b hx
  exact c hx

include sphere in
theorem single (a : ReadsGraph D H) (first : Defect H x y p)
    (last : Defect H i j q) (hx : S x) (hi : ¬ S i)
    {σ : Equiv.Perm Ink} (ok : Vertex.Proper H (Push.splice S p q σ)) :
    ∃ B, B x ∧ ¬ B i ∧ Simple D B ∧ rim D B ⊆ rim D S ∧
      Vertex.Proper H (Push.splice B p q σ) := by
  obtain ⟨B,u,v,h,sub⟩ := trim sphere hx hi
  exact ⟨B,u,v,h,sub,(splice_iff a first last u v σ).mpr
    (fun d hd => (splice_iff a first last hx hi σ).mp ok d (sub hd))⟩

end Bypass
end Moment
end
end FourColor.Augment.Local.Port.Dual
