import MettapediaFourColor.AntiprismDegrees

/-!
# Exact ring adjacency of capped antiprisms

The ring edges and the two diagonal orientations are read from native
darts. These equations supply independence of geometrically selected sites.
-/

namespace FourColor.AntiprismDarts

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness
open GoertzelV24RotationSpliceConstructor

noncomputable section
attribute [local instance] Classical.propDecidable

variable {I : Type*} [Fintype I] [DecidableEq I] (c : Equiv.Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i)

theorem pole_adj (pole : Bool) (i : I) :
    (rotationPrimalGraph (system c root noFixed)).Adj (.inr pole) (.inl (pole,i)) := by
  cases pole
  · exact ⟨(0,i),rfl,rfl⟩
  · exact ⟨(2,i),rfl,rfl⟩

theorem belt_adj (i : I) :
    (rotationPrimalGraph (system c root noFixed)).Adj (.inl (false,i)) (.inl (true,i)) :=
  ⟨(8,i),rfl,rfl⟩

theorem poles_not_adj (p q : Bool) :
    ¬ (rotationPrimalGraph (system c root noFixed)).Adj (.inr p) (.inr q) := by
  rintro ⟨⟨k,i⟩,first,second⟩
  change source c (k,i) = _ at first
  change source c (flip (k,i)) = _ at second
  fin_cases k <;> simp [source,flip] at first second

theorem pole_other_not_adj (p : Bool) (i : I) :
    ¬ (rotationPrimalGraph (system c root noFixed)).Adj (.inr p) (.inl (!p,i)) := by
  rintro ⟨⟨k,j⟩,first,second⟩
  change source c (k,j) = _ at first
  change source c (flip (k,j)) = _ at second
  cases p <;> fin_cases k <;> simp [source,flip] at first second

theorem top_adj (i j : I) :
    (rotationPrimalGraph (system c root noFixed)).Adj
      (.inl (false,i)) (.inl (false,j)) ↔ c i = j ∨ c j = i := by
  constructor
  · rintro ⟨⟨k,t⟩,first,second⟩
    change source c (k,t) = _ at first
    change source c (flip (k,t)) = _ at second
    fin_cases k <;> simp [source,flip] at first second
    · exact Or.inl (first.symm ▸ second)
    · exact Or.inr (second.symm ▸ first)
  · rintro (same | same)
    · refine ⟨(4,i),rfl,?_⟩
      change Sum.inl (false,c i) = _
      rw [same]
    · exact ⟨(5,j),by simpa only [system,raw,RewiredDartSystem.toRotationSystem,source,same],rfl⟩

theorem bottom_adj (i j : I) :
    (rotationPrimalGraph (system c root noFixed)).Adj
      (.inl (true,i)) (.inl (true,j)) ↔ c i = j ∨ c j = i := by
  constructor
  · rintro ⟨⟨k,t⟩,first,second⟩
    change source c (k,t) = _ at first
    change source c (flip (k,t)) = _ at second
    fin_cases k <;> simp [source,flip] at first second
    · exact Or.inl (first.symm ▸ second)
    · exact Or.inr (second.symm ▸ first)
  · rintro (same | same)
    · refine ⟨(6,i),rfl,?_⟩
      change Sum.inl (true,c i) = _
      rw [same]
    · exact ⟨(7,j),by simpa only [system,raw,RewiredDartSystem.toRotationSystem,source,same],rfl⟩

theorem cross_adj (i j : I) :
    (rotationPrimalGraph (system c root noFixed)).Adj
      (.inl (false,i)) (.inl (true,j)) ↔ i = j ∨ i = c j := by
  constructor
  · rintro ⟨⟨k,t⟩,first,second⟩
    change source c (k,t) = _ at first
    change source c (flip (k,t)) = _ at second
    fin_cases k <;> simp [source,flip] at first second
    · exact Or.inl (first.symm.trans second)
    · exact Or.inr (first.symm.trans (congrArg c second))
  · rintro (rfl | same)
    · exact ⟨(8,i),rfl,rfl⟩
    · exact ⟨(10,j),by simpa only [system,raw,RewiredDartSystem.toRotationSystem,source,same],rfl⟩

end
end FourColor.AntiprismDarts
