import MettapediaFourColor.HexBeltWide

/-!
# Two ways to use a triangle of alternating names
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexBelt
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {x y : Rim} {a b c d e f g h t m n u v : Ink}

def Three (x : Rim) := x 0 ≠ x 2 ∧ x 0 ≠ x 4 ∧ x 2 ≠ x 4
def Period (x : Rim) := x 0 = x 3 ∧ x 1 = x 4 ∧ x 2 = x 5
def Flat (x : Rim) := x 1 = x 3 ∧ x 1 = x 5

theorem not_wide {i j k : Fin 6} (a : x i ≠ x j) (b : x i ≠ x k) (c : x j ≠ x k)
    (miss : ¬ Wide x) (t : Fin 6) : x t = x i ∨ x t = x j ∨ x t = x k := by
  by_contra! h
  apply miss
  intro u
  rcases fourth h.1 h.2.1 h.2.2 a b c u with rfl|rfl|rfl|rfl
  · exact ⟨i,rfl⟩
  · exact ⟨j,rfl⟩
  · exact ⟨k,rfl⟩
  exact ⟨t,rfl⟩

theorem trichotomy (X : Proper x) (l : Three x) :
    Period x ∨ Flat x ∨ Wide x ∧ ∃ i, Opp x i := by
  obtain ⟨a,b,c⟩ := l
  by_cases many : Wide x
  · by_cases opposite : ∃ i, Opp x i
    · exact .inr (.inr ⟨many,opposite⟩)
    have ne (i : Fin 6) : x i ≠ x (i+3) := fun h => opposite ⟨i,h⟩
    have only := fourth (X 0).symm (X 1) (ne 1) a b c
    have one : x 3 = x 1 := (((only (x 3)).resolve_left (ne 0).symm).resolve_left
      (X 2).symm).resolve_left (X 3)
    have two : x 5 = x 1 := (((only (x 5)).resolve_left (X 5)).resolve_left
      (ne 2).symm).resolve_left (X 4).symm
    exact .inr (.inl ⟨one.symm,two.symm⟩)
  have f := not_wide a b c many
  left
  exact ⟨((f 3).resolve_right (fun k => k.elim (X 2).symm (X 3))).symm,
    ((f 1).resolve_left (X 0).symm).resolve_left (X 1),
    (((f 5).resolve_left (X 5)).resolve_right (X 4).symm).symm⟩

theorem periodic (X : Proper x) (Y : Proper y) (p : Period x) (w : Three y) : Together x y := by
  obtain ⟨a,b,c⟩ := p
  have n : x 0 ≠ x 2 := a.symm ▸ (show x 3 ≠ x 2 from (X 2).symm)
  obtain ⟨σ,l,m,r⟩ := triple (X 0) n (X 1) w.2.2.symm w.2.1.symm w.1.symm
  have A := (congrArg σ a.symm).trans l
  have B := (congrArg σ b.symm).trans m
  have C := (congrArg σ c.symm).trans r
  refine ⟨σ,?_⟩
  intro i
  fin_cases i
  exacts [⟨l ▸ w.2.1.symm,m ▸ w.1.symm⟩,⟨m ▸ (Y 1).symm,r ▸ Y 0⟩,
    ⟨r ▸ w.1,A ▸ w.2.2.symm⟩,⟨A ▸ (Y 3).symm,B ▸ Y 2⟩,
    ⟨B ▸ w.2.2,C ▸ w.2.1⟩,⟨C ▸ (Y 5).symm,l ▸ Y 4⟩]

theorem flat (X : Proper x) (Y : Proper y) (s : Opp x 0) (h : ¬ Wide x)
    (w : Three y) (f : Flat y) : Together x y := by
  change x 0 = x 3 at s
  have n : x 0 ≠ x 2 := s.symm ▸ (show x 3 ≠ x 2 from (X 2).symm)
  obtain ⟨σ,l,m,r⟩ := triple (X 0) n (X 1) w.2.2.symm w.2.1.symm w.1.symm
  have A := (congrArg σ s.symm).trans l
  have off : ∀ i, σ (x i) ≠ y 1 := by
    intro i
    rcases not_wide (X 0) n (X 1) h i with u|u|u
    · rw [u,l,f.1]
      exact (Y 3).symm
    · rw [u,m]
      exact (Y 1).symm
    rw [u,r]
    exact Y 0
  have B : σ (x 4) ≠ y 4 := A ▸ σ.injective.ne (X 3).symm
  have C : σ (x 5) ≠ y 4 := l ▸ σ.injective.ne (X 5)
  refine ⟨σ,?_⟩
  intro i
  fin_cases i
  exacts [⟨l ▸ w.2.1.symm,m ▸ w.1.symm⟩,⟨off _,off _⟩,
    ⟨r ▸ w.1,A ▸ w.2.2.symm⟩,⟨f.1 ▸ off _,f.1 ▸ off _⟩,
    ⟨B,C⟩,⟨f.2 ▸ off _,f.2 ▸ off _⟩]

end
end FourColor.Augment.Local.Port.Dual.Moment.HexBelt
