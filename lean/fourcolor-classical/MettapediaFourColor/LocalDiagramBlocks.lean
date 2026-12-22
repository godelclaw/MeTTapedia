import MettapediaFourColor.LocalDiagramPrice

/-!
# Changes charged once within each block

A block selects any collection of nodes. Charge for a spatial edge
once if its bit varies on the block, however often it changes there.
Blocks may overlap. Add an arbitrary common price for individual links.
-/

namespace FourColor.Augment.Local.Diagram
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
variable {ι V κ : Type}

def Mixed (U A : Finset ι) := (∃ i ∈ U, i ∈ A) ∧ ∃ j ∈ U, j ∉ A

private theorem one {U A B : Finset ι} (h : Mixed U (A \ B)) :
    Mixed U A ∨ Mixed U B := by
  obtain ⟨⟨i,u,v⟩,j,s,t⟩ := h
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp v
  by_cases k : j ∈ A
  · have l : j ∈ B := Classical.byContradiction fun n => t (Finset.mem_sdiff.mpr ⟨k,n⟩)
    exact .inr ⟨⟨j,s,l⟩,i,u,b⟩
  exact .inl ⟨⟨i,u,a⟩,j,s,k⟩

private theorem both {U A B : Finset ι} (h : Mixed U (A \ B)) (g : Mixed U (B \ A)) :
    Mixed U A := by
  obtain ⟨i,u,v⟩ := h.1
  obtain ⟨j,s,t⟩ := g.1
  exact ⟨⟨i,u,(Finset.mem_sdiff.mp v).1⟩,j,s,(Finset.mem_sdiff.mp t).2⟩

def toll (p : ℕ) (U A : Finset ι) := if Mixed U A then p else 0

theorem toll_trim (p : ℕ) (U A B : Finset ι) :
    toll p U (A \ B) + toll p U (B \ A) ≤ toll p U A + toll p U B := by
  unfold toll
  by_cases l : Mixed U (A \ B)
  · by_cases r : Mixed U (B \ A)
    · simp [l,r,both l r,both r l]
    rcases one l with a|b
    · simp [l,r,a]
    simp [l,r,b]
  by_cases r : Mixed U (B \ A)
  · rcases one r with b|a
    · simp [l,r,b]
    simp [l,r,a]
  simp [l,r]

variable [Fintype ι] [Fintype κ]

def combined (w : ι → ι → ℕ) (U : κ → Finset ι) (p : κ → ℕ) (A : Finset ι) :=
  cost w A + ∑ j, toll (p j) (U j) A

theorem combined_trim (w : ι → ι → ℕ) (U : κ → Finset ι) (p : κ → ℕ) (A B : Finset ι) :
    combined w U p (A \ B) + combined w U p (B \ A) ≤ combined w U p A + combined w U p B := by
  unfold combined
  rw [add_add_add_comm,add_add_add_comm (cost w A)]
  apply Nat.add_le_add (trim w A B)
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => toll_trim _ _ _ _

variable [Fintype V] [DecidableEq V]

def used (U : Finset ι) (M : ι → SimpleGraph V) : Finset (Sym2 V) :=
  Finset.univ.filter fun e => Mixed U (live M e)

omit [DecidableEq V] in
theorem used_iff (U : Finset ι) (M : ι → SimpleGraph V) (x y : V) :
    s(x, y) ∈ used U M ↔ ∃ i ∈ U, ∃ j ∈ U, Change (M i) (M j) x y := by
  simp only [used,Finset.mem_filter,Finset.mem_univ,true_and,Mixed,live,mem_edgeSet]
  constructor
  · rintro ⟨⟨i,u,h⟩,j,v,k⟩
    exact ⟨i,u,j,v,.inl ⟨h,k⟩⟩
  rintro ⟨i,u,j,v,h|h⟩
  · exact ⟨⟨i,u,h.1⟩,j,v,h.2⟩
  exact ⟨⟨j,v,h.1⟩,i,u,h.2⟩

theorem combined_eq (w : ι → ι → ℕ) (U : κ → Finset ι) (p : κ → ℕ) (M : ι → SimpleGraph V) :
    (∑ e, combined w U p (live M e)) = price w M + ∑ j, p j * (used (U j) M).card := by
  unfold combined
  rw [Finset.sum_add_distrib,price_eq,Finset.sum_comm (f := fun e j => toll (p j) (U j) (live M e))]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold toll used
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm]

theorem blocks {G : SimpleGraph V} (D : DiagramData G ι)
    (w : ι → ι → ℕ) (U : κ → Finset ι) (p : κ → ℕ) :
    ∃ M, (∀ i, Valid D i (M i)) ∧ ∀ N, (∀ i, Valid D i (N i)) →
      price w M + (∑ j, p j * (used (U j) M).card) ≤
      price w N + (∑ j, p j * (used (U j) N).card) := by
  obtain ⟨M,h,best⟩ := combine_for D _ (combined_trim w U p)
  refine ⟨M,h,fun N k => ?_⟩
  rw [← combined_eq,← combined_eq]
  exact Finset.sum_le_sum fun e _ => (best e).best _ (support D k e)

end
end FourColor.Augment.Local.Diagram
