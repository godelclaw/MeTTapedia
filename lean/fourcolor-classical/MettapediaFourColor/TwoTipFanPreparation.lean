import MettapediaFourColor.SingletonKempeRecolour

/-!
# One shared exterior makes two distinct fan tips differ

The rigid attachments all have the hub colour. The two tips either are
adjacent, or the first tip sees only rigid attachments and one extra
vertex. A singleton component exchange then separates their colours while
retaining the same rigid field and every vertex's avoidance of the hub
colour. The second tip and the whole remaining exterior stay fixed.
-/
namespace FourColor.TwoTipFanPreparation

open SimpleGraph Color
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem fresh : ∀ a b c : Color, ∃ d : Color, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide +kernel

variable {V : Type*} {G : SimpleGraph V} (C : G.Coloring Color)
  (rigid : Set V) (hub : Color) (a b extra : V)
  (different : a ≠ b) (first : C a ≠ hub)
  (constant : ∀ w ∈ rigid, C w = hub)
  (geometry : G.Adj a b ∨ ∀ w, G.Adj a w → w ∈ rigid ∨ w = extra)

include different first constant geometry in
theorem prepare : ∃ D : G.Coloring Color, ∃ h : History C D,
    h.length ≤ 1 ∧ D a ≠ D b ∧
      (∀ w ∈ rigid, D w = hub) ∧
      (∀ w, C w ≠ hub → D w ≠ hub) ∧
      ∀ w, w ≠ a → D w = C w := by
  classical
  by_cases apart : C a ≠ C b
  · exact ⟨C,.refl C,by change (0 : ℕ) ≤ 1; decide,apart,constant,
      fun _ h => h,fun _ _ => rfl⟩
  have same : C a = C b := not_ne_iff.mp apart
  have star := geometry.resolve_left (fun edge => C.valid edge same)
  obtain ⟨q,notHub,notSecond,notExtra⟩ := fresh hub (C b) (C extra)
  have allowed (w : V) (edge : G.Adj a w) : C w ≠ q := by
    rcases star w edge with member | equal
    · rw [constant w member]
      exact notHub.symm
    · rw [equal]
      exact notExtra.symm
  obtain ⟨D,h,length,values⟩ := SingletonKempeRecolour.recolour C a q allowed
  have atFirst : D a = q := by rw [values,ite_eq_left rfl]
  have atSecond : D b = C b := by rw [values,ite_eq_right different.symm]
  refine ⟨D,h,length,?_,?_,?_,?_⟩
  · rw [atFirst,atSecond]
    exact notSecond
  · intro w member
    have away : w ≠ a := by
      intro equal
      exact first (equal ▸ constant w member)
    rw [values,ite_eq_right away,constant w member]
  · intro w old
    rw [values]
    split_ifs
    · exact notHub
    · exact old
  · intro w away
    rw [values,ite_eq_right away]

end
end FourColor.TwoTipFanPreparation
