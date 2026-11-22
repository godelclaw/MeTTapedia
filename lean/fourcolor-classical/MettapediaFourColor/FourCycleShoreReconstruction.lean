import MettapediaFourColor.FourCycleJointColouring
import MettapediaFourColor.CliqueSeparatorColouring

/-!
# Reconstructing an actual graph across a four-vertex separator

The separator need not be a clique. Both diagonal alternatives on both
shores, with geometric Kempe closure, select compatible complete witnesses.
Every source edge belongs to one shore, so their shared boundary agreement
reconstructs a complete source colouring. Diagonal admission and strict
geometric reduction are not supplied here.
-/
namespace FourColor.FourCycleShoreReconstruction

open FourCycleJointColouring KempeBoundarySplit

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

theorem reconstruct (s left right : Finset V)
    (leftSubset : left ⊆ s) (rightSubset : right ⊆ s) (cover : left ∪ right = s)
    (edges : ∀ ⦃u v⦄, u ∈ left → u ∉ right → v ∈ right → v ∉ left → ¬ G.Adj u v)
    (ports : Fin 4 → V) (onLeft : ∀ i, ports i ∈ left) (onRight : ∀ i, ports i ∈ right)
    (shared : ∀ v, v ∈ left → v ∈ right → ∃ i, ports i = v)
    (leftClosed : KempeClosed (GraphTrace (G.induce (left : Set V))
      (List.ofFn fun i => ⟨ports i, onLeft i⟩)))
    (rightClosed : KempeClosed (GraphTrace (G.induce (right : Set V))
      (List.ofFn fun i => ⟨ports i, onRight i⟩)))
    (cycle : BoundaryCycle G ports)
    (a02 a13 : CliqueSeparatorColouring.ColouringOn G left Color)
    (b02 b13 : CliqueSeparatorColouring.ColouringOn G right Color)
    (aDiagonal02 : a02 ⟨ports 0, onLeft 0⟩ ≠ a02 ⟨ports 2, onLeft 2⟩)
    (aDiagonal13 : a13 ⟨ports 1, onLeft 1⟩ ≠ a13 ⟨ports 3, onLeft 3⟩)
    (bDiagonal02 : b02 ⟨ports 0, onRight 0⟩ ≠ b02 ⟨ports 2, onRight 2⟩)
    (bDiagonal13 : b13 ⟨ports 1, onRight 1⟩ ≠ b13 ⟨ports 3, onRight 3⟩) :
    ∃ a : CliqueSeparatorColouring.ColouringOn G left Color,
      ∃ b : CliqueSeparatorColouring.ColouringOn G right Color,
        ∃ whole : CliqueSeparatorColouring.ColouringOn G s Color,
          (∀ v (h : v ∈ left), whole ⟨v,leftSubset h⟩ = a ⟨v,h⟩) ∧
          (∀ v (h : v ∈ right), whole ⟨v,rightSubset h⟩ = b ⟨v,h⟩) := by
  obtain ⟨a,b,compatible⟩ := FourCycleJointColouring.compatible
    (G.induce (left : Set V)) (fun i => ⟨ports i,onLeft i⟩)
    (G.induce (right : Set V)) (fun i => ⟨ports i,onRight i⟩)
    leftClosed rightClosed cycle cycle a02 a13 b02 b13
    aDiagonal02 aDiagonal13 bDiagonal02 bDiagonal13
  have agrees (v : V) (hl : v ∈ left) (hr : v ∈ right) : a ⟨v,hl⟩ = b ⟨v,hr⟩ := by
    obtain ⟨i,same⟩ := shared v hl hr
    subst v
    exact compatible i
  have covered (v : ↥s) : v.val ∈ left ∨ v.val ∈ right := by
    rw [← Finset.mem_union,cover]
    exact v.2
  let field (v : ↥s) : Color :=
    if hl : v.val ∈ left then a ⟨v.val,hl⟩ else b ⟨v.val,(covered v).resolve_left hl⟩
  have atLeft (v : ↥s) (hl : v.val ∈ left) : field v = a ⟨v.val,hl⟩ := by
    simp [field,hl]
  have atRight (v : ↥s) (hr : v.val ∈ right) : field v = b ⟨v.val,hr⟩ := by
    by_cases hl : v.val ∈ left
    · rw [atLeft v hl]
      exact agrees v.val hl hr
    · simp [field,hl]
  have valid {u v : ↥s} (edge : (G.induce (s : Set V)).Adj u v) : field u ≠ field v := by
    by_cases ul : u.val ∈ left
    · by_cases vl : v.val ∈ left
      · rw [atLeft u ul,atLeft v vl]
        exact a.valid edge
      · have vr := (covered v).resolve_left vl
        have ur : u.val ∈ right := by
          by_contra outside
          exact edges ul outside vr vl edge
        rw [atRight u ur,atRight v vr]
        exact b.valid edge
    · have ur := (covered u).resolve_left ul
      have vr : v.val ∈ right := by
        by_contra outside
        exact edges ((covered v).resolve_right outside) outside ur ul edge.symm
      rw [atRight u ur,atRight v vr]
      exact b.valid edge
  exact ⟨a,b,SimpleGraph.Coloring.mk field valid,
    fun v h => atLeft ⟨v,leftSubset h⟩ h,
    fun v h => atRight ⟨v,rightSubset h⟩ h⟩

end
end FourColor.FourCycleShoreReconstruction
