import MettapediaFourColor.LocalPortTriadGlobal

/-!
# A weighted quadratic obstruction to all ternary combinations
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
namespace Gram
variable {X I : Type} [Fintype X] [Fintype I] {w : X → Trit} {A : X → I → Trit}

def pair (w u v : X → Trit) := ∑ x, w x * u x * v x

def rowSum (A : X → I → Trit) (c : I → Trit) (x : X) := ∑ i, c i * A x i

structure Barrier (w : X → Trit) (A : X → I → Trit) : Prop where
  total : ∑ x, w x ≠ 0
  cancel : ∀ i j, ∑ x, w x * A x i * A x j = 0

theorem distribute (w : X → Trit) (A : X → I → Trit) (b c : I → Trit) :
    pair w (rowSum A b) (rowSum A c) =
      ∑ i, ∑ j, b i * c j * ∑ x, w x * A x i * A x j := by
  conv_rhs => rw [Finset.sum_comm]
  simp only [pair,rowSum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem Barrier.orthogonal (h : Barrier w A) (b c : I → Trit) :
    pair w (rowSum A b) (rowSum A c) = 0 := by
  rw [distribute]
  simp [h.cancel]

theorem square_nonzero : ∀ a b : Trit, b ≠ 0 → a * b * b = a := by decide +kernel

theorem Barrier.fails (h : Barrier w A) (c : I → Trit) : ∃ x, rowSum A c x = 0 := by
  by_contra! nowhere
  apply h.total
  exact (Finset.sum_congr rfl fun x _ => (square_nonzero _ _ (nowhere x)).symm).trans
    (h.orthogonal c c)

omit [Fintype I] in
theorem Barrier.reindex {J : Type} (h : Barrier w A)
    (t : J → I) (a : J → Trit) :
    Barrier w (fun x i => a i * A x (t i)) := by
  refine ⟨h.total,fun i j => ?_⟩
  calc
    _ = a i * a j * ∑ x, w x * A x (t i) * A x (t j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = 0 := by rw [h.cancel,mul_zero]

end Gram

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
