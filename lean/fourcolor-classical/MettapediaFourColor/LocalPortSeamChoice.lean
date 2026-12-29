import MettapediaFourColor.LocalPortSeamField

/-!
# Choosing every petal at a turn

At positions where consecutive seams differ, prescribe one forbidden
colour per hat. All prescriptions can be met by a single field without
changing any seam. The other hats in the resulting field are retained.
-/
namespace FourColor.Augment.Local.Port.Dual.RingWalk
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink}
  {n : ℕ} [NeZero n] {z : Fin (2 * n) → W} {i j : Fin n}

def Steers (H : SimpleGraph W) (p q : W → Ink) (z : Fin (2 * n) → W) :=
  Vertex.Route H p q ∧ ∀ k, q (z (seam k)) = p (z (seam k))

omit [NeZero n] in
theorem Steers.trans {r : W → Ink} (a : Steers H p q z) (b : Steers H q r z) :
    Steers H p r z := ⟨a.1.trans b.1,fun k => (b.2 k).trans (a.2 k)⟩

theorem Steers.same (a : Steers H p q z) :
    i ∈ turns (q ∘ z) ↔ i ∈ turns (p ∘ z) := by
  simp only [mem_turns,Function.comp_apply,a.2]

variable [Finite W]

theorem Tight.prescribe (b : Tight H z p) (x : Word n) (s : Finset (Fin n))
    (sub : s ⊆ turns (p ∘ z)) :
    ∃ q, Steers H p q z ∧ ∀ k ∈ s, q (z (hat k)) ≠ x k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨p,⟨.refl,fun _ => rfl⟩,by simp⟩
  | @insert k s out ih =>
    obtain ⟨c,sub⟩ := Finset.insert_subset_iff.mp sub
    obtain ⟨r,e,h⟩ := ih sub
    by_cases same : r (z (hat k)) = x k
    · have a := b.later e.1 e.2
      have move := e.same.mpr c
      refine ⟨swivel H r z k,e.trans ⟨swivel_path move,a.keeps move⟩,?_⟩
      intro i mi
      rcases Finset.mem_insert.mp mi with rfl|u
      · exact (swivel_here move).trans_eq same
      have ne : k ≠ i := fun l => out (l.symm ▸ u)
      rw [a.other move (e.same.mpr (sub u)) ne]
      exact h _ u
    refine ⟨r,e,?_⟩
    intro i mi
    rcases Finset.mem_insert.mp mi with rfl|u
    · exact same
    exact h _ u

theorem Tight.choose (b : Tight H z p) (x : Word n) :
    ∃ q, Steers H p q z ∧ ∀ k ∈ turns (p ∘ z), q (z (hat k)) ≠ x k :=
  b.prescribe x _ (Finset.Subset.refl _)

/-- The petals form a cycle, each avoiding its two seams and its hat. -/
def Petals (w : Word (2 * n)) (x : Word n) :=
  ∀ k, x k ≠ x (k+1) ∧ x k ≠ w (seam k) ∧ x k ≠ w (hat k) ∧ x k ≠ w (seam (k+1))

def Allows (w : Word (2 * n)) (x : Word n) :=
  ∀ k, x k ≠ x (k+1) ∧ x k ≠ w (seam k) ∧ x k ≠ w (seam (k+1))

theorem Tight.fill (b : Tight H z p) (x : Word n)
    (allowed : Allows (p ∘ z) x)
    (room : ∀ q, Steers H p q z → ∀ k ∉ turns (p ∘ z), q (z (hat k)) ≠ x k) :
    ∃ q, Steers H p q z ∧ Petals (q ∘ z) x := by
  obtain ⟨q,e,h⟩ := b.choose x
  refine ⟨q,e,fun k => ?_⟩
  obtain ⟨a,c,d⟩ := allowed k
  refine ⟨a,?_,?_,?_⟩
  · exact c.trans_eq (e.2 k).symm
  · exact (em (k ∈ turns (p ∘ z)) |>.elim (h k) (room q e k)).symm
  exact d.trans_eq (e.2 _).symm

theorem Tight.all_turns (b : Tight H z p) {x : Word n}
    (all : ∀ k, k ∈ turns (p ∘ z)) (allowed : Allows (p ∘ z) x) :
    ∃ q, Steers H p q z ∧ Petals (q ∘ z) x :=
  b.fill x allowed fun _ _ k off => False.elim (off (all k))

end
end FourColor.Augment.Local.Port.Dual.RingWalk
