import MettapediaFourColor.StraightStrip

/-!
# Installing one entire row while retaining the outside colouring
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

namespace Strip
variable (s : Strip G n) {f : V → Ink}

def Off (v : V) := ∀ i ≤ n, s.c i ≠ v

theorem inject {i j : ℕ} (a : i ≤ n) (b : j ≤ n) (e : s.c i = s.c j) : i = j :=
  s.unique i a j b _ (.inl rfl) (.inl e)

theorem side (i : ℕ) (u : i ≤ n) : s.Off (s.l i) ∧ s.Off (s.r i) := by
  constructor
  · intro j v e
    have d := s.unique j v i u _ (.inl rfl) (.inr (.inl e))
    subst j
    exact (s.left i u).ne e
  intro j v e
  have d := s.unique j v i u _ (.inl rfl) (.inr (.inr e))
  subst j
  exact (s.right i u).ne e

theorem off_diff (p : Region.Paints G s.cell f) {v u : V}
    (edge : G.Adj v u) (a : s.Off v) (b : s.Off u) : f v ≠ f u := by
  apply p.diff edge
  intro i h k
  have hi : i.val ≤ n := by omega
  rcases h with e|rfl|rfl
  · exact a i hi e.symm
  · rcases k with e|e|e
    · exact b i hi e.symm
    · exact edge.ne e.symm
    · exact s.gap i hi (e ▸ edge)
  rcases k with e|e|e
  · exact b i hi e.symm
  · exact s.gap i hi (e ▸ edge.symm)
  exact edge.ne e.symm

def install (f : V → Ink) (p : ℕ → Ink) (v : V) :=
  if h : ∃ i ≤ n, s.c i = v then p h.choose else f v

theorem set (f : V → Ink) (p : ℕ → Ink) (i : ℕ) (h : i ≤ n) :
    s.install f p (s.c i) = p i := by
  unfold install
  split
  · rename_i e
    rw [s.inject e.choose_spec.1 h e.choose_spec.2]
  · rename_i e
    exact (e ⟨i,h,rfl⟩).elim

theorem keep (f : V → Ink) (p : ℕ → Ink) {v : V} (h : s.Off v) :
    s.install f p v = f v := by
  unfold install
  split
  · rename_i e
    exact (h _ e.choose_spec.1 e.choose_spec.2).elim
  · rfl

theorem equal (paint : Region.Paints G s.cell f) {i : ℕ} (h : i ≤ n) :
    f (s.l i) = f (s.r i) :=
  paint.same ⟨i,by omega⟩ _ (.inr (.inl rfl)) _ (.inr (.inr rfl))

theorem next_diff (paint : Region.Paints G s.cell f) (i : ℕ) (h : i < n) :
    f (s.l i) ≠ f (s.l (i + 1)) := by
  rcases s.rail i h with e|e
  · exact s.off_diff paint e (s.side i h.le).1 (s.side (i + 1) h).1
  rw [s.equal paint h]
  exact s.off_diff paint e (s.side i h.le).1 (s.side (i + 1) h).2

theorem rails (paint : Region.Paints G s.cell f) {a : Ink} (avoid : a ≠ f (s.l 0)) :
    Proper (f ∘ s.l) a n := by
  exact ⟨avoid,s.next_diff paint⟩

end Strip

end
end FourColor.Augment.Local.Straight
