import MettapediaFourColor.LocalPortRollingBounds

/-!
# A finite repetition test for arbitrary lengths

The cap and the moving patch have separate types of boundary.
Consecutive patches share a whole window in the same graph.
No hypothesis of disjointness between distant patches is needed.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

structure Side (j : ℕ) where
  size : ℕ
  positive : 0 < size
  cells : ℕ
  extra : ℕ
  patch : Patch size cells
  join : Join size j extra

instance {j : ℕ} (a : Side j) : NeZero a.size := ⟨a.positive.ne'⟩

structure Scheme (j : ℕ) where
  first : Side j
  body : Side j
  last : Side j
  count : ℕ
  exit : Join body.size j count

variable {W : Type} {G H : SimpleGraph W} {P : (W → Ink) → Prop}
  {j : ℕ} [NeZero j] {A B C : Window W j} {s : Scheme j} {n : ℕ}

namespace Scheme

def run (s : Scheme j) : ℕ → Set (View j)
  | 0 => initial s.first.patch s.first.join
  | i + 1 => advance s.body.patch s.body.join s.exit (s.run i)

def emptyEnd (s : Scheme j) (i : ℕ) :=
  restrict s.last.patch s.last.join (s.run i) = ∅

/-- Only boundary data appear in the finite test. -/
structure Test (s : Scheme j) (lead period : ℕ) : Prop where
  more : 0 < period
  loop : s.run (lead + period) = s.run lead
  stop : ∀ i, i < lead + period → s.emptyEnd i

theorem Test.shift {a b : ℕ} (pass : s.Test a b) (t : ℕ) :
    s.run (a+b+t) = s.run (a+t) := by
  induction t with
  | zero => exact pass.loop
  | succ t ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc a t]
    exact congrArg (advance s.body.patch s.body.join s.exit) ih

theorem Test.all {a b : ℕ} (pass : s.Test a b) (i : ℕ) : s.emptyEnd i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i < a+b
    · exact pass.stop i h
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    have := pass.more
    unfold emptyEnd
    rw [pass.shift]
    exact ih (a+t) (by omega)

inductive Trace (s : Scheme j) (H G : SimpleGraph W) : ℕ → Window W j → Prop
| first {A : Window W s.first.size} {B : Window W j}
    (site : Located H G s.first.patch A) (join : s.first.join.restores A B) :
    Trace s H G 0 B
| next {A : Window W s.body.size} {B C : Window W j} {i : ℕ}
    (path : Trace s H G i B) (site : Located H G s.body.patch A)
    (entry : s.body.join.restores A B) (exit : s.exit.restores A C) :
    Trace s H G (i+1) C

structure Finish (s : Scheme j) (H G : SimpleGraph W) (B : Window W j)
    (Z : Window W s.last.size) : Prop where
  site : Located H G s.last.patch Z
  entry : s.last.join.restores Z B

variable [Finite W]

theorem Trace.bound (path : s.Trace H G n B) (fail : Failure H G P) :
    B.seen P ⊆ s.run n := by
  induction path with
  | first site join => exact fail.start site join
  | next _ site entry exit ih => exact fail.step site entry exit ih

variable {Z : Window W s.last.size} {p : W → Ink}

theorem Trace.fill (path : s.Trace H G n B) (last : s.Finish H G B Z)
    (endTest : s.emptyEnd n) (st : Stable H P) (ok : Vertex.Proper Z.graph p) (mem : P p) :
    ∃ q, P q ∧ Vertex.Proper G q := by
  by_contra! no
  have fail : Failure H G P := ⟨st, no⟩
  have cap := fail.limit last.site last.entry (path.bound fail)
  unfold emptyEnd at endTest
  rw [endTest] at cap
  exact cap (show see Z.graph Z.rim p ∈ Z.seen P from ⟨p, ok, mem, rfl⟩)

theorem Trace.repair {a b : ℕ} (path : s.Trace H G n B) (last : s.Finish H G B Z)
    (pass : s.Test a b) (ok : Vertex.Proper Z.graph p) :
    ∃ q, Vertex.Route H p q ∧ Vertex.Proper G q :=
  path.fill last (pass.all n) (Stable.orbit H p) ok .refl

end Scheme

end
end FourColor.Augment.Local.Port.Dual.Rolling
