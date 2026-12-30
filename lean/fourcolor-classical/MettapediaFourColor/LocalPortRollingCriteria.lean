import MettapediaFourColor.LocalPortRollingFeasible

/-!
# A single invariant across the two overlapping projections
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G H : SimpleGraph W} {P : (W → Ink) → Prop}
  {j : ℕ} [NeZero j] {A B C : Window W j} {s : Scheme j} {n : ℕ}

namespace Scheme

/-- The intermediate patch must serve both joins with *one* population.
The predicate is tested solely on counts of boundary words. -/
structure ByCounts (s : Scheme j) (I : Census j → Prop) : Prop where
  start : ∀ m n, Feasible s.first.patch m → Transmits s.first.join m n → I n
  next : ∀ m n p, Feasible s.body.patch m → Transmits s.body.join m n →
    Transmits s.exit m p → I n → I p
  last : ∀ m n, Feasible s.last.patch m → Transmits s.last.join m n → I n → occurs m = ∅

/-- A special case that can be tested using only supports at the join.
Within each patch, all exchange and linear conditions still apply. -/
structure ByWords (s : Scheme j) (X : Set (Word j)) : Prop where
  start : ∀ m, Feasible s.first.patch m → s.first.join.exported (occurs m) ⊆ X
  next : ∀ m, Feasible s.body.patch m → occurs m ⊆ s.body.join.require X →
    s.exit.exported (occurs m) ⊆ X
  last : ∀ m, Feasible s.last.patch m → occurs m ⊆ s.last.join.require X → occurs m = ∅

theorem ByWords.counts {X : Set (Word j)} (test : s.ByWords X) :
    s.ByCounts (fun m => occurs m ⊆ X) where
  start m _ good t := t.support ▸ test.start m good
  next m _ _ good t u ok := by
    have old := Join.require_iff.mp (t.support.symm ▸ ok :
      s.body.join.exported (occurs m) ⊆ X)
    rw [← u.support]
    exact test.next m good old
  last m _ good t ok := test.last m good (Join.require_iff.mp (t.support.symm ▸ ok))

variable {I : Census j → Prop} [Fintype W] [DecidableEq W]

theorem Trace.invariant (path : s.Trace H G n B) (fail : Failure H G P)
    (test : s.ByCounts I) : I (population B P) := by
  induction path with
  | first site join =>
    exact test.start _ _ (site.feasible fail)
      (Join.transmits join (fail.stable.larger site.shared))
  | next _ site entry exit ih =>
    have st := fail.stable.larger site.shared
    exact test.next _ _ _ (site.feasible fail)
      (Join.transmits entry st) (Join.transmits exit st) ih

variable {Z : Window W s.last.size} {p : W → Ink}

omit [Fintype W] [DecidableEq W] in
theorem Trace.fill_counts [Finite W] (path : s.Trace H G n B) (last : s.Finish H G B Z)
    (test : s.ByCounts I) (st : Stable H P) (ok : Vertex.Proper Z.graph p) (mem : P p) :
    ∃ q, P q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  by_contra! no
  have fail : Failure H G P := ⟨st,no⟩
  have endEq := test.last _ _ (last.site.feasible fail)
    (Join.transmits last.entry (st.larger last.site.shared)) (path.invariant fail test)
  rw [present] at endEq
  have hit : (see Z.graph Z.rim p).word ∈ visible Z P := ⟨_,⟨p,ok,mem,rfl⟩,rfl⟩
  rw [endEq] at hit
  exact hit

omit [Fintype W] [DecidableEq W] in
theorem Trace.repair_counts [Finite W] (path : s.Trace H G n B) (last : s.Finish H G B Z)
    (test : s.ByCounts I) (ok : Vertex.Proper Z.graph p) :
    ∃ q, Vertex.Route H p q ∧ Vertex.Proper G q :=
  path.fill_counts last test (Stable.orbit H p) ok .refl

end Scheme

end
end FourColor.Augment.Local.Port.Dual.Rolling
