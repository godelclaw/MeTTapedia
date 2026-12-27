import MettapediaFourColor.StraightInstall

/-!
# Every edge at a restored station and at its two caps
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
variable (s : Strip G n) {f : V → Ink} {p : ℕ → Ink} {a : Ink}
  (paint : Region.Paints G s.cell f) (pos : 0 < n)
  (row : Row (f ∘ s.l) a n p)

include paint pos row in
theorem start (h : a ≠ f (s.l 0)) (z : a ≠ f s.z) (w : a ≠ f s.w)
    {v : V} (e : G.Adj (s.c 0) v) : p 0 ≠ s.install f p v := by
  rcases s.back _ e with rfl|rfl|rfl|rfl|rfl
  · rw [s.set _ _ _ pos]
    exact (row.2 0 pos).1.symm
  · rw [s.keep _ _ (s.side 0 (by omega)).1,row.1]
    exact h
  · rw [s.keep _ _ (s.side 0 (by omega)).2,row.1,← s.equal paint (by omega)]
    exact h
  · rw [s.keep _ _ (fun i l => (s.outer i l).1),row.1]
    exact z
  · rw [s.keep _ _ (fun i l => (s.outer i l).2.1),row.1]
    exact w

include paint row in
theorem station (endpt : p n ≠ f s.last)
    (i : ℕ) (u : i < n) {v : V} (e : G.Adj (s.c (i + 1)) v) :
    p (i + 1) ≠ s.install f p v := by
  obtain ⟨d,l,r⟩ := row.2 i u
  rcases s.step i u _ e with rfl|rfl|rfl|rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · rw [s.set _ _ _ u.le]
    exact d
  · rw [s.keep _ _ (s.side i u.le).1]
    exact l
  · rw [s.keep _ _ (s.side i u.le).2,← s.equal paint u.le]
    exact l
  · rw [s.keep _ _ (s.side (i + 1) u).1]
    exact r
  · rw [s.keep _ _ (s.side (i + 1) u).2,← s.equal paint u]
    exact r
  · rw [s.set _ _ _ j]
    exact (row.2 (i + 1) j).1.symm
  · rw [s.keep _ _ (fun k l => (s.outer k l).2.2),j]
    exact endpt

include paint pos row in
theorem restore (h : a ≠ f (s.l 0)) (z : a ≠ f s.z) (w : a ≠ f s.w)
    (endpt : p n ≠ f s.last) :
    ∃ g : G.Coloring Ink, (∀ v, s.Off v → g v = f v) ∧ ∀ i ≤ n, g (s.c i) = p i := by
  have within (i : ℕ) (u : i ≤ n) (v) (e : G.Adj (s.c i) v) :
      s.install f p (s.c i) ≠ s.install f p v := by
    rw [s.set _ _ _ u]
    cases i with
    | zero => exact s.start paint pos row h z w e
    | succ i => exact s.station paint row endpt i u e
  refine ⟨SimpleGraph.Coloring.mk (s.install f p) ?_,fun _ m => s.keep f p m,s.set f p⟩
  intro u v e
  by_cases a : ∃ i ≤ n, s.c i = u
  · obtain ⟨i,m,rfl⟩ := a
    exact within i m v e
  by_cases b : ∃ i ≤ n, s.c i = v
  · obtain ⟨i,m,rfl⟩ := b
    exact (within i m u e.symm).symm
  have oa : s.Off u := fun i m j => a ⟨i,m,j⟩
  have ob : s.Off v := fun i m j => b ⟨i,m,j⟩
  rw [s.keep _ _ oa,s.keep _ _ ob]
  exact s.off_diff paint e oa ob

end Strip

end
end FourColor.Augment.Local.Straight
