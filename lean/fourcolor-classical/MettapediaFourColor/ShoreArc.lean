import MettapediaFourColor.ShoreFence

/-!
# Inside neighbours form a single arc of the cyclic link
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.RingCut
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {H : SimpleGraph W} {R : Data H}
  {A B : Set W} {x y u v : W} {k : ℕ} [NeZero k] {z : Fin k → W}

def near (H : SimpleGraph W) (A : Set W) (x : W) : Set W :=
  {u | u ∈ A ∧ H.Adj x u}

/-- The two shared borders force any first step into a side to
enter at the same vertex. -/
theorem Gate.entry [H.LocallyFinite] (tri : Triangular R)
    (s : Fence H A B z) (i j l : Fin k) (ne : j ≠ l)
    (g : Gate R A B (z i) (z j)) (b : Gate R B A (z i) (z l))
    (c : Corner R (z i) x y) (u : x ∉ A) (v : y ∈ A) :
    x = z l := by
  have off : x ∉ B := fun a => s.cut v a (across c tri).symm
  obtain ⟨r,rfl⟩ := s.all _ u off
  obtain ⟨_,_,p⟩ := g.2
  obtain ⟨_,_,q⟩ := b.2
  have xx : H.Adj (z i) (z r) := by obtain ⟨w,_⟩ := c; exact w
  have yy : H.Adj (z i) (z j) := by obtain ⟨w,_⟩ := p; exact w
  have zz : H.Adj (z i) (z l) := by obtain ⟨w,_⟩ := q; exact w
  have k : r ≠ j := by
    rintro rfl
    obtain ⟨a,h,cc⟩ := g.2
    exact Set.disjoint_left.mp s.apart v ((unique_end cc c) ▸ h)
  apply congrArg z
  rcases s.chord _ _ xx with e|e <;> rcases s.chord _ _ yy with f|f <;>
      rcases s.chord _ _ zz with d|d
  all_goals first | exact e.trans d.symm | exact add_right_cancel (e.symm.trans d) |
    exact (k (e.trans f.symm)).elim | exact (k (add_right_cancel (e.symm.trans f))).elim |
    exact (ne (f.trans d.symm)).elim | exact (ne (add_right_cancel (f.symm.trans d))).elim

variable [H.LocallyFinite] [Finite W]

theorem Gate.arc (cyclic : R.IsVertexwiseCyclic) (tri : Triangular R)
    (s : Fence H A B z) (i j l : Fin k) (ne : j ≠ l)
    (g : Gate R A B (z i) (z j)) (b : Gate R B A (z i) (z l)) :
    Solid H (near H A (z i)) := by
  obtain ⟨a,h,c⟩ := b.2
  have ad : H.Adj (z i) (z l) := by obtain ⟨w,_⟩ := c; exact w
  have spread (t : W → Prop)
      (step : ∀ ⦃v w⦄, v ∈ near H A (z i) → w ∈ near H A (z i) → H.Adj v w → t v → t w)
      (p : t a) (y) (m : y ∈ near H A (z i)) : t y := by
    let P (v) := v ∈ A → t v
    refine spin cyclic P ad m.2 (fun n => ((s.outside l).1 n).elim) ?_ m.1
    intro v w e q r
    by_cases f : v ∈ A
    · have wall := across e tri
      obtain ⟨v',w',_⟩ := e
      exact step ⟨f,v'⟩ ⟨r,w'⟩ wall (q f)
    obtain rfl := Gate.entry tri s i j l ne g b e f r
    exact (unique_end c e) ▸ p
  intro t step x y u v p
  apply spread t step _ _ v
  by_contra n
  exact spread (fun w => ¬ t w) (fun _ _ l r e q m => q (step r l e.symm m)) n _ u p

end
end FourColor.Augment.Local.Port.Dual.Moment.RingCut
