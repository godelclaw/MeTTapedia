import MettapediaFourColor.LocalPortRollingRegister

/-!
# A counting law for gluing, with all correlations retained
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {H K G : SimpleGraph W} {p q : W → Ink} {P : (W → Ink) → Prop}
  {k d j : ℕ} [NeZero k] [NeZero j] {z : Fin k → W} {f : Fin d → W}
  {E : Patch k d} {u : Fin j → Site k d} {c : Fin d → Ink}

variable [Fintype W] [DecidableEq W]

def Window.total (A : Window W k) (P : (W → Ink) → Prop) (h : View k → ℤ) : ℤ :=
  ∑ p ∈ slice A.graph P, h (see A.graph A.rim p)

/-- Sum the observation over all compatible joint restorations.
Different restorations with identical outputs count separately. -/
def Join.back (T : Join k j d) (h : View j → ℤ) (s : View k) : ℤ :=
  ∑ c : Fin d → Ink, if T.added.accepts s.word c
    then h (T.added.output T.output s c) else 0

namespace Real
variable (R : Real E H K z f)
include R

omit [NeZero k] in
theorem shrink_sum (P : (W → Ink) → Prop) (l : (W → Ink) → ℤ) :
    (∑ p ∈ slice H P, if Vertex.Proper K p then l p else 0) = ∑ p ∈ slice K P, l p := by
  rw [← Finset.sum_filter]
  have sub : (slice H P).filter (Vertex.Proper K) = slice K P := by
    ext p
    simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,
      fun h => ⟨⟨fun _ _ e => h.1 (R.smaller e),h.2⟩,h.1⟩⟩
  rw [sub]

theorem total (st : Stable H P) (h : View j → ℤ) :
    (Window.mk H z).total P ((Join.mk E u).back h) =
    4^d * (Window.mk K (paste z f ∘ u)).total P h := by
  let l := fun q => h (see K (paste z f ∘ u) q)
  have both := R.swap_sum st (fun q => if Vertex.Proper K q then l q else 0)
  rw [R.shrink_sum P l] at both
  refine Eq.trans ?_ both
  refine Finset.sum_congr rfl fun p hp => ?_
  have ok := (Finset.mem_filter.mp hp).2.1
  unfold Join.back
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only [l]
  rw [R.proper ok, R.project]

end Real

/-- This equality holds separately on every exterior class, for
arbitrary integer observations of the entire output view. -/
theorem Join.count {T : Join k j d} {A : Window W k} {B : Window W j}
    (join : T.restores A B) (st : Stable A.graph P) (h : View j → ℤ) :
    A.total P (T.back h) = 4^d * B.total P h := by
  obtain ⟨f,R,eq⟩ := join
  have e := R.total (u := T.output) st h
  rw [eq] at e
  exact e

end
end FourColor.Augment.Local.Port.Dual.Rolling
