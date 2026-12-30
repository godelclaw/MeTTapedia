import MettapediaFourColor.LocalPortRollingBlend

/-!
# Necessary conditions on a population if the whole exterior class fails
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

abbrev Census (k : ℕ) := Word k → ℕ
def occurs (m : Census k) : Set (Word k) := {w | 0 < m w}

structure Feasible (E : Patch k d) (m : Census k) : Prop where
  openRim : ∀ w ∈ occurs m, w 0 = 0 ∧ RimWord.Proper w ∧ ∀ c, ¬E.accepts w c
  exchange : ∀ w ∈ occurs m, ∀ a : Ink, a ≠ 0 → ∃ r, Diagram w a r ∧
    ∀ t, t 0 = 0 → Selects r t → paint w a t ∈ occurs m
  linear : ∀ e : Probe k, e.Valid → ∑ w, (m w : ℤ) * pay e w = 0

/-- Each observation has an exact count. The support equation is
also useful on its own when a test only needs zero or positive. -/
structure Transmits (T : Join k j d) (m : Census k) (n : Census j) : Prop where
  support : T.exported (occurs m) = occurs n
  exact : ∀ t : Word j → ℤ, (∑ w, (m w : ℤ) * T.amplitude t w) =
    4^d * ∑ v, (n v : ℤ) * t v

variable {A : Window W k} {B : Window W j} {T : Join k j d}
  [Fintype W] [DecidableEq W]

theorem present (A : Window W k) (P : (W → Ink) → Prop) :
    occurs (population A P) = visible A P :=
  Set.ext fun _ => positive_iff

theorem Located.feasible (r : Located H G E A) (fail : Failure H G P) :
    Feasible E (population A P) := by
  refine ⟨?_, ?_, fun _ v => sum_pay (fail.stable.larger r.shared) r.planar v⟩
  · rw [present]
    rintro _ ⟨s,mem,rfl⟩
    obtain ⟨ty,none⟩ := r.unfilled fail mem
    exact ⟨ty.1,ty.2.1,none⟩
  rw [present]
  rintro _ ⟨s,mem,rfl⟩ a nz
  obtain ⟨r',dg,read⟩ := (r.unfilled fail mem).1.2.2.2 a nz
  refine ⟨r',dg,fun t zero sel => ?_⟩
  obtain ⟨s',hs',eq,_⟩ := r.consistent fail.stable mem nz zero ((read _).mpr sel)
  exact ⟨s',hs',eq⟩

theorem Join.transmits (restore : T.restores A B) (st : Stable A.graph P) :
    Transmits T (population A P) (population B P) := by
  refine ⟨?_,Join.population_law restore st⟩
  rw [present, present, Join.visible restore st]

end
end FourColor.Augment.Local.Port.Dual.Rolling
