import MettapediaFourColor.LocalPortRollingTransfer

/-!
# The same population satisfies every cancellation at a window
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

variable {A : Window W k} {a : Ink} {w : Word k}

theorem relative_value (nz : a ≠ 0) (d : Probe k) :
    Moment.value d a (relative w) = Moment.value d a w := by
  have eq : Moment.layer a (relative w) = Moment.layer a w := by
    funext i
    simp only [Moment.layer, relative, shifted nz]
  simp only [Moment.value, eq, Moment.sign, relative, add_left_inj]

theorem relative_pay (w : Word k) (d : Probe k) : pay d (relative w) = pay d w := by
  simp only [pay, relative_value (a := (0,1)) (by decide +kernel),
    relative_value (a := (1,0)) (by decide +kernel),
    relative_value (a := (1,1)) (by decide +kernel)]

def visible (A : Window W k) (P : (W → Ink) → Prop) : Set (Word k) :=
  View.word '' A.seen P

variable [Fintype W] [DecidableEq W]

def population (A : Window W k) (P : (W → Ink) → Prop) (w : Word k) : ℕ :=
  ((slice A.graph P).filter (fun p => (see A.graph A.rim p).word = w)).card

theorem positive_iff : 0 < population A P w ↔ w ∈ visible A P := by
  rw [population, Finset.card_pos]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨hp,eq⟩ := Finset.mem_filter.mp h
    obtain ⟨ok,mem⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨_, ⟨p,ok,mem,rfl⟩, eq⟩
  rintro ⟨_, ⟨p,ok,mem,rfl⟩, eq⟩
  exact ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok,mem⟩,eq⟩⟩

theorem sum_population (A : Window W k) (P : (W → Ink) → Prop) (t : Word k → ℤ) :
    ∑ w, (population A P w : ℤ) * t w = A.total P (fun s => t s.word) := by
  unfold Window.total
  rw [← Finset.sum_fiberwise (slice A.graph P) (fun p => (see A.graph A.rim p).word)
    (fun p => t (see A.graph A.rim p).word)]
  apply Finset.sum_congr rfl
  intro w _
  rw [population, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun p h => congrArg t (Finset.mem_filter.mp h).2.symm

/-- All tests refer to the same counts, even when their four sites
or their partitions of the rim are different. -/
theorem sum_pay (st : Stable A.graph P) (pl : PlanarCuts A.graph A.rim)
    {d : Probe k} (valid : d.Valid) :
    ∑ w, (population A P w : ℤ) * pay d w = 0 := by
  rw [sum_population]
  have ok : Moment.Valid [(1,d)] := by
    intro x h
    obtain rfl := List.mem_singleton.mp h
    exact valid
  have h := Moment.sum_zero pl.divides ok st.closed
  simpa only [Window.total, see, relative_pay, Moment.weight, one_mul, add_zero] using h

end
end FourColor.Augment.Local.Port.Dual.Rolling
