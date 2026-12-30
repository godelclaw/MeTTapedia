import MettapediaFourColor.LocalPortRollingPopulation

/-!
# Exact word counts at both sides of a partial restoration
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

variable {T : Join k j d} {A : Window W k} {B : Window W j} {X : Set (Word k)}
  {Y : Set (Word j)}

def Join.readout (T : Join k j d) (w : Word k) (c : Fin d → Ink) :=
  relative (paste w c ∘ T.output)

/-- Keep multiplicity if several restorations induce the same word. -/
def Join.amplitude (T : Join k j d) (t : Word j → ℤ) (w : Word k) : ℤ :=
  ∑ c : Fin d → Ink, if T.added.accepts w c then t (T.readout w c) else 0

def Join.exported (T : Join k j d) (X : Set (Word k)) : Set (Word j) :=
  {v | ∃ w ∈ X, ∃ c, T.added.accepts w c ∧ T.readout w c = v}

def Join.require (T : Join k j d) (Y : Set (Word j)) : Set (Word k) :=
  {w | ∀ c, T.added.accepts w c → T.readout w c ∈ Y}

omit [NeZero k] in
theorem Join.require_iff : T.exported X ⊆ Y ↔ X ⊆ T.require Y := by
  constructor
  · exact fun sub _ mem c ok => sub ⟨_,mem,c,ok,rfl⟩
  rintro h _ ⟨w,mem,c,ok,rfl⟩
  exact h mem c ok

omit [NeZero k] in
theorem Join.exported_mono {U : Set (Word k)} (T : Join k j d) (sub : X ⊆ U) :
    T.exported X ⊆ T.exported U := by
  rintro v ⟨w,mem,c,ok,rfl⟩
  exact ⟨w,sub mem,c,ok,rfl⟩

theorem Join.visible [Finite W] (restore : T.restores A B) (st : Stable A.graph P) :
    T.exported (visible A P) = visible B P := by
  unfold Rolling.visible
  rw [← T.exact restore st]
  ext w
  constructor
  · rintro ⟨_,⟨s,mem,rfl⟩,c,ok,rfl⟩
    exact ⟨_,⟨s,mem,c,ok,rfl⟩,rfl⟩
  rintro ⟨_,⟨s,mem,c,ok,rfl⟩,rfl⟩
  exact ⟨s.word,⟨s,mem,rfl⟩,c,ok,rfl⟩

theorem Join.population_law [Fintype W] [DecidableEq W]
    (restore : T.restores A B) (st : Stable A.graph P) (t : Word j → ℤ) :
    (∑ w, (population A P w : ℤ) * T.amplitude t w) =
    4^d * ∑ v, (population B P v : ℤ) * t v := by
  rw [sum_population, sum_population]
  exact Join.count restore st (fun s => t s.word)

end
end FourColor.Augment.Local.Port.Dual.Rolling
