import MettapediaFourColor.LocalPortRollingInduction

/-!
# Selecting an arbitrary subfamily of the restored vertices

The boundary may have repeated sites. Newly restored vertices are
distinct and still occupy their original positions in the graph.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {H G : SimpleGraph W} {k d b : ℕ} {E : Patch k d}
  {z : Fin k → W} {f : Fin d → W} {pick : Fin b → Fin d} {I : W → Prop}

def takeSite (pick : Fin b → Fin d) : Site k b → Site k d := Sum.map id pick

def Patch.take (E : Patch k d) (pick : Fin b → Fin d) : Patch k b :=
  ⟨fun i j => E.edge (takeSite pick i) (takeSite pick j)⟩

theorem take_paste (z : Fin k → W) (f : Fin d → W) (pick : Fin b → Fin d)
    (i : Site k b) : paste z f (takeSite pick i) = paste z (f ∘ pick) i := by
  cases i <;> rfl

theorem Real.take (R : Real E H G z f) (inj : Function.Injective pick)
    (inside : ∀ ⦃x⦄, I x → ∃ i, f i = x)
    (used : ∀ i, ¬I (f i) ↔ ∃ j, pick j = i) :
    Real (E.take pick) H (erase G I) z (f ∘ pick) := by
  have far (l) : ¬I (z l) := by
    intro e
    obtain ⟨i, t⟩ := inside e
    exact R.away i l t
  have off (i) : ¬ I (paste z (f ∘ pick) i) := by
    cases i with
    | inl l => exact far l
    | inr s => exact (used _).mpr ⟨s, rfl⟩
  have lift (i : Site k d) (e : ¬I (paste z f i)) : ∃ l, takeSite pick l = i := by
    cases i with
    | inl l => exact ⟨.inl l, rfl⟩
    | inr s =>
      obtain ⟨j, rfl⟩ := (used s).mp e
      exact ⟨.inr j, rfl⟩
  have old {x y} (e : H.Adj x y) : ¬ I x := by
    intro h
    obtain ⟨i, t⟩ := inside h
    exact R.free e i t
  refine ⟨R.unique.comp inj, fun i => R.away (pick i), fun _ _ e i => R.free e (pick i), ?_⟩
  intro x y
  constructor
  · rintro ⟨u, v, a⟩
    rcases (R.adj x y).mp a with a | ⟨i, j, h, rfl, rfl⟩
    · exact .inl a
    obtain ⟨l, rfl⟩ := lift i u
    obtain ⟨r, rfl⟩ := lift j v
    exact .inr ⟨l, r, h, (take_paste z f pick l).symm, (take_paste z f pick r).symm⟩
  rintro (a | ⟨i, j, h, rfl, rfl⟩)
  · exact ⟨old a, old a.symm, R.smaller a⟩
  refine ⟨off i, off j, ?_⟩
  rw [← take_paste, ← take_paste]
  exact R.newEdge h

theorem Real.take_range (R : Real E H G z f) {c : ℕ} (leave : Fin c → Fin d)
    (inj : Function.Injective pick) (cover : ∀ i, (¬∃ r, leave r = i) ↔ ∃ l, pick l = i) :
    Real (E.take pick) H (erase G (fun x => ∃ j, f (leave j) = x)) z (f ∘ pick) := by
  apply R.take inj
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  intro i
  simp only [R.unique.eq_iff]
  exact cover i

end
end FourColor.Augment.Local.Port.Dual.Rolling
