import MettapediaFourColor.LocalPortRimStep

/-!
# Exact restoration at a three-neighbour boundary position
-/
namespace FourColor.Augment.Local.Port.Dual.RimStep
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k]
  {j : Fin k} {z : Fin k → W} {t : W} {P : Word k → Prop}

/-- x has exactly the two rim neighbours and t available in the exterior.
All other adjacencies, including repeated positions of the rim, are free. -/
structure Pocket (H : SimpleGraph W) (z : Fin k → W) (j : Fin k) (t : W)
    : Prop extends Site H z j t where
  ring : ∀ i, H.Adj (z i) (z (i+1))
  neighbours : ∀ x, H.Adj (z j) x → x = t ∨ x = z (j-1) ∨ x = z (j+1)

/-- The old colour must avoid the replacement and fit the whole old
word. In particular both incident sectors see the same old colour. -/
def Lift (j : Fin k) (P : Word k → Prop) (w : Word k) :=
  ∃ c, c ≠ w j ∧ Proper (put j c w) ∧ P (put j c w)

def AgreesOff (x : W) (p q : W → Ink) := ∀ v, v ≠ x → q v = p v

omit [NeZero k] in
theorem Site.read (step : Site H z j t) (agree : AgreesOff (z j) p q) :
    q ∘ z = put j (q (z j)) (p ∘ put j t z) := by
  funext i
  by_cases h : i = j
  · simp [put,h]
  simp [put,h,agree _ (mt (step.unique i) h)]

theorem Pocket.proper (r : Pocket H z j t) (hp : Vertex.Proper H p) : Proper (p ∘ z) :=
  fun i => hp (r.ring i)

theorem Pocket.fill (r : Pocket H z j t) (hp : Vertex.Proper (remove H (z j)) p)
    (ok : Proper (q ∘ z)) (avoid : q (z j) ≠ p t) (same : AgreesOff (z j) p q) :
    Vertex.Proper H q := by
  have side (u) (e : H.Adj (z j) u) : q (z j) ≠ q u := by
    rcases r.neighbours u e with rfl|rfl|rfl
    · rwa [same _ r.edge.ne.symm]
    · have h := (ok (j-1)).symm
      rw [sub_add_cancel] at h
      exact h
    exact ok j
  intro u v e
  by_cases a : u = z j
  · subst u; exact side v e
  by_cases b : v = z j
  · subst v; exact (side u e.symm).symm
  rw [same _ a,same _ b]
  exact hp ⟨a,b,e⟩

theorem Pocket.exact (r : Pocket H z j t) (hp : Vertex.Proper (remove H (z j)) p) :
    Lift j P (p ∘ put j t z) ↔
      ∃ q, AgreesOff (z j) p q ∧ Vertex.Proper H q ∧ P (q ∘ z) := by
  constructor
  · rintro ⟨c,avoid,ok,goal⟩
    let q (x) := if x = z j then c else p x
    have same : AgreesOff (z j) p q := fun _ h => ite_eq_right h
    have entry : q (z j) = c := ite_eq_left rfl
    have eq := r.read same
    rw [entry] at eq
    refine ⟨q,same,r.fill hp (eq.symm ▸ ok) ?_ same,eq.symm ▸ goal⟩
    rw [entry]
    simpa [put] using avoid
  rintro ⟨q,same,good,goal⟩
  refine ⟨q (z j),?_,?_⟩
  · simpa [put,same t r.edge.ne.symm] using good r.edge
  rw [← r.read same]
  exact ⟨r.proper good,goal⟩

end
end FourColor.Augment.Local.Port.Dual.RimStep
