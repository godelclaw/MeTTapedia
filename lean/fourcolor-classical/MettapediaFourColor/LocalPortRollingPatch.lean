import MettapediaFourColor.LocalPortRollingView

/-!
# Restoring vertices and changing the observed boundary

The inserted sites can meet one another and the old boundary.
A proposed switch on the new boundary is legal exactly when
it has a compatible extension across the added edges and one
old mask in the specified diagram.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

abbrev Site (k d : ℕ) := Fin k ⊕ Fin d

structure Patch (k d : ℕ) where
  edge : Site k d → Site k d → Prop

variable {W : Type} {H K : SimpleGraph W} {p q : W → Ink} {P : (W → Ink) → Prop}
  {k d j : ℕ} [NeZero j] {z : Fin k → W} {f : Fin d → W}
  {E : Patch k d} {a : Ink} {u : Fin j → Site k d}

def paste {A : Type} (x : Fin k → A) (y : Fin d → A) : Site k d → A := Sum.elim x y

def Patch.accepts (E : Patch k d) (w : Word k) (c : Fin d → Ink) : Prop :=
  ∀ ⦃i l⦄, E.edge i l → paste w c i ≠ paste w c l

def Patch.output (E : Patch k d) (u : Fin j → Site k d) (s : View k)
    (c : Fin d → Ink) : View j where
  word := relative (paste s.word c ∘ u)
  can a r := ∃ t b, s.can a t ∧ paste t b ∘ u = r ∧
    ∀ ⦃i l⦄, E.edge i l → bit a (paste s.word c i) = bit a (paste s.word c l) →
      paste t b i = paste t b l

/-- Only new edges need to be listed. The old rim may repeat vertices. -/
structure Real (E : Patch k d) (H K : SimpleGraph W) (z : Fin k → W) (f : Fin d → W) : Prop where
  unique : Function.Injective f
  away : ∀ i l, f i ≠ z l
  free : ∀ ⦃x y⦄, H.Adj x y → ∀ i, f i ≠ x
  adj : ∀ x y, K.Adj x y ↔ H.Adj x y ∨
    ∃ i l, E.edge i l ∧ paste z f i = x ∧ paste z f l = y

def setFrom {A : Type} (f : Fin d → W) (c : Fin d → A) (p : W → A) (v : W) : A :=
  if h : ∃ i, f i = v then c h.choose else p v

theorem setFrom_off {A : Type} {c : Fin d → A} {p : W → A} {x : W} (off : ∀ i, f i ≠ x) :
    setFrom f c p x = p x := dite_eq_right (fun h => h.elim fun i e => off i e)

namespace Real

variable (R : Real E H K z f)
include R

theorem smaller : H ≤ K := fun _ _ h => (R.adj _ _).mpr (.inl h)

theorem newEdge {i l} (e : E.edge i l) :
    K.Adj (paste z f i) (paste z f l) := (R.adj _ _).mpr (.inr ⟨_, _, e, rfl, rfl⟩)

theorem written {A : Type} (c : Fin d → A) (p : W → A) (i : Site k d) :
    setFrom f c p (paste z f i) = paste (p ∘ z) c i := by
  cases i with
  | inl l => exact setFrom_off (fun r => R.away r l)
  | inr l =>
    change setFrom f c p (f l) = c l
    have h : ∃ r, f r = f l := ⟨l, rfl⟩
    rw [setFrom, dite_eq_left h, R.unique h.choose_spec]

end Real

/-- Changing only isolated sites preserves the chosen exterior class. -/
theorem vary [Finite W] (st : Stable H P) (ok : Vertex.Proper H p) (mem : P p)
    (same : ∀ ⦃x y⦄, H.Adj x y → q x = p x) : P q := by
  classical
  let _ := Fintype.ofFinite W
  let T := Finset.univ.filter (fun x => q x ≠ p x)
  suffices claim : ∀ s : Finset W, s ⊆ T → P (fun x => if x ∈ s then q x else p x) by
    have eq : (fun x => if x ∈ T then q x else p x) = q := by
      funext x
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      split
      · rfl
      · exact (not_not.mp (by assumption : ¬ q x ≠ p x)).symm
    rw [← eq]
    exact claim T (by rfl)
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert x s hx ih =>
    intro sub
    have diff : q x ≠ p x := (Finset.mem_filter.mp (sub (Finset.mem_insert_self _ _))).2
    have e : erase H (· = x) = H := by
      ext i l
      change (i ≠ x ∧ l ≠ x ∧ H.Adj i l) ↔ _
      exact ⟨fun h => h.2.2, fun h => ⟨fun a => diff (a ▸ same h),
        fun a => diff (a ▸ same h.symm), h⟩⟩
    have on {i l} (h : H.Adj i l) :
        (if i ∈ s then q i else p i) = p i := by
      rw [same h, ite_self]
    have good : Vertex.Proper (erase H (· = x)) (fun i => if i ∈ s then q i else p i) := by
      rw [e]
      intro i l h
      exact (on h).trans_ne ((ok h).trans_eq (on h.symm).symm)
    have hst : Stable (erase H (· = x)) P := e.symm ▸ st
    have h := (hst.edit good (show x = x from rfl) (q x)).mpr
      (ih (Finset.Subset.trans (Finset.subset_insert _ _) sub))
    convert h using 1
    funext y
    by_cases t : y = x <;> simp [t]


end
end FourColor.Augment.Local.Port.Dual.Rolling
