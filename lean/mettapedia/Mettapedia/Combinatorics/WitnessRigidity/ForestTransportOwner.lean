import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportThreshold

/-!
# Rooted orientations with no repeated endpoint

We record a forest by the ability to assign each edge to one endpoint,
avoiding an arbitrary root. Edges have names, so parallel edges count twice.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


variable {E V : Type*}

def Owns (a b : E → V) (s : Finset E) (r : V) (f : E → V) : Prop :=
  (∀ e ∈ s, f e = a e ∨ f e = b e) ∧ (∀ e ∈ s, f e ≠ r) ∧ Set.InjOn f s

def Forest (a b : E → V) (s : Finset E) : Prop := ∀ r : V, ∃ f, Owns a b s r f

def LocalForest (a b : E → V) (m : ℕ) := ∀ s : Finset E, s.card ≤ m → Forest a b s

variable {a b : E → V} {s : Finset E} {r : V} {f : E → V}

theorem forest_empty (a b : E → V) : Forest a b ∅ := by
  intro r
  exact ⟨a,by simp [Owns]⟩

theorem Owns.color (h : Owns a b s r f) (c : V → Bool) (e : E) (he : e ∈ s)
    (hx : c (a e) = c (b e)) : c (f e) = c (a e) := by
  rcases h.1 e he with t|t
  · rw [t]
  rw [t,hx]

theorem cut (c : V → Bool) (x : E) (hc : c (a x) ≠ c (b x))
    (h : ∀ e ∈ s, e ≠ x → c (a e) = c (b e))
    (ih : ∀ t ⊆ s, x ∉ t → Forest a b t) : Forest a b s := by
  intro r
  obtain ⟨y,hy,hy'⟩ : ∃ y, (y = a x ∨ y = b x) ∧ c y ≠ c r := by
    by_cases h : c (a x) = c r
    · exact ⟨b x,Or.inr rfl,by rw [← h]; exact Ne.symm hc⟩
    exact ⟨a x,Or.inl rfl,h⟩
  let t (i : Bool) := s.filter (fun e => e ≠ x ∧ c (a e) = i)
  choose g hg using fun i => ih (t i) (filter_subset _ _) (by simp [t])
    (if i = c r then r else y)
  let w (e : E) := if e = x then y else g (c (a e)) e
  have hw (e : E) (he : e ∈ s) (hne : e ≠ x) : e ∈ t (c (a e)) :=
    mem_filter.mpr ⟨he,hne,rfl⟩
  have col (e : E) (he : e ∈ s) (hne : e ≠ x) : c (w e) = c (a e) := by
    simp only [w,ite_eq_right hne]
    exact (hg _).color c e (hw e he hne) (h e he hne)
  have avoid (e : E) (he : e ∈ s) (hne : e ≠ x) : w e ≠ r ∧ w e ≠ y := by
    have hu := (hg _).2.1 e (hw e he hne)
    have hl := col e he hne
    rw [show w e = g (c (a e)) e from ite_eq_right hne] at *
    split at hu <;> grind
  refine ⟨w,?_,?_,?_⟩
  · intro e he
    by_cases he' : e = x
    · simpa [he',w] using hy
    rw [show w e = _ from ite_eq_right he']
    exact (hg _).1 e (hw e he he')
  · intro e he
    by_cases he' : e = x
    · exact fun h => hy' (congrArg c (by simpa [he',w] using h : y = r))
    exact (avoid e he he').1
  intro e he d hd hed
  have wx : w x = y := ite_eq_left rfl
  by_cases he' : e = x
  · by_contra hn
    exact (avoid d hd (by grind)).2 (hed.symm.trans (he' ▸ wx))
  by_cases hd' : d = x
  · exact ((avoid e he he').2 (hed.trans (hd' ▸ wx))).elim
  have eq := (col e he he').symm.trans ((congrArg c hed).trans (col d hd hd'))
  simp only [w,ite_eq_right he',ite_eq_right hd',eq] at hed
  exact (hg _).2.2 (show e ∈ t (c (a d)) by rw [← eq]; exact hw e he he') (hw d hd hd') hed

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
