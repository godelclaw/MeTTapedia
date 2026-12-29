import Mettapedia.Combinatorics.WitnessRigidity.ServiceOptimalCut

/-!
# A canonical invariant for all rational capacity changes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {r : X → ℚ} {w : Z → ℚ}

theorem Profile.high_offers (h : Profile d s r w) (k : ℚ) (hk : 0 ≤ k) :
    access d s (high r k) = high w k :=
  Subset.antisymm (h.restrict k) (h.cut k _ _ (Subset.refl _) (h.attains hk)).2.1

theorem Profile.le (h : Profile d s r w)
    {r' : X → ℚ} {w' : Z → ℚ} (h' : Profile d s r' w') :
    r ≤ r' ∧ w ≤ w' := by
  have he (k : ℚ) (hk : 0 ≤ k) : loss d s k (high r' k) = excess w k :=
    (h'.attains hk).trans (h'.unique_curve h hk)
  constructor
  · intro x
    by_contra! hlt
    have hh := h.cut (r' x) _ _ (Subset.refl _) (he _ (h'.positive x).le)
    have hx : x ∈ high r' (r' x) := hh.1 (mem_filter.mpr ⟨mem_univ _,hlt⟩)
    exact lt_irrefl _ (mem_filter.mp hx).2
  intro z
  by_contra! hlt
  have hh := h.cut (w' z) _ _ (Subset.refl _) (he _ (h'.nonneg z))
  have hz : z ∈ high w' (w' z) := h'.restrict _ (hh.2.1 (mem_filter.mpr ⟨mem_univ _,hlt⟩))
  exact lt_irrefl _ (mem_filter.mp hz).2

theorem Profile.unique (h : Profile d s r w)
    {r' : X → ℚ} {w' : Z → ℚ} (h' : Profile d s r' w') : r = r' ∧ w = w' :=
  ⟨le_antisymm (h.le h').1 (h'.le h).1,le_antisymm (h.le h').2 (h'.le h).2⟩

theorem Profile.transfer {Y' : Type*} [Preorder Y'] {d' : X → Y'} {s' : Z → Y'}
    (h : Profile d s r w) (he : Extends d s d' s')
    {r' : X → ℚ} {w' : Z → ℚ} (h' : Profile d' s' r' w') :
    (∀ k : ℚ, 0 ≤ k → excess w' k = excess w k) ↔
      ∀ x z, d' x ≤ s' z → r x ≤ w z := by
  constructor
  · intro hh x z hxz
    by_contra! hlt
    obtain ⟨k,hk,hk'⟩ := exists_between hlt
    have hn := (h.nonneg z).trans hk.le
    have hc := h.cut k _ _ (he.subset (high r' k)) ((h'.attains hn).trans (hh k hn))
    have hx : x ∈ high r' k := hc.1 (mem_filter.mpr ⟨mem_univ _,hk'⟩)
    exact hk.not_ge (hc.2.2.1 z (mem_access.mpr ⟨x,hx,hxz⟩))
  intro ho k hk
  exact h'.unique_curve (h.nested he ho) hk

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
