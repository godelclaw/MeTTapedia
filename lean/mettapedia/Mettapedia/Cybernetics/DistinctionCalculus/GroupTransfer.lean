import Mettapedia.Cybernetics.DistinctionCalculus.GroupObserver

/-!
# Operational meaning of preservation grades

A reading at tolerance t names a finite group of diameter at most t
containing the actual input. For this reading semantics, a one-sided
preservation grade is exactly the least shift required for transfer
in every visible task with at least two available action words.
-/

namespace Mettapedia.Cybernetics.DistinctionCalculus.Tolerance

open Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset
variable {V U : Type*} {a : Tolerance V} {c : Tolerance U} {f : V → U}
  {b : ℕ} {d : ℚ}

theorem expands_iff_groups (hb : 2 ≤ b) (hd : 0 ≤ d) :
    a.ExpandsAtMost c f d ↔ a.diameter.Expands (c.pullback f).diameter b d := by
  classical
  constructor
  · intro step s _
    apply ((c.pullback f).diameter_le s _ (add_nonneg (a.diameter.nonneg _) hd)).mpr
    intro x hx y hy
    have le := a.diameter.edge_le hx hy
    rw [diameter_edge] at le
    exact (step x y).trans (add_le_add_left le d)
  · intro all x y
    have le := all {x,y} (card_le_two.trans hb)
    change (c.pullback f).diameter.edge x y ≤ a.diameter.edge x y + d at le
    simpa using le

theorem distorts_iff_groups (hb : 2 ≤ b) (hd : 0 ≤ d) :
    a.DistortsAtMost c f d ↔ a.diameter.Distorts (c.pullback f).diameter b d := by
  classical
  constructor
  · intro h
    refine ⟨(expands_iff_groups hb hd).mp h.expandsAtMost,?_⟩
    intro s _
    apply (a.diameter_le _ _ (add_nonneg ((c.pullback f).diameter.nonneg _) hd)).mpr
    intro x hx y hy
    have le := (c.pullback f).diameter.edge_le hx hy
    rw [diameter_edge,distance_pullback] at le
    linarith [(abs_le.mp (h x y)).1]
  · intro h x y
    have le := Dissimilarity.distorts_iff.mp h {x,y} (card_le_two.trans hb)
    change |(c.pullback f).diameter.edge x y - a.diameter.edge x y| ≤ d at le
    simpa using le

/-- Neither the number of repeated readings nor the length of the
observation history multiplies the required threshold shift. -/
theorem expands_iff_transfer (A : Type) [Fintype A] [Nonempty A] (n : ℕ)
    (enough : 2 ≤ Fintype.card A ^ n) (hd : 0 ≤ d) :
    a.ExpandsAtMost c f d ↔
      ∀ t : ℚ, 0 ≤ t → ∀ {X O W : Type} [Nonempty W] (M : System X A O W)
        (o : X → O), M.Visible o → ∀ (k : X → V) (p : Set X), System.uniform o p →
        M.observed k ((c.pullback f).diameter.sensor (t+d)) p n →
        M.observed k (a.diameter.sensor t) p n :=
  (expands_iff_groups enough hd).trans (Dissimilarity.operational A n hd)

/-- Retuning the tolerance is allowed. Keeping the original pair values
would in general double the necessary error. -/
theorem approximation (g : Dissimilarity V) (b : ℕ) (hd : 0 ≤ d) :
    (∃ a : Tolerance V, g.Distorts a.diameter b d) ↔
      ∀ s : Finset V, s.card ≤ b → g.birth s - g.pairwise.birth s ≤ 2*d := by
  rw [← Dissimilarity.pairwise_fit hd]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,t.binary_diameter,h⟩
  · rintro ⟨h,bin,fit⟩
    obtain ⟨t,rfl⟩ := (binary_iff_diameter h).mp bin
    exact ⟨t,fit⟩

end Mettapedia.Cybernetics.DistinctionCalculus.Tolerance
