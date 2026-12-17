import MettapediaFourColor.LocalLevels

/-!
# Strict local completion on nonperiodic bands of even rings

The geometry consists of ordered rows with one vertical edge at each
vertex. Consecutive rows need not repeat any pattern. A row is described
by positions, with consecutive positions adjacent and the end positions
allowed to meet. No vertex colours or chosen cut are part of the layout.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {h pos : V → ℕ} {n k : ℕ}

def follows (m i j : ℕ) := j = i+1 ∨ (i+1 = m ∧ j = 0)

structure Rings (G : SimpleGraph V) (h pos : V → ℕ) (n k : ℕ) where
  length : ℕ → ℕ
  site : ℕ → ℕ → V
  range : ∀ x, h x < n
  slot : ∀ x, pos x < length (h x)
  lookup : ∀ x, site (h x) (pos x) = x
  bounded : ∀ i, i < n → 0 < length i ∧ length i ≤ k ∧ Even (length i)
  on_row : ∀ i j, i < n → j < length i → h (site i j) = i
  along : ∀ i j, i < n → j+1 < length i → G.Adj (site i j) (site i (j+1))
  within : ∀ ⦃x y⦄, G.Adj x y → h x = h y →
    follows (length (h x)) (pos x) (pos y) ∨ follows (length (h x)) (pos y) (pos x)
  step : ∀ ⦃x y⦄, G.Adj x y → h x ≤ h y + 1
  wire : ∀ x, ∃! y, G.Adj x y ∧ h x ≠ h y

theorem follows.parity {m i j : ℕ} (a : follows m i j) (e : Even m) :
    (i : F2) ≠ j := by
  obtain ⟨l,rfl⟩ := e
  intro d
  rw [ZMod.natCast_eq_natCast_iff] at d
  unfold Nat.ModEq at d
  unfold follows at a
  omega

namespace Rings

variable (b : Rings G h pos n k)

include b in
theorem state : State G (vertical G h) (fun x => pos x) := by
  refine ⟨fun _ _ e => e.1,fun i _ _ x y => (b.wire i).unique x y,?_⟩
  intro x y e z
  have eq : h x = h y := Classical.byContradiction fun t => z ⟨e,t⟩
  have a := (b.bounded _ (b.range x)).2.2
  exact (b.within e eq).elim (fun u => u.parity a) (fun u => (u.parity a).symm)

include b in
theorem finished : ∀ i, ¬Free (vertical G h) i :=
  fun i a => (b.wire i).exists.elim fun j e => a j e

variable [Fintype V] [DecidableRel G.Adj]

include b in
theorem distance (g : Geometry G) (x y : V) (e : h x = h y) : G.dist x y ≤ k := by
  have close (i j l) (a : i < n) (d : j ≤ l) (z : l < b.length i) :
      G.dist (b.site i j) (b.site i l) ≤ l - j := by
    induction l with
    | zero =>
      have : j = 0 := by omega
      simp [this]
    | succ l ih =>
      by_cases endpt : j = l+1
      · simp [endpt]
      have := next_dist g (ih (by omega) (by omega)) (b.along _ _ a z)
      omega
  have le : ∀ x y, h x = h y → pos x ≤ pos y → G.dist x y ≤ k := by
    intro i j ij t
    have d := close (h j) _ _ (b.range j) t (b.slot j)
    have m := (b.bounded _ (b.range j)).2.1
    have l := b.lookup i
    rw [ij] at l
    rw [b.lookup,l] at d
    have := b.slot j
    omega
  rcases le_total (pos x) (pos y) with l|l
  · exact le x y e l
  rw [dist_comm]
  exact le y x e.symm l

include b in
theorem levels (g : Geometry G) : Levels G h n k := by
  refine ⟨b.range,?_,b.step,b.wire,?_,b.distance g⟩
  · exact fun i a => ⟨_,b.on_row i 0 a (b.bounded i a).1⟩
  intro i a
  have u : row h i ⊆ (Finset.range (b.length i)).image (b.site i) := by
    intro x e
    have v := mem_row.mp e
    subst i
    exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (b.slot x),b.lookup x⟩
  exact (Finset.card_le_card u).trans (Finset.card_image_le.trans (by
    rw [Finset.card_range]; exact (b.bounded _ a).2.1))

theorem strict (g : Geometry G) {p : V → F2} (peak : Peak G p) :
    StrictPath (Both G (78*k + 8*k) (reach k + 2*k + 2))
      (now (base (peak.stable g))) (now b.state) :=
  spatial_strict g peak b.state b.finished ((b.levels g).sweep g)

include b in
theorem colour (g : Geometry G) : TaitColorable G := by
  classical
  exact terminal (hasCubicIncidentEdgeTriples_of_degree_eq_three g.cubic) b.state b.finished

end Rings
end
end FourColor.Augment.Local
