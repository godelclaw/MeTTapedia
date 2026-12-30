import Mettapedia.Combinatorics.PolymerGas.CoverTour
import Mettapedia.Combinatorics.PolymerGas.Exclusion

/-!
# Ranked locality of signed cover sums

Each component comes with an excursion through its labels and a reserve
for further contacts. Local inequalities on the components imply a
discount on the whole removal history. A rank cutoff is needed only on
the initial labels, and no smallness of the unsigned partition sum is
required.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.CoverGas

open Restoration

variable {X C : Type*} {G : CoverGas X X C} {S T Y A : Finset X} {d : X → X → ℝ}
    {cost P : C → ℝ} {R a γ L t : ℝ} {x : X} {r : C}

/-- Local budget for the length of a walk joining labels, with
extra length R allowed for each further contact. The charge a per
removed label accounts for the change in the free partition sum. -/
structure TravelPrice (G : CoverGas X X C) (d : X → X → ℝ) (cost P : C → ℝ)
    (R a γ L : ℝ) : Prop where
  radius : 0 ≤ R
  discount : 0 ≤ γ
  length : 0 ≤ L
  pos : ∀ c ∈ G.pool, 0 ≤ P c
  tours : ∀ c ∈ G.pool, ∀ y ∈ G.foot c, Excursion d y (G.tags c) (G.foot c) R (P c)
  payment : ∀ c ∈ G.pool, cost c + a * (G.tags c).card + γ * (P c + R) ≤
    γ * L / 2 * (G.tags c).card

private theorem removed_card {U V : Finset X} (h : V ⊆ U) :
    ((U \ V).card : ℝ) = (U.card : ℝ) - V.card := by
  rw [card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]

/-- Every prefix of the removal through a given component admits a single
walk, keeping a reserve for future contacts. -/
theorem TravelPrice.joined (h : G.TravelPrice d cost P R a γ L)
    (hr : r ∈ G.pool) (hs : G.tags r ⊆ S) (hx : x ∈ G.foot r)
    (reach : G.Reached cost (S \ G.tags r) (G.foot r) T Y t) :
    ∃ B, P r ≤ B ∧ Excursion d x (S \ T) Y R B ∧
      t + cost r + a * (S.card - (T.card : ℝ)) + γ * B ≤
        γ * L / 2 * (S.card - (T.card : ℝ)) := by
  induction reach with
  | init =>
    rw [Finset.sdiff_sdiff_eq_self hs, removed_card hs]
    refine ⟨P r, le_rfl, h.tours r hr x hx, ?_⟩
    linarith only [h.payment r hr, mul_nonneg h.discount h.radius]
  | @step T Y t c reach hc hsub hn ih =>
    obtain ⟨B,hb,exc,he⟩ := ih
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hn
    have hu : G.tags c ⊆ S := hsub.trans (reach.subset.trans sdiff_subset)
    have hid : S \ (T \ G.tags c) = (S \ T) ∪ G.tags c := by
      ext z
      have : z ∈ G.tags c → z ∈ S := fun hz => hu hz
      simp only [mem_sdiff,mem_union]
      tauto
    rw [hid, removed_card hsub]
    refine ⟨B + P c + R, ?_, exc.join (h.tours c hc y hy) hy' h.radius, ?_⟩
    · linarith only [hb,h.pos c hc,h.radius]
    linarith only [h.payment c hc,he]

/-- If every label has level below j, a long first component leaves a
discount even after paying for all the labels subsequently removed. -/
theorem TravelPrice.saving (h : G.TravelPrice d cost P R a γ L)
    (ht : ∀ i j k, d i k ≤ d i j + d j k)
    {j : ℕ} (ha : S ⊆ A) (hl : ∀ y ∈ S, level d L A y < j)
    (hr : r ∈ G.pool) (hs : G.tags r ⊆ S) (hx : x ∈ G.foot r)
    (hx' : x ∈ G.tags r) (hp : (j : ℝ) * L ≤ P r)
    (reach : G.Reached cost (S \ G.tags r) (G.foot r) T Y t) :
    t + cost r + a * (S.card - (T.card : ℝ)) ≤ -(γ * (j * L) / 2) := by
  obtain ⟨B,hb,exc,he⟩ := h.joined hr hs hx reach
  have hjb := hp.trans hb
  have hcb : (S.card - (T.card : ℝ)) * L ≤ B := by
    rw [← removed_card (reach.subset.trans sdiff_subset)]
    by_cases hj : j ≤ (S \ T).card
    · have hxt : x ∉ T := fun hmem => (mem_sdiff.mp (reach.subset hmem)).2 hx'
      exact (exc.price ht (mem_sdiff.mpr ⟨hs hx',hxt⟩) (sdiff_subset.trans ha)
        (fun y hy => (hl y (mem_sdiff.mp hy).1).trans_le hj)).le
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_ge hj) h.length).trans hjb
  linarith only [he,mul_le_mul_of_nonneg_left hcb h.discount,
    mul_le_mul_of_nonneg_left hjb h.discount]

/-- Local comparison of two signed cover sums. If the weights differ
only on components with a given label and long excursion budget, the
level bound turns single-component estimates into exponential accuracy. -/
theorem ranked_log (w : C → ℝ) {j : ℕ} {ε : ℝ}
    (h : G.TravelPrice d cost P R a γ L)
    (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (ha : S ⊆ A) (hl : ∀ y ∈ S, level d L A y < j)
    (ho : 0 < G.total S ∅) (hn : 0 < (G.reweight w).total S ∅)
    (hag : ∀ c ∈ G.pool, x ∉ G.foot c → w c = G.weight c)
    (hit : G.HitBound cost ε)
    (root : (∑ c ∈ G.changes S x w, |w c - G.weight c| * Real.exp (-cost c) *
      Real.exp (ε * (G.foot c).card)) ≤ 1)
    (long : ∀ c ∈ G.changes S x w, x ∈ G.tags c ∧ (j : ℝ) * L ≤ P c)
    (free : ∀ T ⊆ S, x ∉ T →
      |G.total T ∅| ≤ min ((G.reweight w).total S ∅) (G.total S ∅) *
      Real.exp (a * (S.card - (T.card : ℝ)))) :
    |Real.log ((G.reweight w).total S ∅) - Real.log (G.total S ∅)| ≤
      Real.exp (-(γ * (j * L) / 2)) := by
  refine G.log_influence S x w (a := a) ho hn hag hit root ?_ ?_
  · intro c hc T Y t hr
    exact free T (hr.subset.trans sdiff_subset) fun hx =>
      (mem_sdiff.mp (hr.subset hx)).2 (long c hc).1
  intro c hc T Y t hr
  obtain ⟨hp,hs,_,hx⟩ := G.mem_contacts.mp (mem_filter.mp hc).1
  exact h.saving ht ha hl hp hs hx (long c hc).1 (long c hc).2 hr

end Mettapedia.Combinatorics.PolymerGas.CoverGas
