import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureSplit

/-!
# Minimal decision tests on sets of reachable budgets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

/-- Replacing all entries below a threshold by one positive level and all
others by a larger level preserves the side information. -/
def Stable (R : (I → ℝ) → Prop) : Prop :=
  ∀ ε, R ε → (∀ i, 0 ≤ ε i) → ∀ u a b : ℝ, 0 < a → a < b → R (splitAt (below ε u) a b)

def Visible (R : (I → ℝ) → Prop) (s : Finset I) : Prop :=
  1 < s.card ∧ ∃ ε, R ε ∧ (∀ i, 0 ≤ ε i) ∧ ∃ u, below ε u = s

def shapes (R : (I → ℝ) → Prop) := univ.filter (Visible R)

def Decides (R : (I → ℝ) → Prop) (F : Finset (I → ℝ)) :=
  ∀ ε, R ε → (∀ i, 0 ≤ ε i) → ((∀ p ∈ F, Passes ε p) ↔ Allowed ε)

def Menu (R : (I → ℝ) → Prop) (F : Finset (I → ℝ)) :=
  (∀ p ∈ F, ∀ i, 0 ≤ p i) ∧ Decides R F

variable {ε : I → ℝ} {F : Finset (I → ℝ)} {s t : Finset I}
  {R : (I → ℝ) → Prop}

theorem sufficient (hF : ∀ p ∈ F, ∀ i, 0 ≤ p i)
    (h : ∀ s, Visible R s → ∃ p ∈ F, OnRay s p) : Decides R F := by
  intro ε he hε
  refine ⟨?_,fun ht p hp => transfer_iff.mp ht univ p (hF p hp)⟩
  intro hf
  apply (thresholds hε).mpr
  intro u hu
  obtain ⟨p,hp,c,hc,hp'⟩ := h _ ⟨hu,ε,he,hε,u,rfl⟩
  have hh := (full_price pairs_avoid pairs_nn (hF p hp)).mp (hf p hp)
  rw [hp',scaled ends unitWeight _ hc,cost_of_cut,cost,← mul_sum] at hh
  exact le_of_mul_le_mul_left hh hc

theorem criterion (hr : Stable R) (hF : ∀ p ∈ F, ∀ i, 0 ≤ p i) :
    Decides R F ↔ ∀ s, Visible R s → ∃ p ∈ F, OnRay s p := by
  refine ⟨?_,sufficient hF⟩
  rintro h s ⟨hs,ε,he,hε,u,rfl⟩
  by_contra! hn
  obtain ⟨a,b,ha,hb,hp,ht⟩ := split_separator hs hF hn
  apply ht
  apply (h _ (hr ε he hε u a b ha hb) ?_).mp hp
  intro i
  unfold splitAt
  split
  · exact ha.le
  exact (ha.trans hb).le

theorem lower (hr : Stable R) (h : Menu R F) : (shapes R).card ≤ F.card := by
  apply le_trans _ (card_image_le (s := F) (f := active))
  apply card_le_card
  intro s hs
  obtain ⟨p,hp,he⟩ := (criterion hr h.1).mp h.2 s (mem_filter.mp hs).2
  exact mem_image.mpr ⟨p,hp,he.active_eq⟩

def menu (R : (I → ℝ) → Prop) := (shapes R).image (fun s => cut s (fun _ => 1))

theorem upper (R : (I → ℝ) → Prop) : Menu R (menu R) := by
  have hF : ∀ p ∈ menu R, ∀ i, 0 ≤ p i := by
    intro p hp i
    obtain ⟨t,_,rfl⟩ := mem_image.mp hp
    unfold cut
    split <;> simp
  refine ⟨hF,sufficient hF ?_⟩
  intro s hs
  exact ⟨_,mem_image_of_mem _ (by simp [shapes,hs] : s ∈ shapes R),1,one_pos,rfl⟩

theorem exact_size (R : (I → ℝ) → Prop) (hr : Stable R) :
    (menu R).card = (shapes R).card :=
  le_antisymm card_image_le (lower hr (upper R))

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
