import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessOrder

/-!
# Least representatives and the exact hereditary bound from chains
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}

theorem complete_iff [Finite X] [Finite W] (live : ∀ w, ∃ x, R w x) :
    Complete R p ↔ ∀ w (d : Finset W), w ∉ d → Uniform R p w d 0 := by
  constructor
  · intro h w d _
    obtain ⟨x,hx,t⟩ := h w
    exact Joint.uniform ⟨x,hx,fun v _ => t v⟩
  let _ := Fintype.ofFinite W
  intro h w
  have fresh : w ∉ univ.erase w := notMem_erase _ _
  obtain ⟨x,hx,t⟩ := (h w _ fresh).joint (live w) fresh
  refine ⟨x,hx,fun v => ?_⟩
  by_cases e : v = w
  · subst v
    exact fun _ z hz => ⟨hz,by simp [gap]⟩
  exact t v (mem_erase.mpr ⟨e,mem_univ _⟩)

noncomputable def minima (R : W → X → Prop) (p : W → X → ℝ) (u : W → ℝ)
    (s : Finset W) := s.filter (fun w => ∀ v ∈ s, Dominates R p u v w → v = w)

theorem Complete.forced (h : Complete R p) (sub : d ⊆ s)
    (cover : Covers R (TropicalMenu.shift p u) s d) : minima R p u s ⊆ d := by
  intro w hw
  obtain ⟨hs,a⟩ := mem_filter.mp hw
  obtain ⟨v,hv,b⟩ := h.covers.mp cover w hs
  exact a v (sub hv) b ▸ hv

theorem Complete.unique (h : Complete R p) (sep : Separated R p) (sub : d ⊆ s)
    (cover : Covers R (TropicalMenu.shift p u) s d)
    (priv : Private R (TropicalMenu.shift p u) d) : d = minima R p u s := by
  apply Subset.antisymm _ (h.forced sub cover)
  intro w hw
  refine mem_filter.mpr ⟨sub hw,fun v hv b => ?_⟩
  obtain ⟨z,hz,a⟩ := h.covers.mp cover v hv
  obtain rfl := h.private_iff.mp priv w hw z hz (a.trans b)
  exact Dominates.antisymm sep b a

theorem Complete.small (h : Complete R p) (sep : Separated R p) {r : ℕ} :
    Small R (TropicalMenu.shift p u) s r ↔ (minima R p u s).card ≤ r := by
  constructor
  · rintro ⟨d,hd,le,ok⟩
    exact (card_le_card (h.forced hd ok)).trans le
  intro le
  obtain ⟨d,hd,ok,priv⟩ := private_cover R (TropicalMenu.shift p u) s
  exact ⟨d,hd,by rw [h.unique sep hd ok priv]; exact le,ok⟩

theorem Complete.chains [Fintype W] (h : Complete R p) (sep : Separated R p) {r : ℕ} :
    width R (TropicalMenu.shift p u) univ ≤ r ↔
      ∃ c : W → Fin r, ∀ v w, c v = c w → Dominates R p u v w ∨ Dominates R p u w v := by
  let _ : PartialOrder W := {
    le := Dominates R p u
    le_refl := refl R p u
    le_trans := fun _ _ _ a b => a.trans b
    le_antisymm := fun _ _ a b => Dominates.antisymm sep a b }
  refine Iff.trans ?_ (Disclosure.chains_iff (α := W) (r := r)).symm
  rw [width_le_iff]
  constructor
  · intro b s ant
    apply b s (subset_univ _)
    apply h.private_iff.mpr
    intro w hw v hv le
    exact by_contra (fun ne => ant hv hw ne le)
  intro b s _ priv
  exact b s (fun v hv w hw ne le => ne (h.private_iff.mp priv w hw v hv le))

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
