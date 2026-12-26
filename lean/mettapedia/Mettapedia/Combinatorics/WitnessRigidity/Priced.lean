import Mettapedia.Combinatorics.WitnessRigidity.Disclosure

/-!
# Representatives at every budget

A continuation can observe feasibility at any threshold in a preorder. Prices
may depend on both witness and continuation. Only the offered menu is finite.

The minimum for one menu is a minimum over private covers. Over all submenus
it is a maximum over private patterns. These two optimizations can differ.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset
variable {W X P : Type*} [Preorder P]

/-- Observable at continuation `x` with budget `b`. -/
def Within (R : W → X → Prop) (p : W → X → P) (s : Finset W) (x : X) (b : P) :=
  ∃ w ∈ s, R w x ∧ p w x ≤ b

/-- Every usable witness can be replaced at no greater price, separately for
each continuation. The same replacement need not serve every continuation. -/
def Covers (R : W → X → Prop) (p : W → X → P) (s d : Finset W) :=
  ∀ w ∈ s, ∀ x, R w x → ∃ v ∈ d, R v x ∧ p v x ≤ p w x

/-- A private continuation only has to exclude alternatives at or below the
price of the witness it distinguishes. -/
def Private (R : W → X → Prop) (p : W → X → P) (s : Finset W) :=
  ∀ w ∈ s, ∃ x, R w x ∧ ∀ v ∈ s, R v x → p v x ≤ p w x → v = w

variable {R : W → X → Prop} {p : W → X → P} {s d t : Finset W}

theorem Covers.of_subset (h : s ⊆ d) : Covers R p s d :=
  fun w hw _ hx => ⟨w, h hw, hx, le_rfl⟩

theorem Covers.trans (h : Covers R p s d) (k : Covers R p d t) : Covers R p s t := by
  intro w hw x hx
  obtain ⟨v, hv, hy, hvw⟩ := h w hw x hx
  obtain ⟨u, hu, hz, huv⟩ := k v hv x hy
  exact ⟨u, hu, hz, huv.trans hvw⟩

theorem covers_iff : Covers R p s d ↔ ∀ x b, Within R p s x b → Within R p d x b := by
  constructor
  · rintro h x b ⟨w, hw, hx, hb⟩
    obtain ⟨v, hv, hy, hvw⟩ := h w hw x hx
    exact ⟨v, hv, hy, hvw.trans hb⟩
  · exact fun h w hw x hx => h x (p w x) ⟨w, hw, hx, le_rfl⟩

theorem represents_iff (hd : d ⊆ s) :
    Covers R p s d ↔ ∀ x b, Within R p s x b ↔ Within R p d x b :=
  ⟨fun h x b => ⟨covers_iff.mp h x b, covers_iff.mp (.of_subset hd) x b⟩,
   fun h => covers_iff.mpr fun x b => (h x b).mp⟩

theorem Private.mono (h : Private R p s) (hd : d ⊆ s) : Private R p d := by
  intro w hw
  obtain ⟨x, hx, hu⟩ := h w (hd hw)
  exact ⟨x, hx, fun v hv => hu v (hd hv)⟩

theorem Private.forced (h : Private R p s) (hd : d ⊆ s) (ok : Covers R p s d) :
    s ⊆ d := by
  intro w hw
  obtain ⟨x, hx, hu⟩ := h w hw
  obtain ⟨v, hv, hy, hvw⟩ := ok w hw x hx
  exact hu v (hd hv) hy hvw ▸ hv

/-- A fixed finite ambient menu permits a reduction to ordinary disclosure
even when the total set of possible witnesses is infinite. -/
noncomputable def tests (R : W → X → Prop) (p : W → X → P) (t : Finset W)
    (z : X × P) : Finset W := by
  classical
  exact t.filter fun w => R w z.1 ∧ p w z.1 ≤ z.2

theorem mem_tests {w : W} {x : X} {b : P} :
    w ∈ tests R p t (x,b) ↔ w ∈ t ∧ R w x ∧ p w x ≤ b := by
  classical
  exact mem_filter

theorem feasible_iff (hs : s ⊆ t) (x : X) (b : P) :
    Disclosure.feasible (tests R p t) s (x,b) ↔ Within R p s x b := by
  simp only [Disclosure.feasible, Within, mem_tests]
  exact ⟨fun ⟨w, hw, _, e⟩ => ⟨w, hw, e⟩, fun ⟨w, hw, e⟩ => ⟨w, hw, hs hw, e⟩⟩

theorem disclosure_iff (hs : s ⊆ t) (hd : d ⊆ t) :
    Disclosure.covers (tests R p t) s d ↔ Covers R p s d := by
  rw [covers_iff]
  simp only [Disclosure.covers, Prod.forall, feasible_iff hs, feasible_iff hd]

theorem matching_iff (hs : s ⊆ t) :
    Disclosure.Matching (tests R p t) s ↔ Private R p s := by
  constructor
  · intro h w hw
    obtain ⟨⟨x,b⟩, hx, hu⟩ := h w hw
    obtain ⟨_, e, le⟩ := mem_tests.mp hx
    exact ⟨x, e, fun v hv f hle => hu v hv (mem_tests.mpr ⟨hs hv, f, hle.trans le⟩)⟩
  · intro h w hw
    obtain ⟨x, hx, hu⟩ := h w hw
    refine ⟨(x, p w x), mem_tests.mpr ⟨hs hw, hx, le_rfl⟩, fun v hv e => ?_⟩
    obtain ⟨_, f, hle⟩ := mem_tests.mp e
    exact hu v hv f hle

theorem private_cover (R : W → X → Prop) (p : W → X → P) (s : Finset W) :
    ∃ d ⊆ s, Covers R p s d ∧ Private R p d := by
  obtain ⟨d, hd, hc, hm⟩ := Disclosure.private_menu (tests R p s) s
  exact ⟨d, hd, (disclosure_iff (Subset.refl _) hd).mp hc, (matching_iff hd).mp hm⟩

theorem private_iff :
    Private R p s ↔ ∀ d ⊆ s, Covers R p s d → s ⊆ d := by
  refine ⟨fun h _ => h.forced, fun h => ?_⟩
  obtain ⟨d, hd, hc, hm⟩ := private_cover R p s
  exact hm.mono (h d hd hc)

theorem private_cover_iff (hd : d ⊆ s) (hc : Covers R p s d) :
    Private R p d ↔ ∀ t ⊆ d, Covers R p s t → d ⊆ t := by
  rw [private_iff]
  exact ⟨fun h t ht k => h t ht ((Covers.of_subset hd).trans k),
    fun h t ht k => h t ht (hc.trans k)⟩

/-- A bound for the smallest representative subfamily of a single menu. -/
def Small (R : W → X → Prop) (p : W → X → P) (s : Finset W) (r : ℕ) :=
  ∃ d ⊆ s, d.card ≤ r ∧ Covers R p s d

variable {r : ℕ} {allowed : Finset W → Prop}

theorem small_iff :
    Small R p s r ↔ ∃ d ⊆ s, d.card ≤ r ∧ Covers R p s d ∧ Private R p d := by
  constructor
  · rintro ⟨d, hd, le, hc⟩
    obtain ⟨t, ht, ht', hm⟩ := private_cover R p d
    exact ⟨t, ht.trans hd, (card_le_card ht).trans le, hc.trans ht', hm⟩
  · rintro ⟨d, hd, le, hc, _⟩
    exact ⟨d, hd, le, hc⟩

/-- Exact uniform bound over any hereditary family of finite menus. -/
theorem bound_iff (down : ∀ s, allowed s → ∀ d ⊆ s, allowed d) :
    (∀ s, allowed s → Small R p s r) ↔
      ∀ s, allowed s → Private R p s → s.card ≤ r := by
  constructor
  · intro h s hs hm
    obtain ⟨d, hd, le, hc⟩ := h s hs
    exact (card_le_card (hm.forced hd hc)).trans le
  · intro h s hs
    obtain ⟨d, hd, hc, hm⟩ := private_cover R p s
    exact ⟨d, hd, h d (down s hs d hd) hm, hc⟩

/-- The worst minimum on submenus of a finite universe. -/
noncomputable def width (R : W → X → Prop) (p : W → X → P) (t : Finset W) : ℕ := by
  classical
  exact (t.powerset.filter (Private R p)).sup Finset.card

theorem width_le_iff : width R p t ≤ r ↔ ∀ s ⊆ t, Private R p s → s.card ≤ r := by
  classical
  simp [width, Finset.sup_le_iff, and_imp]

theorem width_spec : width R p t ≤ r ↔ ∀ s ⊆ t, Small R p s r := by
  rw [width_le_iff]
  exact (bound_iff (allowed := fun s => s ⊆ t) (fun _ hs _ hd => hd.trans hs)).symm

theorem width_attained (R : W → X → Prop) (p : W → X → P) (t : Finset W) :
    ∃ s ⊆ t, Private R p s ∧ s.card = width R p t := by
  classical
  let F := t.powerset.filter (Private R p)
  have ne : F.Nonempty := ⟨∅, mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), fun w hw => False.elim (notMem_empty w hw)⟩⟩
  obtain ⟨s, hs, hmax⟩ := exists_max_image F Finset.card ne
  obtain ⟨ht, hm⟩ := mem_filter.mp hs
  refine ⟨s, mem_powerset.mp ht, hm, le_antisymm ?_ ?_⟩
  · exact width_le_iff.mp le_rfl s (mem_powerset.mp ht) hm
  · exact width_le_iff.mpr fun d hd h => hmax d (mem_filter.mpr ⟨mem_powerset.mpr hd, h⟩)

end Mettapedia.Combinatorics.WitnessRigidity.Priced
