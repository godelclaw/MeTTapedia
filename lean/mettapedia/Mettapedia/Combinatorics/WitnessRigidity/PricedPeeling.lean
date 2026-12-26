import Mettapedia.Combinatorics.WitnessRigidity.PricedPatterns

/-!
# How many ordered price levels are necessary?

In one round remove every row with a column unique among the remaining
rows. This is parallel peeling of the hypergraph whose edges are rows.
One round corresponds to the most expensive remaining price level.

A nonempty fixed point is a stopping set. Containing one rules out every
linear price order, however many levels it has.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset
variable {W X : Type*} {R : W → X → Prop} {s t : Finset W} {n k : ℕ}

def Exposed (R : W → X → Prop) (s : Finset W) (w : W) :=
  ∃ x, R w x ∧ ∀ v ∈ s, R v x → v = w

noncomputable def step (R : W → X → Prop) (s : Finset W) : Finset W := by
  classical
  exact s.filter fun w => ¬ Exposed R s w

noncomputable def peel (R : W → X → Prop) : ℕ → Finset W → Finset W
  | 0, s => s
  | k+1, s => peel R k (step R s)

/-- Witnesses still present in later rounds are cheaper. -/
noncomputable def price (R : W → X → Prop) : ℕ → Finset W → W → ℕ
  | 0, _, _ => 0
  | k+1, s, w => by
    classical
    exact if w ∈ step R s then price R k (step R s) w else k

theorem mem_step {w : W} : w ∈ step R s ↔ w ∈ s ∧ ¬ Exposed R s w := by
  classical
  exact mem_filter

theorem step_subset : step R s ⊆ s := fun _ h => (mem_step.mp h).1

theorem step_mono (h : s ⊆ t) : step R s ⊆ step R t := by
  intro w hw
  obtain ⟨hw, e⟩ := mem_step.mp hw
  refine mem_step.mpr ⟨h hw, fun ⟨x, hx, hu⟩ => ?_⟩
  exact e ⟨x, hx, fun v hv => hu v (h hv)⟩

theorem peel_mono (h : s ⊆ t) : peel R k s ⊆ peel R k t := by
  induction k generalizing s t with
  | zero => exact h
  | succ k ih => exact ih (step_mono h)

theorem peel_subset : peel R k s ⊆ s := by
  induction k generalizing s with
  | zero => exact Subset.refl _
  | succ k ih => exact ih.trans step_subset

theorem peel_add : peel R (n+k) s = peel R k (peel R n s) := by
  induction n generalizing s with
  | zero => simp [peel]
  | succ n ih => rw [Nat.succ_add, peel, peel, ih]

theorem peel_later (h : n ≤ k) (e : peel R n s = ∅) : peel R k s = ∅ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [peel_add, e]
  exact subset_empty.mp peel_subset

/-- All rows at the largest possible price must depart in the first round. -/
theorem cheaper_step {p : W → ℕ} (h : Private R (fixed p) s)
    (bound : ∀ w ∈ s, p w < k+1) : ∀ w ∈ step R s, p w < k := by
  intro w hw
  obtain ⟨hm, ne⟩ := mem_step.mp hw
  obtain ⟨x, hx, hu⟩ := h w hm
  by_contra! hge
  exact ne ⟨x, hx, fun v hv he => hu v hv he ((Nat.le_of_lt_succ (bound v hv)).trans hge)⟩

theorem peel_of_private {p : W → ℕ} (h : Private R (fixed p) s)
    (bound : ∀ w ∈ s, p w < k) : peel R k s = ∅ := by
  induction k generalizing s with
  | zero => exact eq_empty_iff_forall_notMem.mpr fun w hw => Nat.not_lt_zero _ (bound w hw)
  | succ k ih => exact ih (h.mono step_subset) (cheaper_step h bound)

/-- An explicit price realizing the round upper bound. -/
theorem price_spec (e : peel R k s = ∅) :
    (∀ w ∈ s, price R k s w < k) ∧ Private R (fixed (price R k s)) s := by
  classical
  induction k generalizing s with
  | zero =>
    change s = ∅ at e
    simp [e, Private]
  | succ k ih =>
    obtain ⟨bound, priv⟩ := ih (s := step R s) e
    constructor
    · intro w _
      rw [price]
      split
      · exact Nat.lt_succ_of_lt (bound _ ‹_›)
      · exact Nat.lt_succ_self _
    intro w hw
    by_cases keep : w ∈ step R s
    · obtain ⟨x, hx, hu⟩ := priv w keep
      refine ⟨x, hx, fun v hv he le => ?_⟩
      simp only [fixed, price, ite_eq_left keep] at le
      split at le
      · exact hu v ‹_› he le
      · exact False.elim ((bound w keep).not_ge le)
    · have h : Exposed R s w := by
        by_contra bad
        exact keep (mem_step.mpr ⟨hw, bad⟩)
      obtain ⟨x, hx, hu⟩ := h
      exact ⟨x, hx, fun v hv he _ => hu v hv he⟩

theorem peel_iff :
    peel R k s = ∅ ↔ ∃ p : W → ℕ, (∀ w ∈ s, p w < k) ∧ Private R (fixed p) s :=
  ⟨fun e => ⟨_, price_spec e⟩, fun ⟨_, b, h⟩ => peel_of_private h b⟩

theorem peel_fin_iff [NeZero k] :
    peel R k s = ∅ ↔ ∃ p : W → Fin k, Private R (fixed p) s := by
  classical
  constructor
  · intro e
    obtain ⟨b, h⟩ := price_spec e
    let p : W → Fin k := fun w => if hw : w ∈ s then ⟨_, b w hw⟩ else 0
    refine ⟨p, fun w hw => ?_⟩
    obtain ⟨x, hx, hu⟩ := h w hw
    refine ⟨x, hx, fun v hv he le => hu v hv he ?_⟩
    change (p v).val ≤ (p w).val at le
    simpa only [p, dite_eq_left hw, dite_eq_left hv, fixed] using le
  · rintro ⟨p, h⟩
    exact peel_of_private (p := fun w => (p w).val)
      (fun w hw => by
        obtain ⟨x, hx, hu⟩ := h w hw
        exact ⟨x, hx, fun v hv he le => hu v hv he le⟩) (fun w _ => (p w).isLt)

theorem blocks_peel_iff :
    Blocks R t n k ↔ ∃ s ⊆ t, s.card = n ∧ peel R k s = ∅ := by
  by_cases hk : k = 0
  · subst k
    constructor
    · rintro ⟨c, _⟩
      have hn : n = 0 := by
        by_contra hn
        exact Fin.elim0 (c ⟨0, Nat.pos_of_ne_zero hn⟩)
      exact ⟨∅, empty_subset _, hn.symm, rfl⟩
    · rintro ⟨s, _, rfl, h⟩
      change s = ∅ at h
      subst s
      exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · let : NeZero k := ⟨hk⟩
    rw [blocks_iff]
    constructor
    · rintro ⟨p, h⟩
      obtain ⟨s, hs, card, priv⟩ := le_width_iff.mp h
      exact ⟨s, hs, card, peel_fin_iff.mpr ⟨p, priv⟩⟩
    · rintro ⟨s, hs, rfl, e⟩
      obtain ⟨p, h⟩ := peel_fin_iff.mp e
      exact ⟨p, card_le_width hs h⟩

theorem triangular_peel_iff :
    Triangular R t n ↔ ∃ s ⊆ t, s.card = n ∧ peel R n s = ∅ := by
  rw [← singleton_blocks_iff, blocks_peel_iff]

/-- A stopping set can be empty. Every column meets it zero or at least
twice. This definition also permits a row with empty support. -/
def Stopping (R : W → X → Prop) (s : Finset W) := step R s = s

theorem stopping_iff : Stopping R s ↔
    ∀ w ∈ s, ∀ x, R w x → ∃ v ∈ s, R v x ∧ v ≠ w := by
  constructor
  · intro h w hw x hx
    by_contra! e
    have hm : w ∈ step R s := (show step R s = s from h).symm ▸ hw
    exact (mem_step.mp hm).2 ⟨x, hx, e⟩
  · intro h
    refine Subset.antisymm step_subset fun w hw => mem_step.mpr ⟨hw, ?_⟩
    rintro ⟨x, hx, hu⟩
    obtain ⟨v, hv, e, ne⟩ := h w hw x hx
    exact ne (hu v hv e)

theorem Stopping.fixed (h : Stopping R s) (k : ℕ) : peel R k s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [peel, show step R s = s from h, ih]

theorem stabilized (b : s.card ≤ k) : Stopping R (peel R k s) := by
  induction k generalizing s with
  | zero =>
    have e : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero b)
    subst s
    exact subset_empty.mp step_subset
  | succ k ih =>
    by_cases h : Stopping R s
    · rwa [h.fixed]
    have lt : (step R s).card < s.card := by
      by_contra! ge
      exact h (eq_of_subset_of_card_le step_subset ge)
    exact ih (Nat.le_of_lt_succ (lt.trans_le b))

/-- The remaining rows form the greatest stopping set inside the menu. -/
noncomputable def core (R : W → X → Prop) (s : Finset W) := peel R s.card s

theorem core_stopping : Stopping R (core R s) := stabilized le_rfl

theorem core_subset : core R s ⊆ s := peel_subset

theorem Stopping.subset_core (h : Stopping R s) : s ⊆ core R t ↔ s ⊆ t :=
  ⟨fun e => e.trans core_subset,
    fun e => (h.fixed t.card) ▸ (peel_mono (R := R) (k := t.card) e)⟩

theorem core_mono (h : s ⊆ t) : core R s ⊆ core R t :=
  core_stopping.subset_core.mpr (core_subset.trans h)

theorem core_idem : core R (core R s) = core R s := core_stopping.fixed _

theorem core_empty_iff :
    core R s = ∅ ↔ ∀ d ⊆ s, Stopping R d → d = ∅ := by
  refine ⟨fun e d hd h => subset_empty.mp ?_, fun h => h _ core_subset core_stopping⟩
  rw [← e]
  exact h.subset_core.mpr hd

theorem core_empty_iff_price :
    core R s = ∅ ↔ ∃ p : W → ℕ, Private R (fixed p) s := by
  constructor
  · exact fun e => ⟨_, (price_spec e).2⟩
  · rintro ⟨p,h⟩
    refine core_empty_iff.mpr fun d hd hstop => ?_
    have e := peel_of_private (k := d.sup p + 1) (h.mono hd)
      (fun w hw => Nat.lt_succ_of_le (le_sup hw))
    rwa [hstop.fixed] at e

theorem triangular_core_iff :
    Triangular R t n ↔ ∃ s ⊆ t, s.card = n ∧ core R s = ∅ := by
  rw [triangular_peel_iff]
  exact exists_congr fun s => and_congr_right fun _ => and_congr_right fun e => by
    rw [core, e]

end Mettapedia.Combinatorics.WitnessRigidity.Priced
