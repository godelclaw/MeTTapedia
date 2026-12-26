import Mettapedia.Combinatorics.WitnessRigidity.PricedPeeling

/-!
# Separating examples for the representative bounds

A chain of nested supports realizes the entire factor paid for ordered
levels. Incomparable prices and prices charged by the continuation itself
can each force every row of an all-ones matrix. A single offered menu
can have a smaller optimum than its hereditary closure.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset
variable {W X P : Type*} {R : W → X → Prop} {p : W → X → P} {s t : Finset W}

theorem width_le_card [Preorder P] : width R p t ≤ t.card :=
  width_le_iff.mpr fun _ hs _ => card_le_card hs

theorem maximal_iff [Preorder P] : width R p t = t.card ↔ Private R p t := by
  constructor
  · intro e
    obtain ⟨s, hs, h, eq⟩ := width_attained R p t
    exact h.mono (eq_of_subset_of_card_le hs (eq.trans e).ge).symm.subset
  · exact fun h => le_antisymm width_le_card (card_le_width (Subset.refl _) h)

theorem nested (h : ∀ u ∈ t, ∀ v ∈ t,
    (∀ x, R u x → R v x) ∨ (∀ x, R v x → R u x)) :
    freeWidth R t ≤ 1 := by
  apply width_le_iff.mpr
  intro d hd priv
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨x, hx, ux⟩ := priv u hu
  obtain ⟨y, hy, vy⟩ := priv v hv
  rcases h u (hd hu) v (hd hv) with a | b
  · exact (ux v hv (a x hx) le_rfl).symm
  · exact vy u hu (b y hy) le_rfl

/-- All static prices are tied if feasibility is the only observation. -/
theorem staircase_free [LinearOrder W] (t : Finset W) :
    freeWidth (fun w x : W => x ≤ w) t ≤ 1 := by
  apply nested
  intro u _ v _
  rcases le_total u v with h | h
  · exact .inl fun _ e => e.trans h
  · exact .inr fun _ e => e.trans h

theorem staircase_priced [LinearOrder W] (t : Finset W) :
    width (fun w x : W => x ≤ w) (fixed id) t = t.card :=
  maximal_iff.mpr fun w _ => ⟨w, le_rfl, fun _ _ h e => le_antisymm e h⟩

theorem staircase_sharp (k : ℕ) [NeZero k] :
    freeWidth (fun w x : Fin k => x ≤ w) univ = 1 ∧
    width (fun w x : Fin k => x ≤ w) (fixed id) univ = k := by
  refine ⟨le_antisymm (staircase_free _) (free_iff.mpr ?_), ?_⟩
  · exact ⟨fun _ => 0, fun _ => 0, fun _ _ _ => Subsingleton.elim _ _,
      fun _ => mem_univ _, fun _ => le_rfl, fun _ _ _ _ => Subsingleton.elim _ _⟩
  · simpa using staircase_priced (univ : Finset (Fin k))

theorem all_ones_iff [Preorder P] [Nonempty X] (q : W → P) :
    Private (fun (_ : W) (_ : X) => True) (fixed q) s ↔
      ∀ w ∈ s, ∀ v ∈ s, q v ≤ q w → v = w := by
  constructor
  · intro h w hw v hv le
    obtain ⟨_, _, hu⟩ := h w hw
    exact hu v hv trivial le
  · exact fun h w hw => ⟨Classical.arbitrary X, trivial, fun v hv _ => h w hw v hv⟩

theorem all_ones_ordered [LinearOrder P] (q : W → P) :
    width (fun (_ : W) (_ : X) => True) (fixed q) t ≤ 1 := by
  apply width_le_iff.mpr
  intro d _ priv
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨_, _, ux⟩ := priv u hu
  obtain ⟨_, _, vy⟩ := priv v hv
  rcases le_total (q u) (q v) with a | b
  · exact vy u hu trivial a
  · exact (ux v hv trivial b).symm

/-- Singleton sets are incomparable, so even one continuation can force all rows. -/
theorem all_ones_partial (t : Finset W) :
    width (fun (_ : W) (_ : Unit) => True) (fixed fun w => ({w} : Set W)) t = t.card := by
  apply maximal_iff.mpr
  rw [all_ones_iff]
  exact fun _ _ _ _ e => Set.mem_singleton_iff.mp (e (Set.mem_singleton _))

/-- Two prices suffice under context dependence. -/
theorem all_ones_context [DecidableEq W] (t : Finset W) :
    width (fun (_ _ : W) => True) (fun w x => if w = x then 0 else (1 : ℕ)) t = t.card := by
  apply maximal_iff.mpr
  intro w _
  refine ⟨w, trivial, fun v _ _ e => ?_⟩
  by_contra ne
  simp [ne] at e

/-- The extra row covers all the singleton rows on the full menu. -/
def star (w : Option W) (x : W) := w = none ∨ w = some x

theorem star_small [Fintype W] :
    Small (star (W := W)) (fun _ _ => (0 : ℕ)) univ 1 := by
  refine ⟨{none}, subset_univ _, card_singleton _ |>.le, ?_⟩
  exact fun _ _ _ _ => ⟨none, mem_singleton_self _, .inl rfl, le_rfl⟩

theorem star_submenu [Fintype W] :
    Fintype.card W ≤ freeWidth (star (W := W)) univ := by
  rw [free_iff]
  let e := (Fintype.equivFin W).symm
  refine ⟨fun i => some (e i), e, Option.some_injective W |>.comp e.injective,
    fun _ => mem_univ _, fun _ => .inr rfl, fun i j _ h => ?_⟩
  exact e.injective (Option.some.inj (h.resolve_left (by simp)))

/-- If the budget language omits the middle threshold, the cheaper row can
be lost even though the two extreme observations are unchanged. -/
theorem missing_threshold :
    let R := fun (_ : ℕ) (_ : Unit) => True
    let p : ℕ → Unit → ℕ := fixed id
    (∀ b : ℕ, b ≠ 1 → (Within R p {1,2} () b ↔ Within R p {2} () b)) ∧
      ¬ Covers R p {1,2} {2} := by
  dsimp only
  constructor
  · intro b h
    simp [Within, fixed]
    omega
  · intro h
    obtain ⟨v, hv, _, e⟩ := h 1 (by simp) () trivial
    simp [mem_singleton.mp hv, fixed] at e

end Mettapedia.Combinatorics.WitnessRigidity.Priced
