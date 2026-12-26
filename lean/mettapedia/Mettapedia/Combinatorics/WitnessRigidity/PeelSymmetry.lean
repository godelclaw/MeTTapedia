import Mettapedia.Combinatorics.WitnessRigidity.PricedPeeling

/-!
# Reducing a peeling certificate by symmetries

Every nonempty menu which peels has an exposed edge. A pair of
relabellings preserving and reflecting incidence transports the edge
and preserves any upper bound on the number of rounds required.
An injection of rows suffices. Extra columns can speed up peeling.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PeelTable
open Priced Finset

variable {W X : Type*} {R : W → X → Prop} {s : Finset W} {k : ℕ}

def UniqueAt (R : W → X → Prop) (s : Finset W) (w : W) (x : X) :=
  w ∈ s ∧ R w x ∧ ∀ a ∈ s, R a x → a = w

theorem has_edge (ne : s.Nonempty) (empty : peel R k s = ∅) :
    ∃ w x, UniqueAt R s w x := by
  by_contra hn
  have stop : Stopping R s := by
    refine Subset.antisymm step_subset ?_
    intro w hw
    exact mem_step.mpr ⟨hw, fun ⟨x, hit, priv⟩ => hn ⟨w, x, hw, hit, priv⟩⟩
  exact ne.ne_empty ((stop.fixed k).symm.trans empty)

structure Relabel (R : W → X → Prop) (f : W → W) (g : X → X) : Prop where
  inj : Function.Injective f
  respect : ∀ i j, R i j ↔ R (f i) (g j)

namespace Relabel
variable [DecidableEq W] {f : W → W} {g : X → X}

theorem unique (e : Relabel R f g) {w : W} {x : X} (h : UniqueAt R s w x) :
    UniqueAt R (s.image f) (f w) (g x) := by
  refine ⟨mem_image_of_mem f h.1, (e.respect w x).mp h.2.1, ?_⟩
  intro b hb hit
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  exact congrArg f (h.2.2 _ ha ((e.respect _ _).mpr hit))

theorem step_image (e : Relabel R f g) (s : Finset W) :
    step R (s.image f) ⊆ (step R s).image f := by
  intro b hb
  obtain ⟨mem, hn⟩ := mem_step.mp hb
  obtain ⟨a, ha, rfl⟩ := mem_image.mp mem
  apply mem_image_of_mem
  refine mem_step.mpr ⟨ha, ?_⟩
  rintro ⟨x, hx⟩
  exact hn ⟨_, (e.unique (show UniqueAt R s a x from ⟨ha, hx⟩)).2⟩

theorem empty_image (e : Relabel R f g) (empty : peel R k s = ∅) :
    peel R k (s.image f) = ∅ := by
  induction k generalizing s with
  | zero =>
    change s = ∅ at empty
    subst s
    simp [peel]
  | succ k ih =>
    rw [peel] at empty ⊢
    exact subset_empty.mp ((peel_mono (e.step_image s)).trans (ih empty).le)

theorem descend {d : X → ℕ} {a : X} {J : Type*} {row : J → W → W} {col : J → X → X}
    (acts : ∀ j, Relabel R (row j) (col j))
    (decrease : ∀ x, x ≠ a → ∃ j, d (col j x) < d x)
    {w : W} {x : X} (h : UniqueAt R s w x) (empty : peel R k s = ∅) :
    ∃ t : Finset W, t.card = s.card ∧ peel R k t = ∅ ∧ ∃ v, UniqueAt R t v a := by
  induction x using WellFounded.induction (measure d).wf generalizing w s with
  | h x ih =>
    by_cases e : x = a
    · exact ⟨s, rfl, empty, w, e ▸ h⟩
    obtain ⟨j, hj⟩ := decrease x e
    obtain ⟨t, ht, p⟩ := ih _ hj ((acts j).unique h) ((acts j).empty_image empty)
    exact ⟨t, ht.trans (card_image_of_injective _ (acts j).inj), p⟩

end Relabel
end Mettapedia.Combinatorics.WitnessRigidity.PeelTable
