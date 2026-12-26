import Mettapedia.Combinatorics.WitnessRigidity.WitnessValuation
import Mettapedia.Combinatorics.WitnessRigidity.BudgetTransportHistory
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Quantale weakness and individual attainability

A pair has reward μ(u) * μ(v). Use the opposite order for price, so that
a replacement is allowed to give a larger reward. Quantale multiplication
on either side can depend on the continuation but is common across a menu.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Mettapedia.Algebra.QuantaleWeakness
open Finset
open scoped Classical
variable {U X Q : Type*} [Fintype U] [Monoid Q]

def reward (f : WeightFunction U Q) (w : U × U) := f.μ w.1 * f.μ w.2

def pairPrice (f : WeightFunction U Q) (w : U × U) (_ : X) :=
  OrderDual.toDual (reward f w)

noncomputable def eligible (R : U × U → X → Prop) (s : Finset (U × U)) (x : X) :=
  s.filter (fun w => R w x)

variable {f : WeightFunction U Q} {R : U × U → X → Prop} {s d : Finset (U × U)}
    {w : U × U} {x : X}

omit [Fintype U] in
theorem mem_eligible : w ∈ eligible R s x ↔ w ∈ s ∧ R w x := mem_filter

section Lattice
variable [CompleteLattice Q]

theorem reward_le (f : WeightFunction U Q) (h : w ∈ s) :
    reward f w ≤ weakness f s :=
  le_sSup ⟨w, h, rfl⟩

theorem weakness_le {q : Q} : weakness f s ≤ q ↔ ∀ w ∈ s, reward f w ≤ q :=
  ⟨fun h _ hw => (reward_le f hw).trans h,
   fun h => sSup_le fun _ ⟨w, hw, e⟩ => e ▸ h w hw⟩

theorem Covers.weakness_le (h : Covers R (pairPrice f) s d) (x : X) :
    weakness f (eligible R s x) ≤ weakness f (eligible R d x) := by
  apply Priced.weakness_le.mpr
  intro w hw
  obtain ⟨hw, e⟩ := mem_eligible.mp hw
  obtain ⟨v, hv, ok, le⟩ := h w hw x e
  exact (show reward f w ≤ reward f v from le).trans
    (reward_le f (mem_eligible.mpr ⟨hv, ok⟩))

theorem Covers.weakness_eq (h : Covers R (pairPrice f) s d) (hd : d ⊆ s) (x : X) :
    weakness f (eligible R s x) = weakness f (eligible R d x) :=
  le_antisymm (h.weakness_le x) ((Covers.of_subset hd).weakness_le x)

/-- Every quantale morphism respects the compressed aggregate. -/
theorem Covers.map_weakness {L : Type*} [Monoid L] [CompleteLattice L]
    (h : Covers R (pairPrice f) s d) (hd : d ⊆ s) (g : QuantaleHom Q L) (x : X) :
    weakness (WeightFunction.map g f) (eligible R s x) =
      weakness (WeightFunction.map g f) (eligible R d x) := by
  rw [← g.map_weakness, ← g.map_weakness, h.weakness_eq hd]

/-- The actual replacements remain available after changing quantales.
Here monotonicity of the morphism and its product law suffice. -/
theorem mapped_safe {L : Type*} [Monoid L] [CompleteLattice L]
    (f : WeightFunction U Q) (g : QuantaleHom Q L) :
    Safe R (pairPrice f) R (pairPrice (WeightFunction.map g f)) s := by
  rw [safe_iff]
  intro w _ x e
  refine ⟨x, e, fun v _ ok h => ⟨ok, ?_⟩⟩
  have le : reward f w ≤ reward f v := h
  have map (a : U × U) : reward (WeightFunction.map g f) a = g (reward f a) :=
    (g.map_mul' _ _).symm
  change reward (WeightFunction.map g f) w ≤ reward (WeightFunction.map g f) v
  rw [map, map]
  exact OrderHomClass.mono g.tosSupHom le

/-- Surrounding the event by a common left and right weight preserves
each individual replacement, even for a noncommutative quantale. -/
theorem surround [IsQuantale Q] (f : WeightFunction U Q) (l r : X → Q) :
    Safe R (pairPrice f) R
      (fun w x => OrderDual.toDual (l x * reward f w * r x)) s := by
  rw [safe_iff]
  intro w _ x e
  refine ⟨x, e, fun v _ ok h => ⟨ok, ?_⟩⟩
  have le : reward f w ≤ reward f v := h
  change l x * reward f w * r x ≤ l x * reward f v * r x
  exact mul_le_mul_left (mul_le_mul_right le _) _

end Lattice

/-- A nonempty finite set of rewards on a chain has an actual maximum.
Keeping nonemptiness separate is necessary if a reward can be bottom. -/
theorem chain_iff [CompleteLinearOrder Q] (hd : d ⊆ s) :
    Covers R (pairPrice f) s d ↔
      ∀ x, ((eligible R s x).Nonempty → (eligible R d x).Nonempty) ∧
        weakness f (eligible R s x) = weakness f (eligible R d x) := by
  constructor
  · intro h x
    refine ⟨?_, h.weakness_eq hd x⟩
    rintro ⟨w, hw⟩
    obtain ⟨hw, e⟩ := mem_eligible.mp hw
    obtain ⟨v, hv, ok, _⟩ := h w hw x e
    exact ⟨v, mem_eligible.mpr ⟨hv, ok⟩⟩
  · intro h w hw x e
    have mem : w ∈ eligible R s x := mem_eligible.mpr ⟨hw, e⟩
    obtain ⟨ne, eq⟩ := h x
    obtain ⟨v, hv, mx⟩ := exists_max_image _ (reward f) (ne ⟨w, mem⟩)
    obtain ⟨hv, ok⟩ := mem_eligible.mp hv
    exact ⟨v, hv, ok, (reward_le f mem).trans (eq.trans_le (weakness_le.mpr mx))⟩

section Sets
open scoped Pointwise

/-- Pointwise products of sets of naturals with a singleton unit. -/
def setWeights : WeightFunction (Fin 3) (Set ℕ) :=
  ⟨fun i => if i = 0 then {1,2} else if i = 1 then 1 else {2}⟩

/-- The two singleton rewards have the same join as the two singletons
together with their union. Neither singleton can replace the union. -/
theorem pooling :
    let a : Fin 3 × Fin 3 := (0,1)
    let d : Finset (Fin 3 × Fin 3) := {(1,1),(2,1)}
    weakness setWeights (insert a d) = weakness setWeights d ∧
      ¬ Covers (fun _ (_ : Unit) => True) (pairPrice setWeights) (insert a d) d := by
  intro a d
  have val (i : Fin 3) : reward setWeights (i,1) = setWeights.μ i := by
    change setWeights.μ i * setWeights.μ 1 = _
    rw [show setWeights.μ 1 = 1 from rfl, mul_one]
  constructor
  · refine le_antisymm (weakness_le.mpr ?_) (weakness_mono _ _ _ (subset_insert _ _))
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · have h1 := reward_le setWeights (show (1,1) ∈ d by simp [d])
      have h2 := reward_le setWeights (show (2,1) ∈ d by simp [d])
      rw [val] at h1 h2
      rw [val]
      change ({1,2} : Set ℕ) ⊆ _
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · exact h1 (show 1 ∈ ({1} : Set ℕ) by simp)
      · exact h2 hv
    · exact reward_le _ hw
  · intro h
    obtain ⟨v, hv, _, le⟩ := h a (mem_insert_self _ _) () trivial
    change reward setWeights (0,1) ⊆ reward setWeights v at le
    rw [val] at le
    simp only [d, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [val] at le
      have bad : 2 ∈ ({1} : Set ℕ) := le (show 2 ∈ ({1,2} : Set ℕ) by simp)
      simp at bad
    · rw [val] at le
      have bad : 1 ∈ ({2} : Set ℕ) := le (show 1 ∈ ({1,2} : Set ℕ) by simp)
      simp at bad

end Sets
end Mettapedia.Combinatorics.WitnessRigidity.Priced
