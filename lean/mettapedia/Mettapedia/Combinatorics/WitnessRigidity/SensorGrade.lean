import Mettapedia.Combinatorics.WitnessRigidity.ContingentArity
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-!
# Graded distinctions of finite groups

A finite set is compatible at all thresholds at least its birth value.
This is a filtration with rational grades in the unit interval. No
triangle inequality or separation of distinct points is imposed.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent
open Finset

structure Dissimilarity (I : Type*) where
  birth : Finset I → ℚ
  nonneg : ∀ t, 0 ≤ birth t
  bounded : ∀ t, birth t ≤ 1
  mono : Monotone birth
  small : ∀ t, t.card ≤ 1 → birth t = 0

namespace Dissimilarity
variable {I : Type*} {g h j : Dissimilarity I} {a d e : ℚ} {b : ℕ}

/-- A reading certifies membership in a compatible finite set. -/
def sensor (g : Dissimilarity I) (a : ℚ) (i : I) (t : Finset I) := i ∈ t ∧ g.birth t ≤ a

theorem total (g : Dissimilarity I) (ha : 0 ≤ a) (i : I) : ∃ t, g.sensor a i t :=
  ⟨{i},mem_singleton_self _,by rw [g.small _ (by simp)]; exact ha⟩

theorem compatible (g : Dissimilarity I) {t : Finset I} (ne : t.Nonempty) (a : ℚ) :
    together (g.sensor a) t ↔ g.birth t ≤ a := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨i,hi⟩ := ne
    exact (g.mono (show t ⊆ u from fun _ hx => (h _ hx).1)).trans (h _ hi).2
  · exact fun le => ⟨t,fun _ hi => ⟨hi,le⟩⟩

/-- A one-sided comparison up to a specified group size. -/
def Expands (g h : Dissimilarity I) (b : ℕ) (d : ℚ) :=
  ∀ t : Finset I, t.card ≤ b → h.birth t ≤ g.birth t + d

def Distorts (g h : Dissimilarity I) (b : ℕ) (d : ℚ) :=
  g.Expands h b d ∧ h.Expands g b d

theorem Expands.comp (f : g.Expands h b d) (k : h.Expands j b e) :
    g.Expands j b (d+e) := by
  intro t ht
  linarith [f _ ht,k _ ht]

theorem Distorts.comp (f : g.Distorts h b d) (k : h.Distorts j b e) :
    g.Distorts j b (d+e) :=
  ⟨f.1.comp k.1,add_comm e d ▸ k.2.comp f.2⟩

theorem distorts_iff : g.Distorts h b d ↔
    ∀ t : Finset I, t.card ≤ b → |h.birth t - g.birth t| ≤ d := by
  constructor
  · intro f t ht
    rw [abs_le]
    constructor <;> linarith [f.1 _ ht,f.2 _ ht]
  · intro f
    constructor <;> intro t ht <;> have := abs_le.mp (f t ht) <;> linarith

theorem expands_iff (hd : 0 ≤ d) :
    g.Expands h b d ↔ ∀ a : ℚ, 0 ≤ a → Refines (g.sensor a) (h.sensor (a+d)) b := by
  constructor
  · intro le a _ t ne bound ok
    apply (h.compatible ne _).mpr
    exact (le t bound).trans (add_le_add_left ((g.compatible ne a).mp ok) d)
  · intro refines t bound
    by_cases ne : t.Nonempty
    · exact (h.compatible ne _).mp (refines _ (g.nonneg t) t ne bound
        ((g.compatible ne _).mpr le_rfl))
    rw [not_nonempty_iff_eq_empty.mp ne,g.small _ (by simp),h.small _ (by simp),zero_add]
    exact hd

/-- A shift in the reading threshold characterizes transfer in all
visible-verification tasks. The error is charged once over the whole run. -/
theorem operational (A : Type) [Fintype A] [Nonempty A] (n : ℕ) (hd : 0 ≤ d) :
    g.Expands h (Fintype.card A ^ n) d ↔
      ∀ a : ℚ, 0 ≤ a → ∀ {X O W : Type} [Nonempty W] (M : System X A O W)
        (o : X → O), M.Visible o → ∀ (k : X → I) (p : Set X), System.uniform o p →
        M.observed k (h.sensor (a+d)) p n → M.observed k (g.sensor a) p n := by
  rw [expands_iff hd]
  exact forall_congr' fun a => forall_congr' fun ha =>
    (visible_iff A (g.total ha) (h.total (add_nonneg ha hd))).symm

end Dissimilarity
end Mettapedia.Combinatorics.WitnessRigidity.Contingent
