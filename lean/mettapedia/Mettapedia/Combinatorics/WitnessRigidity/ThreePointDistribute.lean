import Mettapedia.Combinatorics.WitnessRigidity.ThreePointUnique

/-!
# Separating observations on a distributive lattice
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

def Distributes (X : Type*) [Lattice X] :=
  ∀ x y z : X, x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z)

def Distinguishes (X : Type*) [Lattice X] :=
  ∀ x y : X, ¬ x ≤ y → ∃ A : X → Prop, (∀ a b, a ≤ b → A a → A b) ∧
    A x ∧ ¬ A y ∧ Modular (bit A)

theorem distributes (Y : Type*) [DistribLattice Y] : Distributes Y :=
  fun x y z => (inf_sup_left x y z).le

theorem upper_modular {a : X} (h : ∀ x y, a ≤ x ⊔ y → a ≤ x ∨ a ≤ y) :
    Modular (bit fun x => a ≤ x) := by
  intro x y
  have he : a ≤ x ⊔ y ↔ a ≤ x ∨ a ≤ y :=
    ⟨h x y,fun hh => hh.elim (fun h => h.trans le_sup_left) (fun h => h.trans le_sup_right)⟩
  by_cases hx : a ≤ x <;> by_cases hy : a ≤ y <;> simp [bit,he,hx,hy]

variable [Fintype X] {p q : X → ℝ}

/-- Include the minimum, when it exists, for the mass observation. -/
def Prime (z : X) := ∀ a b, z ≤ a ⊔ b → z ≤ a ∨ z ≤ b

theorem Distributes.separates (hd : Distributes X) (x y : X) (hn : ¬ x ≤ y) :
    ∃ z, Prime z ∧ z ≤ x ∧ ¬ z ≤ y := by
  let s := univ.filter fun z => z ≤ x ∧ ¬z ≤ y
  have hs : s.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,le_rfl,hn⟩⟩
  obtain ⟨z,hz,hmin⟩ := exists_minimal hs
  obtain ⟨hx,hy⟩ := (mem_filter.mp hz).2
  refine ⟨z,?_,hx,hy⟩
  intro a b hab
  by_contra! h
  have he (k) (hk : ¬z ≤ k) : z ⊓ k ≤ y := by
    by_contra hn
    exact hk ((hmin (mem_filter.mpr ⟨mem_univ _,inf_le_left.trans hx,hn⟩)
      inf_le_left).trans inf_le_right)
  have hh := hd z a b
  rw [inf_eq_left.mpr hab] at hh
  exact hy (hh.trans (sup_le (he a h.1) (he b h.2)))

theorem Distributes.distinguishes (hd : Distributes X) : Distinguishes X := by
  intro x y hn
  obtain ⟨z,hz,hx,hy⟩ := hd.separates x y hn
  exact ⟨(z ≤ ·),fun _ _ h h' => h'.trans h,hx,hy,upper_modular hz⟩

theorem Distinguishes.unique (hd : Distinguishes X)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hs : Sorted p) (ht : Sorted q) (h : Same p q) : p = q := by
  apply recovered hp hq hs ht _ (h _ (fun _ _ => rfl)).symm
  intro x y hn
  obtain ⟨A,ha,hx,hy,he⟩ := hd _ _ hn
  exact ⟨A,ha,hx,hy,(h _ he).symm⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
