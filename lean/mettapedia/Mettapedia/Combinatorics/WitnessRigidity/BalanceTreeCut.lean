import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeAdaptive

/-!
# A small side of a cut for every essential comparison
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable {A J D : Type*} [Fintype A] [Fintype J] [Fintype D]
variable {p q : J → A} {c : A → D} {e : J} {s : Finset A} {x : A} {n : ℕ}

def gradient (p q : J → A) : (A → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun f e := f (p e) - f (q e)
  map_add' f g := by ext; simp; ring
  map_smul' t f := by ext; simp; ring

def cell (c : A → D) (x : A) := univ.filter (fun y => c y = c x)

def Internal (p q : J → A) (c : A → D) := ∀ j, c (p j) = c (q j)

def Connects (p q : J → A) (c : A → D) :=
  ∀ f : A → ℝ, (∀ j, f (p j) = f (q j)) → ∀ x y, c x = c y → f x = f y

structure Cut (p q : J → A) (c : A → D) (e : J) (s : Finset A) : Prop where
  inside : s ⊆ cell c (p e)
  small : 2 * s.card ≤ (cell c (p e)).card
  separates : ¬ (p e ∈ s ↔ q e ∈ s)
  agrees : ∀ j, j ≠ e → (p j ∈ s ↔ q j ∈ s)

omit [Fintype D] [Fintype J] in
theorem Cut.pos (h : Cut p q c e s) : 0 < s.card := by
  by_contra! hh
  have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
  exact h.separates (by simp [he])

omit [Fintype D] [Fintype J] in
theorem small_cut (hi : Internal p q c)
    (hs : Function.Surjective (gradient p q)) (e : J) :
    ∃ s, Cut p q c e s := by
  obtain ⟨f,hf⟩ := hs (fun j => if j = e then 1 else 0)
  have he (j : J) : f (p j) - f (q j) = if j = e then 1 else 0 := congrFun hf j
  let a := cell c (p e)
  let t := a.filter (fun x => f x = f (p e))
  have ht : t ⊆ a := filter_subset _ _
  have hn := he e
  rw [ite_eq_left rfl] at hn
  by_cases hh : 2 * t.card ≤ a.card
  · refine ⟨t,ht,hh,?_,?_⟩
    · simp [t,a,cell,← hi e,show f (q e) ≠ f (p e) by linarith]
    intro j hj
    have hu : f (p j) = f (q j) := sub_eq_zero.mp (by simpa [hj] using he j)
    simp [t,a,cell,hi j,hu]
  · refine ⟨a \ t,sdiff_subset,?_,?_,?_⟩
    · rw [card_sdiff_of_subset ht]
      change _ ≤ a.card
      omega
    · simp [t,a,cell,← hi e,show f (q e) ≠ f (p e) by linarith]
    intro j hj
    have hu : f (p j) = f (q j) := sub_eq_zero.mp (by simpa [hj] using he j)
    simp [t,a,cell,hi j,hu]

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
