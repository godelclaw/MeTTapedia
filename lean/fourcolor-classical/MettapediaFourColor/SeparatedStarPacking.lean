import MettapediaFourColor.SphericalSixStarSupply
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Max

/-!
# Quantitative separated packing of complete six-stars

The closed balls are defined by actual graph walks. Maximum degree six
gives the conservative uniform bound `7^r` for radius `r`. A maximal
separated subset of any candidate set covers that set by radius-r balls.
Euler's defect budget then gives a linear supply of separated six-stars.
No planar growth estimate, local reduction or colouring is assumed here.
-/

namespace FourColor.SeparatedStarPacking

open SimpleGraph
open Mettapedia.GraphTheory.FourColor

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

def ball : V → ℕ → Finset V
  | x, 0 => {x}
  | x, r + 1 => insert x ((G.neighborFinset x).biUnion fun y => ball y r)

theorem self_mem_ball (x : V) (r : ℕ) : x ∈ ball G x r := by
  cases r <;> simp only [ball, Finset.mem_singleton, Finset.mem_insert_self]

theorem mem_ball_iff (x y : V) (r : ℕ) :
    y ∈ ball G x r ↔ ∃ walk : G.Walk x y, walk.length ≤ r := by
  induction r generalizing x y with
  | zero =>
    constructor
    · intro member
      have same : y = x := Finset.mem_singleton.mp member
      subst y
      exact ⟨.nil, Nat.le_refl 0⟩
    · rintro ⟨walk, bound⟩
      cases walk with
      | nil => exact Finset.mem_singleton.mpr rfl
      | cons edge tail => simp only [Walk.length_cons] at bound; omega
  | succ r ih =>
    constructor
    · intro member
      rcases Finset.mem_insert.mp member with same | member
      · subst y; exact ⟨.nil, by simp⟩
      · obtain ⟨z, neighbor, member⟩ := Finset.mem_biUnion.mp member
        obtain ⟨walk, bound⟩ := (ih z y).mp member
        exact ⟨.cons ((G.mem_neighborFinset _ _).mp neighbor) walk, by
          simpa only [Walk.length_cons] using Nat.add_le_add_right bound 1⟩
    · rintro ⟨walk, bound⟩
      cases walk with
      | nil => exact Finset.mem_insert_self _ _
      | @cons x z y edge tail =>
        apply Finset.mem_insert_of_mem
        exact Finset.mem_biUnion.mpr ⟨z, (G.mem_neighborFinset _ _).mpr edge,
          (ih z y).mpr ⟨tail, by
            simpa only [Walk.length_cons, Nat.add_le_add_iff_right] using bound⟩⟩

theorem mem_ball_symm (x y : V) (r : ℕ) : y ∈ ball G x r ↔ x ∈ ball G y r := by
  rw [mem_ball_iff, mem_ball_iff]
  constructor <;> rintro ⟨walk, bound⟩ <;>
    exact ⟨walk.reverse, by simpa only [Walk.length_reverse] using bound⟩

theorem mem_ball_add {x y z : V} {r s : ℕ}
    (first : y ∈ ball G x r) (last : z ∈ ball G y s) : z ∈ ball G x (r + s) := by
  obtain ⟨a, ha⟩ := (mem_ball_iff G x y r).mp first
  obtain ⟨b, hb⟩ := (mem_ball_iff G y z s).mp last
  exact (mem_ball_iff G x z (r + s)).mpr
    ⟨a.append b, by simpa only [Walk.length_append] using Nat.add_le_add ha hb⟩

theorem ball_mono (x : V) {r s : ℕ} (le : r ≤ s) : ball G x r ⊆ ball G x s := by
  intro y member
  obtain ⟨walk, bound⟩ := (mem_ball_iff G x y r).mp member
  exact (mem_ball_iff G x y s).mpr ⟨walk, bound.trans le⟩

/-- Distance at least six separates the closed radius-two supports. -/
theorem two_balls_disjoint {x y : V} (apart : y ∉ ball G x 5) :
    Disjoint (ball G x 2) (ball G y 2) := by
  apply Finset.disjoint_left.mpr
  intro z first second
  have near := mem_ball_add G first ((mem_ball_symm G y z 2).mp second)
  exact apart (ball_mono G x (show 2 + 2 ≤ 5 by omega) near)

/-- The same separation also prevents an edge between contracted
radius-two clusters, as needed by the retained-carrier argument. -/
theorem two_balls_no_edge {x y a b : V} (apart : y ∉ ball G x 5)
    (first : a ∈ ball G x 2) (last : b ∈ ball G y 2) : ¬ G.Adj a b := by
  intro edge
  have one : b ∈ ball G a 1 := (mem_ball_iff G a b 1).mpr ⟨.cons edge .nil, by simp⟩
  have tail := mem_ball_add G one ((mem_ball_symm G y b 2).mp last)
  exact apart (mem_ball_add G first tail)

theorem card_ball (maximum : ∀ x, G.degree x ≤ 6) (x : V) (r : ℕ) :
    (ball G x r).card ≤ 7 ^ r := by
  induction r generalizing x with
  | zero => simp [ball]
  | succ r ih =>
    calc
      (ball G x (r + 1)).card ≤
          ((G.neighborFinset x).biUnion fun y => ball G y r).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ (∑ y ∈ G.neighborFinset x, (ball G y r).card) + 1 :=
        Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (G.neighborFinset x).card * 7 ^ r + 1 := by
        apply Nat.add_le_add_right
        simpa only [Finset.sum_const, smul_eq_mul] using
          (Finset.sum_le_sum (s := G.neighborFinset x) (fun y _ => ih y))
      _ ≤ 6 * 7 ^ r + 1 := by
        rw [G.card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (maximum x)) 1
      _ ≤ 7 ^ (r + 1) := by
        have positive : 1 ≤ 7 ^ r := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ]
        omega

def Separated (r : ℕ) (selected : Finset V) : Prop :=
  ∀ x ∈ selected, ∀ y ∈ selected, x ≠ y → y ∉ ball G x r

/-- A finite maximal separated subset covers all candidates by actual
bounded-length graph walks. Batch size has no fixed upper parameter. -/
theorem exists_packing (candidates : Finset V) (r : ℕ) :
    ∃ selected : Finset V, selected ⊆ candidates ∧ Separated G r selected ∧
      candidates ⊆ selected.biUnion (fun x => ball G x r) := by
  classical
  let choices := candidates.powerset.filter (Separated G r)
  have empty : (∅ : Finset V) ∈ choices := by simp [choices, Separated]
  obtain ⟨selected, member, maximal⟩ := choices.exists_max_image Finset.card ⟨∅, empty⟩
  have contained : selected ⊆ candidates := Finset.mem_powerset.mp (Finset.mem_filter.mp member).1
  have apart : Separated G r selected := (Finset.mem_filter.mp member).2
  refine ⟨selected, contained, apart, ?_⟩
  intro x hx
  by_contra missing
  have far : ∀ y ∈ selected, x ∉ ball G y r := by
    intro y hy near
    exact missing (Finset.mem_biUnion.mpr ⟨y, hy, near⟩)
  have fresh : x ∉ selected := fun old => far x old (self_mem_ball G x r)
  have extended : Separated G r (insert x selected) := by
    intro a member_a b member_b different
    rcases Finset.mem_insert.mp member_a with ax | old_a
    · subst a
      rcases Finset.mem_insert.mp member_b with bx | old_b
      · subst b
        exact (different rfl).elim
      · exact fun near => far b old_b ((mem_ball_symm G x b r).mp near)
    · rcases Finset.mem_insert.mp member_b with bx | old_b
      · subst b
        exact far a old_a
      · exact apart a old_a b old_b different
  have extension_member : insert x selected ∈ choices :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx contained), extended⟩
  have bound := maximal (insert x selected) extension_member
  rw [Finset.card_insert_of_notMem fresh] at bound
  omega

theorem packing_bound (maximum : ∀ x, G.degree x ≤ 6)
    (candidates selected : Finset V) (r : ℕ)
    (covered : candidates ⊆ selected.biUnion (fun x => ball G x r)) :
    candidates.card ≤ 7 ^ r * selected.card := by
  calc
    candidates.card ≤ (selected.biUnion (fun x => ball G x r)).card := Finset.card_le_card covered
    _ ≤ ∑ x ∈ selected, (ball G x r).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ selected, 7 ^ r := Finset.sum_le_sum (fun x _ => card_ball G maximum x r)
    _ = _ := by simp [Nat.mul_comm]

variable [Fintype V] [DecidableRel G.Adj]

def centres : Finset V := Finset.univ.filter
  (fun v => G.degree v = 6 ∧ ∀ w, G.Adj v w → G.degree w = 6)

omit [DecidableEq V] in
theorem centre_budget :
    Fintype.card V ≤ (centres G).card + ∑ v ∈ SixStarCounting.defects G, (G.degree v + 1) := by
  classical
  have cover : (Finset.univ : Finset V) ⊆ centres G ∪
      (SixStarCounting.defects G).biUnion (fun v => insert v (G.neighborFinset v)) := by
    intro x _
    by_cases good : G.degree x = 6 ∧ ∀ w, G.Adj x w → G.degree w = 6
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, good⟩)
    · apply Finset.mem_union_right
      by_cases bad : G.degree x ≠ 6
      · exact Finset.mem_biUnion.mpr ⟨x, by simp [SixStarCounting.defects, bad], by simp⟩
      · obtain ⟨y, edge, bad⟩ : ∃ y, G.Adj x y ∧ G.degree y ≠ 6 := by
          by_contra! no
          exact good ⟨not_ne_iff.mp bad, no⟩
        exact Finset.mem_biUnion.mpr ⟨y, by simp [SixStarCounting.defects, bad],
          Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr edge.symm)⟩
  calc
    Fintype.card V = (Finset.univ : Finset V).card := by simp
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ (centres G).card +
        ((SixStarCounting.defects G).biUnion fun v => insert v (G.neighborFinset v)).card :=
      Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left Finset.card_biUnion_le _
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree]

theorem supplied_packing (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6) :
    ∃ selected : Finset V, selected ⊆ centres G ∧ Separated G 5 selected ∧
      Fintype.card V - 72 ≤ 16807 * selected.card := by
  obtain ⟨selected, contained, apart, covered⟩ := exists_packing G (centres G) 5
  refine ⟨selected, contained, apart, ?_⟩
  have bound := packing_bound G (fun x => (degrees x).elim (by omega) (by omega))
    (centres G) selected 5 covered
  have budget := centre_budget G
  rw [SixStarCounting.budget_of_five_six G degrees,
    SphericalSixStarSupply.defects_twelve G rotation sphere degrees] at budget
  norm_num at budget bound
  omega

end
end FourColor.SeparatedStarPacking
