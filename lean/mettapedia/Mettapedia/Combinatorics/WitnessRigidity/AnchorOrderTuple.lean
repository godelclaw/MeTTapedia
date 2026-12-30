import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderLoss
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPenalty

/-!
# A tensor counting bound using columns with few exceptions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {G : X → X → Prop} {t : ℕ}

variable [Fintype X] [Nonempty X]

theorem partial_columns (D : Finset (Fin t → X)) (hd : D.card ≤ a) (ha : 0 < a)
    (n : ℕ) :
    ∃ B : Finset (Fin n → Fin t → X), B.card ≤ (2 * Fintype.card X * a)^n ∧
      ∀ (z : Fin n → Fin t → X) (s : Finset (Fin n)), t*s.card ≤ n →
        (∀ i ∉ s, z i ∈ D) → z ∈ B := by
  let L := (univ : Finset (Fin n)).powerset.filter (fun s => t*s.card ≤ n)
  let col (s : Finset (Fin n)) (i) := if i ∈ s then (univ : Finset (Fin t → X)) else D
  let P (s : Finset (Fin n)) := Fintype.piFinset (col s)
  have he (s) (hs : s ∈ L) : (P s).card ≤ Fintype.card X ^ n * a^n := by
    have hc (i) : (col s i).card = if i ∈ s then Fintype.card X ^ t else D.card := by
      by_cases hi : i ∈ s <;> simp [col,hi]
    unfold P
    rw [Fintype.card_piFinset]
    simp_rw [hc]
    rw [prod_ite,prod_const,prod_const,
      show univ.filter (fun i => i ∈ s) = s from by ext; simp,← pow_mul]
    apply Nat.mul_le_mul (Nat.pow_le_pow_right Fintype.card_pos (mem_filter.mp hs).2)
    apply (Nat.pow_le_pow_left hd _).trans
    apply Nat.pow_le_pow_right ha
    simpa using card_le_univ (univ.filter fun i => i ∉ s)
  refine ⟨L.biUnion P,?_,?_⟩
  · have hL : L.card ≤ 2^n := by
      simpa [L] using card_le_card (filter_subset (fun s : Finset (Fin n) => t*s.card ≤ n)
        (univ : Finset (Fin n)).powerset)
    apply (card_biUnion_le.trans (sum_le_sum he)).trans
    rw [sum_const,smul_eq_mul,mul_pow,mul_pow,mul_assoc]
    exact Nat.mul_le_mul_right _ hL
  intro z s hs hz
  refine mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs⟩,
    Fintype.mem_piFinset.mpr fun i => ?_⟩
  by_cases hi : i ∈ s
  · simp [col,hi]
  simpa [col,hi] using hz i hi

theorem Penalty.bound (h : Penalty c G t) (ht : 0 < t) (hc : Normal c)
    {D : Finset (Fin t → X)} (hd : D.card ≤ a) (ha : 0 < a)
    (hh : ∀ v : Fin t → X, (∀ i j, G (v i) (v j)) → v ∈ D) (n : ℕ) :
    alpha (full X) c n ^ t ≤ (2 * Fintype.card X * a)^n := by
  obtain ⟨S,hs,es⟩ := maximal (full X) c n
  obtain ⟨B,hb,hl⟩ := partial_columns D hd ha n
  let f (z : Fin t → ↥S) (i : Fin n) (j : Fin t) := (z j).val i
  have hi : Function.Injective f := by
    intro x y he
    exact funext fun j => Subtype.ext (funext fun i => congrFun (congrFun he i) j)
  have he : univ.image f ⊆ B := by
    apply image_subset_iff.mpr
    intro z _
    let x := fun j => (z j).val
    apply hl _ (exceptions G x) (h.tuple ht hc hs fun i => (z i).property)
    exact fun i hi => hh _ (compatible hi)
  have hy := (card_le_card he).trans hb
  rw [card_image_of_injective _ hi] at hy
  simpa [es] using hy

theorem Penalty.capacity (h : Penalty c G t) (ht : 0 < t) (hc : Normal c)
    {D : Finset (Fin t → X)} (hd : D.card ≤ a) (ha : 0 < a)
    (hh : ∀ v : Fin t → X, (∀ i j, G (v i) (v j)) → v ∈ D)
    {s : ℝ} (hs : Envelope (alpha (full X) c) s) :
    s^t ≤ 2 * Fintype.card X * (a:ℝ) := by
  let u := alpha (full X) c
  have he : Tendsto (root (fun i => u i ^ t)) atTop (𝓝 (s^t)) := by
    refine (hs.2.2.pow t).congr fun i => ?_
    dsimp only [root,u]
    rw [Nat.cast_pow,← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_natCast_mul (by positivity),mul_comm]
  exact root_upper he (by positivity) (fun n _ => by exact_mod_cast h.bound ht hc hd ha hh n)
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
