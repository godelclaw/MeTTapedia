import Mettapedia.Combinatorics.WitnessRigidity.DynamicCoverNetwork
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# A linear-size family with crossings at every balanced cut

Give each of 6m roots 48 labelled outgoing arcs. All endpoints are
independent. The union bound below shows there is an assignment with
an arc from A to B for every pair of m-element sets. We subdivide the
arcs, so repetitions and loops in this list cause no difficulty.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
open Finset
open scoped Classical

variable {D R B : Type*}

theorem prod_members [Fintype D] [DecidableEq D] (s : Finset D) (n : ℕ) :
    (∏ i : D, if i ∈ s then n else 1) = n^s.card := by
  rw [← prod_filter]
  simp

/-- Count maps that avoid a set of values on specified coordinates.
Cross multiplication also handles an empty target type. -/
theorem avoidance [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (s : Finset D) (t : Finset R) :
    Fintype.card R ^ s.card * hits (fun f : D → R => ∀ i ∈ s, f i ∉ t) =
      Fintype.card (D → R) * (Fintype.card R - t.card) ^ s.card := by
  have eq : hits (fun f : D → R => ∀ i ∈ s, f i ∉ t) =
      (Fintype.piFinset (fun i => if i ∈ s then tᶜ else univ)).card := by
    apply congrArg Finset.card
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact forall_congr' fun i => by by_cases h : i ∈ s <;> simp [h]
  rw [eq, Fintype.card_piFinset, ← prod_members, ← prod_members s (Fintype.card R - t.card)]
  have c : Fintype.card (D → R) = ∏ _i : D, Fintype.card R := by
    simp
  rw [c, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by by_cases h : i ∈ s <;> simp [h, Finset.card_compl]

namespace Network

def Connects (G : Network R B) (m : ℕ) :=
  ∀ s t : Finset R, s.card = m → t.card = m → ∃ b, G.src b ∈ s ∧ G.dst b ∈ t

variable {m : ℕ}
abbrev Roots (m : ℕ) := Fin (6*m)
abbrev Bridges (m : ℕ) := Roots m × Fin 48
abbrev Ends (m : ℕ) := Bridges m → Roots m

def draw (f : Ends m) : Network (Roots m) (Bridges m) := ⟨Prod.fst, f⟩

def Miss (pair : Finset (Roots m) × Finset (Roots m)) (f : Ends m) :=
  pair.1.card = m ∧ pair.2.card = m ∧ ∀ b : Bridges m, b.1 ∈ pair.1 → f b ∉ pair.2

theorem miss_bound (hm : 0 < m) (p : Finset (Roots m) × Finset (Roots m)) :
    6^(48*m) * hits (Miss p) ≤ Fintype.card (Ends m) * 5^(48*m) := by
  by_cases size : p.1.card = m ∧ p.2.card = m
  · have eq : Miss p = fun f : Ends m => ∀ i ∈ p.1 ×ˢ (univ : Finset (Fin 48)), f i ∉ p.2 := by
      funext f
      simp [Miss, size.1, size.2, Prod.forall]
    have h := avoidance (p.1 ×ˢ (univ : Finset (Fin 48))) p.2
    rw [card_product, card_univ, Fintype.card_fin 48, size.1, Nat.mul_comm m,
      size.2, Fintype.card_fin,
      show 6*m - m = 5*m by omega, mul_pow, mul_pow] at h
    rw [eq]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hm (n := 48*m))
    rw [Nat.mul_left_comm, ← Nat.mul_assoc, h]
    exact le_of_eq (by rw [Nat.mul_left_comm (m ^ (48*m)), Nat.mul_comm (m ^ (48*m))])
  · have e : hits (Miss p) = 0 := by
      rcases not_and_or.mp size with e | e <;> simp [hits, Miss, e]
    rw [e, mul_zero]
    exact Nat.zero_le _

theorem sparse (hm : 0 < m) : ∃ f : Ends m, (draw f).Connects m := by
  let _ : Nonempty (Roots m) := ⟨⟨0, by omega⟩⟩
  by_contra no
  have cover : ∀ f : Ends m, ∃ p ∈ univ, Miss p f := by
    intro f
    have e : ¬ (draw f).Connects m := fun yes => no ⟨f, yes⟩
    unfold Connects at e
    push Not at e
    obtain ⟨s, t, hs, ht, fail⟩ := e
    exact ⟨(s,t), mem_univ _, hs, ht, fail⟩
  have h := total_bound univ Miss cover (fun p _ => miss_bound hm p)
  rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin] at h
  have lt := Nat.pow_lt_pow_left (show 2^6 * 2^6 * 5^48 < 6^48 by decide) hm.ne'
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at lt
  exact lt.not_ge h

end Network
end Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
