import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountLift

/-!
# One common input for an entire family of full-basis verifiers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {S : Pool X} {V : X × (I → Bool) → Bool}

variable {D : X → Bool}

theorem Floor.ambiguity (h : Floor S p D b) (hp : p.Prime) (x₀ : X)
    (hv : Full (ports S (raw I)) V t)
    (hV : ∀ x, D x = true ↔ (accepts V x).card = 0)
    (hm : 0 < m) (hm' : ∀ x, (accepts V x).card ≤ m) :
    b < charge (m*p) t + overhead p := by
  by_contra hn
  have hh : p^(Nat.log p m + 1) ≤ m*p := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hm.ne')
  have hc : charge (p^(Nat.log p m + 1)) t ≤ charge (m*p) t :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hh _)) _
  obtain ⟨x,_,_,hx⟩ := h.gates hp x₀ hv hV ((Nat.add_le_add_right hc _).trans (not_lt.mp hn))
  exact not_le_of_gt (Nat.lt_pow_succ_log_self hp.one_lt m) (hx.trans (hm' x))

structure Verifier (S : Pool X) where
  width : ℕ
  gate : X × (Fin width → Bool) → Bool
  cost : ℕ
  level : ℕ
  verified : Full (ports S (raw (Fin width))) gate cost

def Verifier.mass (A : Verifier S) (x : X) := (accepts A.gate x).card
def Verifier.fee (A : Verifier S) (p : ℕ) := charge (p^A.level) A.cost

theorem Verifier.reduce (A : Verifier S) (x₀ : X) (p : ℕ) :
    ∃ B : Probe S, B.level = A.level ∧ B.fee p ≤ A.fee p ∧
      ∀ x, (B.mass x = 0 ↔ A.mass x = 0) ∧ B.mass x ∣ A.mass x := by
  obtain ⟨R,hr,ht,he⟩ := trim x₀ A.verified
  refine ⟨⟨_,inferInstance,raw ↥R,_,_,A.level,ht⟩,rfl,
    charge_le (by rw [raw_width,Fintype.card_coe]; exact hr),?_⟩
  intro x
  change ((accepts (A.gate ∘ expand R) x).card = 0 ↔ (accepts A.gate x).card = 0) ∧
    (accepts (A.gate ∘ expand R) x).card ∣ (accepts A.gate x).card
  rw [factor R he]
  exact ⟨(mul_eq_zero.trans (or_iff_left (pow_ne_zero _ (by decide)))).symm,
    Nat.dvd_mul_right _ _⟩

theorem Floor.family {J : Type*} (h : Floor S p D b) (hp : p.Prime) (x₀ : X)
    (s : Finset J) (A : J → Verifier S)
    (hy : ∀ i ∈ s, ∀ x, D x = true → (A i).mass x = 0)
    (hc : (5 + ∑ i ∈ s, (A i).fee p) + overhead p ≤ b) :
    ∃ x, D x = false ∧ ∀ i ∈ s, p^(A i).level ∣ (A i).mass x := by
  choose B he hf hd using fun i => (A i).reduce x₀ p
  have ht : ∀ i ∈ s, ∀ x, D x = true → p^(B i).level ∣ (B i).mass x :=
    fun i hi x hx => by rw [(hd i x).1.mpr (hy i hi x hx)]; exact dvd_zero _
  have hh := Nat.add_le_add_right (Nat.add_le_add_left (sum_le_sum (s := s)
    (fun i _ => hf i)) 5) (overhead p)
  obtain ⟨x,hx,hb⟩ := h.common_input hp s B ht (hh.trans hc)
  refine ⟨x,hx,fun i hi => ?_⟩
  rw [← he i]
  exact dvd_trans (hb i hi) (hd i x).2

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
