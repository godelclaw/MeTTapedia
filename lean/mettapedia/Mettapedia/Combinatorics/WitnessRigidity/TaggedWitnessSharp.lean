import Mettapedia.Combinatorics.WitnessRigidity.TaggedWitnessAntichain

/-!
# Optimal uniform factor for restricting supports to disjoint groups
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
open Finset Priced
open scoped Classical

variable {P : Type*} [Preorder P] [Nonempty P] {n m r s : ℕ}

/-- The factor is r/s, tested even on finite discrete row and column types. -/
def Factor (P : Type*) [Preorder P] (r s : ℕ) :=
  ∀ {W X I : Type} [Fintype W] [Fintype X] [Fintype I] (R : W → X → Prop)
    (tag : X → I) (pin : I → W → W), Pins R univ tag pin →
      (∑ i, best P (slice R tag i) univ) * s ≤ best P R univ * r

def stars : Fin n ⊕ Fin m → Fin m → Prop
  | .inl _, _ => True
  | .inr i, j => j = i

theorem stars_pins : Pins (stars (n := n) (m := m)) univ id (fun i _ => .inr i) := by
  refine ⟨fun _ _ _ => mem_univ _,?_⟩
  rintro i (j|j) _ ⟨x,hx⟩ y
  · simp [stars,slice]
  have eq : i = j := hx.1.symm.trans hx.2
  simp [stars,slice,eq]

theorem stars_lower {q : Fin n → P} (apart : Apart q) (i : Fin m) :
    n ≤ best P (slice (stars (n := n)) id i) univ := by
  have h : Pattern (slice stars id i) (univ : Finset (Fin n ⊕ Fin m)) Sum.inl
      (fun _ => i) (fun a b => q a ≤ q b) :=
    ⟨Sum.inl_injective,fun _ => mem_univ _,fun _ => ⟨rfl,trivial⟩,fun a b le _ => apart a b le⟩
  simpa only [Fintype.card_fin] using best_iff.mpr (h.realize (c := q))

theorem Factor.necessary (h : Factor P r s) {q : Fin n → P} (apart : Apart q) :
    n * s ≤ r := by
  let k := n * r + 1
  let R := stars (n := n) (m := k)
  have lower : k * n ≤ ∑ i : Fin k, best P (slice R id i) univ := by
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => stars_lower apart (m := k) i)
  have upper : best P R univ ≤ n + k := by
    obtain ⟨p,hp⟩ := achieved P R univ
    rw [← hp]
    exact width_le_iff.mpr fun t _ _ => by
      simpa only [Fintype.card_sum,Fintype.card_fin] using card_le_univ t
  have le := (Nat.mul_le_mul_right s lower).trans
    ((h R id _ stars_pins).trans (Nat.mul_le_mul_right r upper))
  by_contra! lt
  have le' := Nat.mul_le_mul_left k (Nat.succ_le_of_lt lt)
  rw [mul_assoc] at le
  have bad := le'.trans le
  rw [Nat.mul_succ,add_mul n k r] at bad
  omega

theorem factor_iff (hs : 0 < s) : Factor P r s ↔ AntichainBound P (r/s) := by
  refine ⟨fun h _ _ apart => (Nat.le_div_iff_mul_le hs).mpr (h.necessary apart),?_⟩
  intro bound W X I _ _ _ R tag pin h
  refine (Nat.mul_le_mul_right s (h.optimized bound)).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self r s)

theorem additive_iff : Factor P 1 1 ↔ ∀ p q : P, p ≤ q ∨ q ≤ p := by
  rw [factor_iff (by decide),Nat.div_one]
  refine ⟨fun h p q => ?_,total⟩
  by_contra! ne
  have two := h 2 (fun i => if i = 0 then p else q) (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ne.1,ne.2])
  omega

end Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
