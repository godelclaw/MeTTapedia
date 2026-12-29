import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingRoutes

/-!
# Exact fractional and integral supplier reuse by increasing tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q k : ℕ}

def mass (f : X → Y) (Q : Y → Prop) := (univ.filter (fun x => Q (f x))).card

def Factor (d : X → Y) (s : Z → Y) (p q : ℕ) :=
  ∀ Q : Y → Prop, Monotone Q → mass d Q * q ≤ mass s Q * p

def ExactFactor (d : X → Y) (s : Z → Y) (p q : ℕ) :=
  0 < q ∧ Factor d s p q ∧
    ∃ Q : Y → Prop, Monotone Q ∧ 0 < mass s Q ∧ mass d Q * q = mass s Q * p

omit [Preorder Y] in
theorem mass_sum (d : X → Y) (Q : Y → Prop) :
    mass d Q = ∑ x, if Q (d x) then 1 else 0 := by
  simp only [mass,card_filter]

theorem factor_one :
    Routes d s (fun _ => k) ↔ Factor d s k 1 := by
  rw [routes_iff]
  constructor
  · intro h Q hm
    let u := univ.filter (fun x => Q (d x))
    have ht : access d s u ⊆ univ.filter (fun z => Q (s z)) := by
      intro z hz
      obtain ⟨x,hx,he⟩ := mem_access.mp hz
      exact mem_filter.mpr ⟨mem_univ _,hm he (mem_filter.mp hx).2⟩
    rw [mul_one]
    apply (h u).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card ht)
  intro h u
  let Q (a : Y) := ∃ x ∈ u, d x ≤ a
  have hm : Monotone Q := by
    rintro a b hab ⟨x,hx,he⟩
    exact ⟨x,hx,he.trans hab⟩
  have ht : u.card ≤ mass d Q := by
    apply card_le_card
    intro x hx
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨x,hx,le_rfl⟩
  have he : mass s Q = (access d s u).card := by
    unfold mass
    congr 1
    ext z
    simp [Q,mem_access]
  have hf := h Q hm
  rw [mul_one,he] at hf
  simpa only [sum_const,smul_eq_mul] using ht.trans hf

theorem ExactFactor.compare (h : ExactFactor d s p q) {a b : ℕ} :
    Factor d s a b ↔ p*b ≤ a*q := by
  obtain ⟨hq,hf,Q,hm,hs,he⟩ := h
  constructor
  · intro h
    apply Nat.le_of_mul_le_mul_left _ hs
    calc
      _ = mass d Q * b * q := by rw [← mul_assoc,← he];ring
      _ ≤ _ := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ (h Q hm)
  intro hc P hp
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    _ = mass d P * q * b := by ring
    _ ≤ mass s P * p * b := Nat.mul_le_mul_right _ (hf P hp)
    _ ≤ _ := by rw [mul_assoc,mul_assoc];exact Nat.mul_le_mul_left _ hc

theorem ExactFactor.integral (h : ExactFactor d s p q) :
    Routes d s (fun _ => k) ↔ p ≤ k*q := by
  rw [factor_one,h.compare,mul_one]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
