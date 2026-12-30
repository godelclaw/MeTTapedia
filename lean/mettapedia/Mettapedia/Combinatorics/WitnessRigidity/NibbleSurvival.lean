import Mettapedia.Combinatorics.WitnessRigidity.NibbleRegular

/-!
# Two incident edges suffice to control the centered second moment
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype X]

def survive (μ : X → ℝ) (F : X → Finset V) (S : Finset V) :=
  mean μ (fun i => hit (S ⊆ F i))

def level (k : ℕ) := max 1 (2*(k-1))

/-- The state only observes sets up to the union of two links.
An edge through a vertex contributes its other vertices to the link. -/
structure Accurate (μ : X → ℝ) (F : X → Finset V) (k : ℕ) (h ρ : ℝ) : Prop where
  dist : CrossMass.Distribution μ
  lo : 0 ≤ h
  hi : h ≤ 1
  nn : 0 ≤ ρ
  err : ∀ S : Finset V, S.card ≤ level k → |survive μ F S - h^S.card| ≤ ρ

def atom (S L : Finset V) (a : ℝ) :=
  hit (S ⊆ L) - a

omit [Fintype X] in
theorem product_atom (S U L : Finset V) (a : ℝ) :
    atom S L a * atom U L a =
      hit (S ∪ U ⊆ L) - a * hit (S ⊆ L) - a * hit (U ⊆ L) + a^2 := by
  rw [union_subset_iff,← hit_mul]
  unfold atom
  ring

theorem centered_mean (hm : CrossMass.Distribution μ) (S U : Finset V)
    (F : X → Finset V) (a : ℝ) :
    mean μ (fun i => atom S (F i) a * atom U (F i) a) =
      survive μ F (S ∪ U) - a * survive μ F S - a * survive μ F U + a^2 := by
  simp_rw [product_atom,mean_add,mean_sub,mean_smul,mean_const hm]
  rfl

theorem Accurate.centered (r : Accurate μ F k h ρ)
    (hs : S.card = k-1) (ht : U.card = k-1) (hc : Disjoint S U) :
    mean μ (fun i => atom S (F i) (h^(k-1)) * atom U (F i) (h^(k-1))) ≤ 3*ρ := by
  have hh : (S ∪ U).card = k-1+(k-1) := by rw [card_union_of_disjoint hc,hs,ht]
  have he := (abs_le.mp (r.err S (by unfold level; omega))).1
  have hf := (abs_le.mp (r.err U (by unfold level; omega))).1
  have hg := (abs_le.mp (r.err (S ∪ U) (by unfold level; omega))).2
  have hp := pow_nonneg r.lo (k-1)
  have hq := pow_le_one₀ r.lo r.hi (n := k-1)
  rw [hs] at he
  rw [ht] at hf
  rw [hh,pow_add] at hg
  rw [centered_mean r.dist]
  linarith [mul_le_mul_of_nonneg_left he hp,mul_le_mul_of_nonneg_left hf hp,
    mul_le_mul_of_nonneg_right hq r.nn]

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
