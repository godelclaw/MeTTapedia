import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesStep

/-!
# A quantitative rewriting bound with arbitrary observation requirements
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

variable {c q l v : ℕ}

def factor (b : ℕ) := charge b + 2
def scaleCost (b a : ℕ) := factor b * (a+1)

theorem stop_cost (h : Rows G C b (b+a)) (hb : 0 < b) (ha : 4*(b+1) ≤ b+a)
    (hv : v ≤ a) (hf : ∀ A ∈ G, v ≤ faults G C a A) :
    2*scaleCost b a*G.card + v*(b+a).choose b ≤
      scaleCost b a*(G.card+(b+a).choose b) := by
  let k := (charge b+1)*((b+a)/b)
  have he : G.card*v ≤ k*((b+a).choose b-G.card) := by
    have := (sum_le_sum hf).trans (errors h hb ha)
    rwa [sum_const,smul_eq_mul] at this
  have hs : k+v ≤ scaleCost b a := by
    have hd : (b+a)/b ≤ a+1 := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hb]
      have := Nat.le_mul_of_pos_right a hb
      simp only [Nat.succ_eq_add_one]
      nlinarith
    unfold k scaleCost factor
    have := Nat.mul_le_mul_left (charge b+1) hd
    nlinarith
  have h₁ := Nat.mul_le_mul_right ((b+a).choose b-G.card) hs
  have h₂ : (b+a).choose b-G.card+G.card = (b+a).choose b := Nat.sub_add_cancel h.count
  have h₃ := congrArg (v * ·) h₂
  have h₄ := congrArg (scaleCost b a * ·) h₂
  linarith

theorem iterate (h : Rows G C b (b+a)) (hb : 0 < b) (ha : 4*(b+1) ≤ b+a)
    (hv : v ≤ a) (hc : b*(v-1) ≤ c) :
    ∃ H, Serves G C b v (a+c) H ∧
      2*scaleCost b a*H.card + v*(b+a).choose b ≤
        scaleCost b a*(G.card+(b+a).choose b) := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases hf : ∀ A ∈ G, v ≤ faults G C a A
    · refine ⟨_,original h c v,?_⟩
      rw [card_image_of_injOn h.inj]
      exact stop_cost h hb ha hv hf
    push Not at hf
    obtain ⟨A,hA,hf⟩ := hf
    obtain ⟨R,hr,he,hstep⟩ := step h hb hv hc hA hf
    have hs : R ⊂ G := ⟨hr,fun hh => by have := card_le_card hh; omega⟩
    obtain ⟨H,hh,hc'⟩ := ih R hs (h.restrict hr)
    obtain ⟨H',hh',hl⟩ := hstep _ hh
    refine ⟨_,hh',?_⟩
    rw [← he]
    linarith [Nat.mul_le_mul_left (2*scaleCost b a) hl]

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
