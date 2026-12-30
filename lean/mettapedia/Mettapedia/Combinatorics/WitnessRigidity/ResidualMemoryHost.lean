import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryMass

/-!
# Exponential residual complexity against an unrestricted number of rereads
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram SkipLaw SkipTrace SkipLoad FiniteCoupling
open scoped Classical

noncomputable section

variable {I Q : Type} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}

variable {A : Type} {a : A} {r : Bits I → ℕ → A}

variable {C : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n l k B : ℕ} {paint : I × I → C}

def budget (B : ℕ) := expense*(16*B) + 1

theorem sufficient (hb : 0 < B) (hl : 0 < l) (hn : l * budget B ≤ n) :
    expense * (charge B (3*l+1) + l) < n := by
  have hh : charge B (3*l+1) + l ≤ l * (16*B) := by
    calc
      _ ≤ (2*(3*l+1+3)+1) * B + l*B := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hb) _
      _ = (2*(3*l+1+3)+1+l) * B := (add_mul ..).symm
      _ ≤ (l*16)*B := Nat.mul_le_mul_right _ (by omega)
      _ = _ := mul_assoc ..
  apply lt_of_lt_of_le _ hn
  apply lt_of_le_of_lt (Nat.mul_le_mul_left expense hh)
  rw [mul_left_comm,budget,mul_add,mul_one]
  omega

structure Hard (G : I → I → Prop) (side : I → Bool) (l : ℕ) : Prop where
  positive : 0 < l
  rare : ∀ (Q : Type) (M : Machine I Q), (∀ x, Wins M x → Allowed G x) →
    Fintype.card (bank M) ≤ 2^(3*l+1) →
    2^l * (seeds G side (Wins M)).card ≤ Fintype.card (Word I)
  costly : ∀ (Q : Type) (M : Machine I Q), (∀ x, Legal G x → Wins M x) →
    (∀ x, Wins M x → Allowed G x) → 2^(3*l+1) < Fintype.card (bank M)

theorem hard (hg : Balanced G side paint s) (hb : Fintype.card I < B*s)
    (hn : budget B ≤ Fintype.card I) : Hard G side (Fintype.card I / budget B) := by
  let l := Fintype.card I / budget B
  have hB := Nat.pos_of_mul_pos_right (Nat.zero_le _ |>.trans_lt hb)
  have hl : 0 < l := Nat.div_pos hn (by unfold budget;omega)
  have he := sufficient hB hl (Nat.div_mul_le_self (Fintype.card I) (budget B))
  refine ⟨hl,fun _ _ => program_mass hg hb he,?_⟩
  intro Q M ha hu
  by_contra! hsmall
  exact (zero_loss hg ha hl).not_ge (program_mass hg hb he hu hsmall)

theorem Hard.free [Fintype Q] (h : Hard G side l) (ha : ∀ x, Legal G x → Wins M x)
    (hu : ∀ x, Wins M x → Allowed G x) (hm : Free M) :
    2^(3*l+1) < Fintype.card Q :=
  (h.costly _ _ ha hu).trans_le hm.count

theorem Hard.online [Fintype A] (h : Hard G side l) (ha : ∀ x, Legal G x → Wins M x)
    (hu : ∀ x, Wins M x → Allowed G x) (hr : Online M r)
    (hb : ∀ a, (live M r a).card ≤ l) : 2^l < Fintype.card A := by
  by_contra! hsmall
  apply (h.costly _ _ ha hu).not_ge
  refine (hr.bounded hb).trans ?_
  have h₁ : Fintype.card A * 3^l ≤ 2^(3*l) := by
    rw [pow_mul,show 2^3 = 2*4 from rfl,mul_pow]
    exact Nat.mul_le_mul hsmall (Nat.pow_le_pow_left (by decide) _)
  rw [pow_succ,mul_two]
  exact Nat.add_le_add h₁ (by apply Nat.succ_le_of_lt; positivity)

theorem all_large :
    ∃ B D : ℕ, 0 < B ∧ 0 < D ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀,
      ∃ (G : SkipHosts.Vertex (Fin m) → SkipHosts.Vertex (Fin m) → Prop),
        (∀ i j, G i j → G j i) ∧ Across G SkipHosts.color ∧
        (∀ i, (nb G i).card ≤ 100) ∧
        AdviceChannel.Resistant D G (AdviceChannel.target G) ∧
        Hard G SkipHosts.color ((m+m)/B) := by
  obtain ⟨B,D,hb,hd,m₀,hm₀,h⟩ := AdviceChannel.geometric
  refine ⟨budget B,D,by unfold budget;omega,hd,m₀+budget B,by omega,?_⟩
  intro m hm
  obtain ⟨G,paint,s,hg,hfull,hu,hr⟩ := h m (by omega)
  have he : Fintype.card (SkipHosts.Vertex (Fin m)) = m+m := by simp [SkipHosts.Vertex]
  have h' : Balanced G SkipHosts.color paint s := ⟨hg,hfull,even_right m⟩
  exact ⟨G,hg.sym,hg.across,hg.degree,hr,he ▸ hard h' (B := B) (by rwa [he]) (by omega)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
