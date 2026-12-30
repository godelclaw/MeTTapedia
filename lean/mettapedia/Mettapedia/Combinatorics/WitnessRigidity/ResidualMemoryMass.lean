import Mettapedia.Combinatorics.WitnessRigidity.GatePiecesCoupled
import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryGate

/-!
# A distributional lower bound on the number of residuals at three eighths
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
open Finset CrossRead SkipProgram SkipLaw SkipTrace SkipLoad FiniteCoupling
open scoped Classical

noncomputable section

variable {I Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}

variable {A : Type*} {a : A} {r : Bits I → ℕ → A}

variable {C : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {s n l k B : ℕ} {paint : I × I → C}

def charge (B k : ℕ) := (2*(k+3)+1)*B

theorem code_size (hs : Fintype.card S ≤ 2^k) (B : ℕ) :
    (Fintype.card (Gate S)^2+1)^B ≤ 2^charge B k := by
  have hh : Fintype.card (Gate S) ≤ 2^(k+3) := by
    rw [gate_count,pow_add,mul_comm (2^k)]
    exact Nat.mul_le_mul (by decide) hs
  rw [charge,pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ 2 (2*(k+3)),mul_comm 2 (k+3),pow_mul,mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_left hh _) (by apply Nat.succ_le_of_lt; positivity)

theorem mass (hg : Balanced G side paint s) (hb : Fintype.card I < B*s)
    (hl : expense*(charge B k+l) < Fintype.card I)
    (hs : Closed S) (hf : f ∈ S) (hu : ∀ x, f x → Allowed G x)
    (hn : Fintype.card S ≤ 2^k) :
    2^l * (seeds G side f).card ≤ Fintype.card (Word I) := by
  obtain ⟨D,g,he⟩ := representation hs hf
  have hh : (D.scope g).card < (50*s+1)*(B+1) := by
    refine lt_of_lt_of_le ((card_le_univ _).trans_lt hb) ?_
    rw [mul_comm B s]
    exact Nat.mul_le_mul (by omega) (by omega)
  have he' : 0 < s := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hb)
  rw [← he] at hu ⊢
  have hw := (GatePieces.gap_mass hg (s := 50*s) (by omega) (by omega) hh hl hu).trans
    (Nat.mul_le_mul_right _ (code_size hn B))
  rw [pow_add,mul_assoc] at hw
  exact Nat.le_of_mul_le_mul_left hw (by positivity)

theorem program_mass (hg : Balanced G side paint s) (hb : Fintype.card I < B*s)
    (hl : expense*(charge B k+l) < Fintype.card I)
    (hu : ∀ x, Wins M x → Allowed G x) (hn : Fintype.card (bank M) ≤ 2^k) :
    2^l * (seeds G side (Wins M)).card ≤ Fintype.card (Word I) :=
  mass hg hb hl (closed M) (root_mem M) hu hn

theorem zero_loss (hg : Balanced G side paint s) (ha : ∀ x, Legal G x → f x)
    (hl : 0 < l) : Fintype.card (Word I) < 2^l * (seeds G side f).card := by
  have he : seeds G side f = univ := by
    ext x; simp [seeds,ha _ (legal_draw hg.sym hg.across x)]
  rw [he,card_univ]
  exact lt_mul_of_one_lt_left (Fintype.card_pos) (one_lt_pow₀ (by decide) hl.ne')

end

end Mettapedia.Combinatorics.WitnessRigidity.ResidualMemory
