import Mettapedia.Combinatorics.WitnessRigidity.GatePiecesCode
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingCover

/-!
# The recombination bound for decomposable circuits at three eighths
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GatePieces
open Finset DynamicCover CrossRead SkipLaw SkipTrace SkipLoad FiniteCoupling
open scoped Classical

noncomputable section

variable {I H : Type*} {k s b : ℕ} {D : DAG I H k} {x : I → Bool}
variable {g h t : H} {L R : List (H × H)} {i : I}

variable {G : I → I → Prop} {side : I → Bool} {C : Type*} {paint : I × I → C}
variable [Fintype I] [Fintype H] {a l r : ℕ}

omit [Fintype H] in
theorem stable (c : Code H b) (hs : max 1 (2*s) ≤ 100*a)
    (hu : ∀ z, D.yes g z → Allowed G z) :
    Stable G a (certify D s g c) (owner D s g c.steps) := by
  constructor
  · intro U
    let T := ConflictHybrid.part (owner D s g c.steps) univ U
    change T.card ≤ _
    by_cases h : T.Nonempty
    · obtain ⟨i,hi⟩ := h
      have hh := (owner_small D s g c.steps i).2
      rw [show owner D s g c.steps i = U by simpa [T,ConflictHybrid.part] using hi] at hh
      refine (card_le_card ?_).trans (hh.trans hs)
      intro j hj
      rw [← show owner D s g c.steps j = U by simpa [T,ConflictHybrid.part] using hj]
      exact (owner_small D s g c.steps j).1
    rw [not_nonempty_iff_eq_empty.mp h]
    simp
  exact fun y _ hy => hu _ (mix y hy)

theorem gap_mass (hg : Balanced G side paint a) (hs : max 1 (2*s) ≤ 100*a)
    (hk : k ≤ 2*s) (hb : (D.scope g).card < (s+1)*(b+1))
    (hl : expense*l < Fintype.card I)
    (hu : ∀ z, D.yes g z → Allowed G z) :
    2^l * (seeds G side (D.yes g)).card ≤
      (Fintype.card H ^ 2 + 1)^b * Fintype.card (Word I) := by
  have he : D.yes g = (fun z => ∃ c : Code H b, certify D s g c z) :=
    funext fun _ => propext (exactly hk hb)
  rw [he]
  refine (FiniteCoupling.union_bound hg hl (fun c => ⟨_,stable c hs hu⟩)).trans ?_
  exact Nat.mul_le_mul_right _ Code.count

theorem gap_gates (hg : Balanced G side paint a) (hs : max 1 (2*s) ≤ 100*a)
    (hk : k ≤ 2*s) (hb : (D.scope g).card < (s+1)*(b+1))
    (ha : ∀ z, Legal G z → D.yes g z)
    (hu : ∀ z, D.yes g z → Allowed G z) (hr : Fintype.card H ≤ 2^r) :
    Fintype.card I ≤ expense * ((2*r+1)*b) := by
  apply FiniteCoupling.cover (L := Code H b) (A := certify D s g)
    hg (fun z hz => (exactly hk hb).mp (ha z hz)) (fun c => ⟨_,stable c hs hu⟩)
  apply Code.count.trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ 2 (2*r),mul_comm 2 r,pow_mul,mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_left hr _) (by apply Nat.succ_le_of_lt; positivity)

end

end Mettapedia.Combinatorics.WitnessRigidity.GatePieces
