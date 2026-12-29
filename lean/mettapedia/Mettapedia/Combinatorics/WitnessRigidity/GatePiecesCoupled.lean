import Mettapedia.Combinatorics.WitnessRigidity.AdviceForest
import Mettapedia.Combinatorics.WitnessRigidity.GatePiecesStable

/-!
# Exponential cover and decomposable circuit bounds with three eighths error
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GatePieces
open Finset DynamicCover CrossRead SkipLaw SkipTrace SkipLoad FiniteCoupling
open scoped Classical

noncomputable section

variable {I H : Type*} {k s b : ℕ} {D : DAG I H k} {x : I → Bool}
variable {g h t : H} {L R : List (H × H)} {i : I}

variable {G : I → I → Prop} {side : I → Bool} {C : Type*} {paint : I × I → C}
variable [Fintype I] [Fintype H] {a l r : ℕ}

def coupledScale (b : ℕ) := 12000000000000001*b

theorem coupled_lower (hg : Balanced G side paint a) (hb : Fintype.card I < b*a)
    (hn : coupledScale b ≤ Fintype.card I) (hk : k ≤ 100*a)
    (ha : ∀ z, Legal G z → D.yes g z)
    (hu : ∀ z, D.yes g z → Allowed G z) :
    2^(Fintype.card I / coupledScale b) < Fintype.card H := by
  let r := Fintype.card I / coupledScale b
  have hb' : 0 < b := Nat.pos_of_mul_pos_right (Nat.zero_le _ |>.trans_lt hb)
  have he : 0 < a := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hb)
  have hr : 0 < r := Nat.div_pos hn (by unfold coupledScale; positivity)
  have hh : (D.scope g).card < (50*a+1)*(b+1) := by
    refine lt_of_lt_of_le ((card_le_univ _).trans_lt hb) ?_
    rw [mul_comm b a]
    exact Nat.mul_le_mul (by omega) (by omega)
  by_contra! h
  have hf := gap_gates hg (s := 50*a) (by omega) (by omega) hh ha hu h
  have ht := Nat.div_mul_le_self (Fintype.card I) (coupledScale b)
  have hl : expense*((2*r+1)*b) < r * coupledScale b := by
    rw [← mul_assoc,coupledScale,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by unfold expense;omega) hb'
  exact (hf.trans_lt hl).not_ge ht

theorem coupled_large :
    ∃ B E D : ℕ, 0 < B ∧ 0 < E ∧ 0 < D ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀,
      ∃ (G : SkipHosts.Vertex (Fin m) → SkipHosts.Vertex (Fin m) → Prop)
        (a : ℕ), (∀ i j, G i j → G j i) ∧ Across G SkipHosts.color ∧
        (∀ i, (nb G i).card ≤ 100) ∧ m+m < B*a ∧
        AdviceChannel.Resistant D G (AdviceChannel.target G) ∧
        (∀ (L J : Type) [Fintype L] [Fintype J]
            (A : L → CrossRead.Bits (SkipHosts.Vertex (Fin m)) → Prop),
          (∀ x, Legal G x → ∃ q, A q x) →
          (∀ q, ∃ owner : SkipHosts.Vertex (Fin m) → J, Stable G a (A q) owner) →
          2^((m+m)/(expense+1)) < Fintype.card L) ∧
        ∀ (H : Type) [Fintype H] (k : ℕ) (D : DAG (SkipHosts.Vertex (Fin m)) H k) (g : H),
          k ≤ 100*a → (∀ z, Legal G z → D.yes g z) →
          (∀ z, D.yes g z → Allowed G z) →
          2^((m+m)/E) < Fintype.card H := by
  obtain ⟨B,D,hb,hd,m₀,hm₀,h⟩ := AdviceChannel.geometric
  refine ⟨B,coupledScale B,D,hb,by unfold coupledScale; positivity,hd,m₀+coupledScale B,by omega,?_⟩
  intro m hm
  obtain ⟨G,paint,a,hg,hfull,hu,hr⟩ := h m (by omega)
  have hb' : Balanced G SkipHosts.color paint a := ⟨hg,hfull,even_right m⟩
  have he : Fintype.card (SkipHosts.Vertex (Fin m)) = m+m := by simp [SkipHosts.Vertex]
  refine ⟨G,a,hg.sym,hg.across,hg.degree,hu,hr,?_,?_⟩
  · intro L J _ _ A ha hc
    by_contra! hsmall
    have := FiniteCoupling.cover hb' ha hc hsmall
    unfold expense at this
    omega
  intro H _ k D g hk ha hs
  rw [← he]
  exact coupled_lower (b := B) hb' (by rwa [he]) (by omega) hk ha hs

end

end Mettapedia.Combinatorics.WitnessRigidity.GatePieces
