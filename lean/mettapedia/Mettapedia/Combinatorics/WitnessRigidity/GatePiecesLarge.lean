import Mettapedia.Combinatorics.WitnessRigidity.GatePiecesCover

/-!
# Exponential size for decomposable circuits allowing a linear conflict gap
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GatePieces
open Finset DynamicCover CrossRead SkipLaw SkipTrace SkipLoad
open scoped Classical

noncomputable section

variable {I H : Type*} {k s b : ℕ} {D : DAG I H k} {x : I → Bool}
variable {g h t : H} {L R : List (H × H)} {i : I}

variable {G : I → I → Prop} {side : I → Bool} {C : Type*} {paint : I × I → C}
variable [Fintype I] [Fintype H] {a l r : ℕ}

def scale (b : ℕ) := 6120000001*b

theorem lower (hg : Host G side paint a) (hb : Fintype.card I < b*a)
    (hn : scale b ≤ Fintype.card I) (hk : k ≤ 10100*a)
    (ha : ∀ z, Legal G z → D.yes g z)
    (hu : ∀ z, D.yes g z → ConflictHybrid.Near G z) :
    2^(Fintype.card I / scale b) < Fintype.card H := by
  let r := Fintype.card I / scale b
  have hb' : 0 < b := Nat.pos_of_mul_pos_right (Nat.zero_le _ |>.trans_lt hb)
  have he : 0 < a := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hb)
  have hr : 0 < r := Nat.div_pos hn (by unfold scale; positivity)
  have hh : (D.scope g).card < (5050*a+1)*(b+1) := by
    refine lt_of_lt_of_le ((card_le_univ _).trans_lt hb) ?_
    rw [mul_comm b a]
    exact Nat.mul_le_mul (by omega) (by omega)
  by_contra! h
  have hf := gates hg (s := 5050*a) (by omega) (by omega) hh ha hu h
  have ht := Nat.div_mul_le_self (Fintype.card I) (scale b)
  have hl : 2040000000*((2*r+1)*b) < r * scale b := by
    rw [← mul_assoc,scale,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hb'
  exact (hf.trans_lt hl).not_ge ht

theorem all_large :
    ∃ B E D : ℕ, 0 < B ∧ 0 < E ∧ 0 < D ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀,
      ∃ (G : SkipHosts.Vertex (Fin m) → SkipHosts.Vertex (Fin m) → Prop)
        (a : ℕ), (∀ i j, G i j → G j i) ∧ Across G SkipHosts.color ∧
        (∀ i, (nb G i).card ≤ 100) ∧ m+m < B*a ∧
        AdviceChannel.Resistant D G (AdviceChannel.target G) ∧
        ∀ (H : Type) [Fintype H] (k : ℕ) (D : DAG (SkipHosts.Vertex (Fin m)) H k) (g : H),
          k ≤ 10100*a → (∀ z, Legal G z → D.yes g z) →
          (∀ z, D.yes g z → ConflictHybrid.Near G z) →
          2^((m+m)/E) < Fintype.card H := by
  obtain ⟨B,D,hb,hd,m₀,hm₀,h⟩ := AdviceChannel.geometric
  refine ⟨B,scale B,D,hb,by unfold scale; positivity,hd,m₀+scale B,by omega,?_⟩
  intro m hm
  obtain ⟨G,paint,a,hg,_,hu,hr⟩ := h m (by omega)
  refine ⟨G,a,hg.sym,hg.across,hg.degree,hu,hr,?_⟩
  intro H _ k D g hk ha hs
  have he : Fintype.card (SkipHosts.Vertex (Fin m)) = m+m := by simp [SkipHosts.Vertex]
  rw [← he]
  exact lower (b := B) hg (by rwa [he]) (by omega) hk ha hs

end

end Mettapedia.Combinatorics.WitnessRigidity.GatePieces
