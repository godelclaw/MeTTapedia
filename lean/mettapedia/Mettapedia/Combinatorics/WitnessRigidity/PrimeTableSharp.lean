import Mettapedia.Combinatorics.WitnessRigidity.AddressMixBounds
import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableChoice

/-!
# An arbitrarily close approach to the upper bound with a single repeated probe
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix ResidualMemory SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I Q B : Type} [Fintype I] [Fintype Q] [Fintype B]

structure Separation (s : ℕ) (e : B ↪ I) (M : Machine (I ⊕ B) Q) (P : Machine I Q) : Prop where
  aliases : (Replication.aliases (double e) univ).card = Fintype.card B
  inputs : Fintype.card (I ⊕ B) ≤ 8*(cap s (Fintype.card B))^10
  states : Fintype.card Q ≤ 8*(cap s (Fintype.card B))^13
  free : Free M
  traces : ∀ w l z, Halt M w M.start l z →
    l.Nodup ∧ Wiring.repeats ((double e).trace l) ≤ 1
  single : One P
  computes : ResidualMemory.project (double e) (Wins M) = Wins P
  distinct : ∀ {T : Type} (R : Machine I T), Wins R = Wins P →
    ∀ t : Fintype (bank R), (s-1) * 2^Fintype.card B * Fintype.card Q ≤ s * @Fintype.card (bank R) t

theorem Separation.factor {s : ℕ} {e : B ↪ I} {M : Machine (I ⊕ B) Q} {P : Machine I Q}
    (h : Separation s e M P) {T : Type} [Fintype T] (R : Machine I T)
    (hr : Wins R = Wins P) (hf : Free R) :
    (s-1) * 2^Fintype.card B * Fintype.card Q ≤ s * Fintype.card T :=
  (h.distinct R hr inferInstance).trans (Nat.mul_le_mul_left _ (AliasGrowth.free_count hf _))

theorem approach (B Z : Type) [Fintype B] [Fintype Z] {s : ℕ} (hs : 1 ≤ s)
    (hk : Fintype.card Z ≤ Fintype.card B)
    (hq : Fintype.card B < Fintype.card (Vec Z)) (hu : Fintype.card (Vec Z) ≤ 2*Fintype.card B) :
    ∃ (I Q : Type) (_ : Fintype I) (_ : Fintype Q) (e : B ↪ I)
      (M : Machine (I ⊕ B) Q) (P : Machine I Q), Separation s e M P := by
  obtain ⟨p,hp,hx,ht,hw,hc,hj,hl⟩ := PrimeTable.choose hs hq hu
  have : Fact p.Prime := ⟨hp⟩
  have he : Fintype.card (States p B Z (Y p)) =
      (Fintype.card B + Fintype.card Z + p*WalkMix.width p) * (Fintype.card (Vec Z)*p^2) +
      (Fintype.card B+2) := by
    rw [state_count,WalkMix.length]
  obtain ⟨ha,hb,hsize⟩ := sizes hq hk hx hc hj he
  obtain ⟨M,P,hm,ho,hp',hf,hr⟩ := family ht hq hx hl
  refine ⟨Site B Z (Y p),States p B Z (Y p),inferInstance,inferInstance,source B Z (Y p),M,P,
    count_copies _,?_,hb,hm,ho,hp',hf,?_⟩
  · unfold Site
    rwa [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,WalkMix.length]
  intro T R hR t
  exact compare_sizes hp.pos hs hw hsize (vector_size Z) (hr R hR t)

theorem sharp (B : Type) [Fintype B] [Nonempty B] {s : ℕ} (hs : 1 ≤ s) :
    ∃ (I Q : Type) (_ : Fintype I) (_ : Fintype Q) (e : B ↪ I)
      (M : Machine (I ⊕ B) Q) (P : Machine I Q), Separation s e M P := by
  obtain ⟨k,_,hl,hq,hu⟩ := AddressMix.round (Fintype.card_pos (α := B))
  obtain ⟨Z,_,hz⟩ : ∃ (Z : Type) (_ : Fintype Z), Fintype.card Z = k :=
    ⟨Fin k,inferInstance,Fintype.card_fin _⟩
  have hx : Fintype.card (Vec Z) = 2^k := by rw [vector_size,hz]
  exact approach B Z hs (hz.trans_le hl) (hq.trans_eq hx.symm) (hx.trans_le hu)

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
