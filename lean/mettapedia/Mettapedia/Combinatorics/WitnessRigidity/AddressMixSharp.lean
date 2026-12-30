import Mettapedia.Combinatorics.WitnessRigidity.AddressMixBounds

/-!
# Two copies and a single actual reread suffice for the exponential projection ratio
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead ResidualMemory SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {I Q B : Type} [Fintype I] [Fintype Q] [Fintype B]

structure Separation (e : B ↪ I) (M : Machine (I ⊕ B) Q) (P : Machine I Q) : Prop where
  aliases : (Replication.aliases (double e) univ).card = Fintype.card B
  inputs : Fintype.card (I ⊕ B) ≤ 2503 * Fintype.card B
  states : Fintype.card Q ≤ 80200 * Fintype.card B ^ 3
  free : Free M
  traces : ∀ w l z, Halt M w M.start l z →
    l.Nodup ∧ Wiring.repeats ((double e).trace l) ≤ 1
  single : One P
  computes : ResidualMemory.project (double e) (Wins M) = Wins P
  distinct : ∀ {T : Type} (R : Machine I T), Wins R = Wins P →
    ∀ t : Fintype (bank R), Fintype.card Q * 2^Fintype.card B ≤ 321 * @Fintype.card (bank R) t

theorem Separation.factor {e : B ↪ I} {M : Machine (I ⊕ B) Q} {P : Machine I Q}
    (h : Separation e M P) {T : Type} [Fintype T] (R : Machine I T)
    (hr : Wins R = Wins P) (hf : Free R) :
    Fintype.card Q * 2^Fintype.card B ≤ 321 * Fintype.card T :=
  (h.distinct R hr inferInstance).trans (Nat.mul_le_mul_left _ (AliasGrowth.free_count hf _))

theorem sharp (B : Type) [Fintype B] [Nonempty B] :
    ∃ (I Q : Type) (_ : Fintype I) (_ : Fintype Q) (e : B ↪ I)
      (M : Machine (I ⊕ B) Q) (P : Machine I Q), Separation e M P := by
  obtain ⟨k,hk,hl,hq,hu⟩ := round (Fintype.card_pos (α := B))
  obtain ⟨Z,_,hz⟩ : ∃ (Z : Type) (_ : Fintype Z), Fintype.card Z = k :=
    ⟨Fin k,inferInstance,Fintype.card_fin _⟩
  have hx : Fintype.card (Vec Z) = 2^k := by rw [vector_size,hz]
  obtain ⟨Y,_,hy⟩ : ∃ (Y : Type) (_ : Fintype Y),
      Fintype.card Y = 500 * (Fintype.card Z + 2*Fintype.card (Vec Z)) :=
    ⟨Fin _,inferInstance,Fintype.card_fin _⟩
  have : Nonempty Z := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card B ≤ Fintype.card (Vec Z) from hq.le.trans_eq hx.symm)
  obtain ⟨u,h⟩ := column_sample Y Z hy
  obtain ⟨ha,hb,hc⟩ := small_scan (Fintype.card_pos (α := B)) (hz.trans_le hl)
    (hq.trans_eq hx.symm) (hx.trans_le hu) hy
  obtain ⟨M,P,hm,ht,hp,he,hf⟩ := machines e u
  refine ⟨Site B Z Y,States B Z Y,inferInstance,inferInstance,source B Z Y,M,P,
    count_copies _,ha,hb,hm,ht,hp,hf,?_⟩
  intro T R hr
  exact big_bank e h hc R (hr.trans he)

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
