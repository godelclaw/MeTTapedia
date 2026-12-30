import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthLayer

/-!
# A factor exponential in the input length at every central layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory SkipProgram
open scoped Classical

noncomputable section

variable {I J Q : Type*} [Fintype J] {k : ℕ} {x y z : Bits I}
variable {c : Bits I → Bits J} {U V : Finset J} {p q r : Bits J}

variable {M : Machine (I ⊕ J) Q} {t s : ℕ} {j : J}
variable {f : Test (I ⊕ J)}

variable [Fintype I]

theorem Middle.lower (hc : Middle c k) (h : Wins M = graph c) :
    (k+1)*2^Fintype.card I ≤ Fintype.card (bank M)*2 := by
  let X := Fin (k+1) × Bits I
  have he (u : X) : ∃ t, (used M (word c u.2) t).card = 2*k + u.1.val :=
    visits h _ (by have := hc.1;omega)
  choose t ht using he
  let tag (u : X) : bank M := ⟨layer M c k t u,mem_bank ..⟩
  have cost (v : bank M) : (univ.filter fun u => tag u = v).card ≤ 2 := by
    apply thin h hc t ht
    intro x hx y hy
    exact congrArg Subtype.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hh : Fintype.card X ≤ Fintype.card (bank M)*2 := by
    rw [← card_univ,card_eq_sum_card_fiberwise (f := tag) (t := univ)
      (fun _ _ => mem_univ _)]
    apply le_trans (sum_le_sum (fun v _ => cost v))
    simp
  simpa only [X,Bits,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_bool] using hh

theorem free_count {Z : Type*} [Fintype Z] [Fintype Q] {P : Machine Z Q} (h : Free P)
    (t : Fintype (bank P)) : @Fintype.card (bank P) t ≤ Fintype.card Q := by
  have he (v : Fintype (bank P)) : @Fintype.card _ t = @Fintype.card _ v :=
    congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  exact (he _).trans_le h.count

theorem Middle.free [Fintype Q] (hc : Middle c k) (h : Wins M = graph c)
    (hm : Free M) : (k+1)*2^Fintype.card I ≤ Fintype.card Q*2 :=
  (hc.lower h).trans (Nat.mul_le_mul_right _ (free_count hm _))

theorem Middle.closed {S : Set (Test (I ⊕ J))} (hc : Middle c k) (hs : Closed S)
    (hg : graph c ∈ S) : (k+1)*2^Fintype.card I ≤ Fintype.card S*2 := by
  obtain ⟨P,_,hp,he⟩ := hs.free hg
  exact hc.free he hp

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
