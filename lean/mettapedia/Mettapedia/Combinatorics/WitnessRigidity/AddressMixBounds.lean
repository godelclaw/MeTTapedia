import Mettapedia.Combinatorics.WitnessRigidity.AddressMixLower
import Mettapedia.Combinatorics.WitnessRigidity.AddressMixScale

/-!
# Total state counts for the two representations of the address test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead ResidualMemory SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {B Z Y : Type} [Fintype B] [Fintype Z] [Fintype Y]

theorem vector_size (Z : Type) [Fintype Z] :
    Fintype.card (Vec Z) = 2^Fintype.card Z := by
  rw [Fintype.card_fun,show Fintype.card 𝔽 = 2 from ZMod.card _]

theorem column_sample (Y Z : Type) [Fintype Y] [Fintype Z]
    (hy : Fintype.card Y = 500 * (Fintype.card Z + 2*Fintype.card (Vec Z))) :
    ∃ u : Y → Batch (Vec Z), Balanced u (Fintype.card Z + 2*Fintype.card (Vec Z)) := by
  apply sample _ _ (by have := Fintype.card_pos (α := Vec Z);omega) _ hy
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_prod,
    show Fintype.card 𝔽 = 2 from ZMod.card _,pow_add,pow_mul,← vector_size,mul_comm]
  rfl

theorem small_scan (hb : 0 < Fintype.card B) (hk : Fintype.card Z ≤ Fintype.card B)
    (hq : Fintype.card B < Fintype.card (Vec Z)) (hu : Fintype.card (Vec Z) ≤ 2*Fintype.card B)
    (hy : Fintype.card Y = 500 * (Fintype.card Z + 2*Fintype.card (Vec Z))) :
    Fintype.card (Site B Z Y ⊕ B) ≤ 2503 * Fintype.card B ∧
    Fintype.card (States B Z Y) ≤ 80200 * Fintype.card B ^ 3 ∧
    2 * Fintype.card (States B Z Y) ≤
      321 * ((25*(Fintype.card Z + 2*Fintype.card (Vec Z))+1) * Fintype.card (Vec Z)^2) := by
  unfold Site
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum]
  exact raw hb hk hq hu rfl (by rw [hy]) (state_count ..)

theorem any_bank {I X : Type} [Fintype I] [Fintype X] [AddCommGroup X] [Module 𝔽 X]
    [Nontrivial X] {C : Code I X} {u : Y → Batch X} {d : ℕ}
    {Q : Type} {P : Machine (I ⊕ Y) Q}
    (hp : Wins P = test C u) (h : Balanced u d) (hd : 0 < d) (t : Fintype (bank P)) :
    (25*d+1)*2^Fintype.card I*Fintype.card X ≤ @Fintype.card (bank P) t * 2 := by
  have he (v : Fintype (bank P)) : @Fintype.card _ t = @Fintype.card _ v :=
    congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  exact (bank_bound hp h hd).trans_eq (congrArg (· * 2) (he _).symm)

theorem big_bank [Nonempty Z] (e : B ↪ Vec Z) {u : Y → Batch (Vec Z)}
    (h : Balanced u (Fintype.card Z + 2*Fintype.card (Vec Z)))
    (hs : 2 * Fintype.card (States B Z Y) ≤
      321 * ((25*(Fintype.card Z + 2*Fintype.card (Vec Z))+1) * Fintype.card (Vec Z)^2))
    {Q : Type} (P : Machine (Site B Z Y) Q) (hp : Wins P = test (encode e) u)
    (t : Fintype (bank P)) :
    Fintype.card (States B Z Y) * 2^Fintype.card B ≤ 321 * @Fintype.card (bank P) t := by
  apply ratio hs (vector_size Z)
  rw [← Fintype.card_sum]
  exact any_bank hp h (by have := Fintype.card_pos (α := Z);omega) _

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
