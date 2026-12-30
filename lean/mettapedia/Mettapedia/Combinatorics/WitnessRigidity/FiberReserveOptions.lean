import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveEconomy

/-!
# Low-image additive labels and arbitrary systems of parity checks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor SkipLaw SkipTrace SkipLoad FiniteCoupling
open scoped Classical

noncomputable section


variable {I A B : Type} [Fintype I] [AddCancelCommMonoid B] {G : I → I → Prop}
variable {side : I → Bool} {v : A → I → B} {a : A → B} {l h q b : ℕ}
variable {Q : A → Type} {P : ∀ j, Machine I (Q j)}

theorem full (v : I → B) (U : Finset I) : forms v U ⊆ forms v univ := by
  intro b hb
  obtain ⟨x,rfl⟩ := mem_forms.mp hb
  let y : Bits I := fun i => if i ∈ U then x i else false
  refine mem_forms.mpr ⟨y,?_⟩
  rw [tally_total v y U,show tally v Uᶜ y = 0 by
    exact sum_eq_zero fun i hi => by simp [y,mem_compl.mp hi],zero_add]
  exact tally_congr _ fun i hi => ite_eq_left hi

def Light (v : I → B) (h : ℕ) :=
  (forms v univ).card ≤ h+1 ∨ Binary v ∧ (forms v univ).card ≤ 2^h

theorem Light.bound {v : I → B} (hv : Light v h) (U : Finset I) :
    (forms v U).card ≤ 2^h := by
  refine (card_le_card (full v U)).trans ?_
  rcases hv with h|h
  · exact h.trans (Nat.lt_two_pow_self (n := _))
  exact h.2

theorem Light.compile {v : I → B} {a : B} {Q : Type} {M : Machine I Q}
    (hv : Light v h) (hm : On M (cell v a)) : Family M v a h := by
  rcases hv with h|⟨hv,hb⟩
  · refine FiberReserve.compile hm (ranked v) fun S => ?_
    have he := (card_le_card (full v S)).trans h
    omega
  exact compile_parity hm hv fun S => (card_le_card (full v S)).trans hb

theorem Light.sum [Fintype B] (v : I → B) (hb : Fintype.card B ≤ h+1) : Light v h :=
  .inl ((card_le_univ _).trans hb)

theorem Light.parity [Fintype B] {v : I → B} (hv : Binary v)
    (hb : Fintype.card B ≤ 2^h) : Light v h :=
  .inr ⟨hv,(card_le_univ _).trans hb⟩

theorem Light.bits (v : I → Fin h → ZMod 2) : Light v h := by
  refine Light.parity ?_ (by simp [ZMod.card])
  intro i
  funext j
  change v i j + v i j = 0
  exact (by decide : ∀ a : ZMod 2, a+a = 0) _

end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
