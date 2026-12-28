import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsArcs

/-!
# A transposition injection for conditionally exposed permutations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


variable [DecidableEq A] [Fintype A] {a b : A} {S T : Finset A}

def exchange (a : A) (p : Equiv.Perm A × A) :=
  (p.1 * Equiv.swap a p.2, p.1 a)

omit [Fintype A] in
theorem recover (a : A) (p : Equiv.Perm A × A) :
    (exchange a p).1.symm (exchange a p).2 = p.2 := by
  apply (exchange a p).1.injective
  rw [Equiv.apply_symm_apply]
  simp [exchange]

omit [Fintype A] in
theorem exchange_injective (a : A) : Function.Injective (exchange a) := by
  intro p q hh
  have he : p.2 = q.2 := by rw [← recover a p,← recover a q,hh]
  have hg := congrArg Prod.fst hh
  change p.1 * Equiv.swap a p.2 = q.1 * Equiv.swap a q.2 at hg
  rw [he] at hg
  exact Prod.ext (mul_right_cancel hg) he

def insidePerms (S T : Finset A) :=
  univ.filter fun σ : Equiv.Perm A => ∀ a ∈ S, σ a ∈ T

theorem one_more (ha : a ∉ S) (T : Finset A) :
    (insidePerms (insert a S) T).card * Sᶜ.card ≤
      (insidePerms S T).card * T.card := by
  rw [← card_product,← card_product]
  apply card_le_card_of_injOn (exchange a) _ (exchange_injective a).injOn
  rintro ⟨σ,b⟩ h
  obtain ⟨hp,hq⟩ := mem_product.mp h
  have hg := (mem_filter.mp hp).2
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hg _ (mem_insert_self _ _)⟩
  intro c hc
  change (σ * Equiv.swap a b) c ∈ T
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne]
  · exact hg _ (mem_insert_of_mem hc)
  · exact fun he => ha (he ▸ hc)
  · have hb : b ∉ S := mem_compl.mp hq
    exact fun he => hb (he ▸ hc)

theorem inside_estimate (S T : Finset A) (h : 2 * S.card ≤ Fintype.card A) :
    (insidePerms S T).card * (Fintype.card A)^S.card ≤
      Fintype.card (Equiv.Perm A) * (2 * T.card)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [insidePerms]
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at h ⊢
    have hh : Fintype.card A ≤ 2 * Sᶜ.card := by rw [card_compl]; omega
    have hk : (insidePerms (insert a S) T).card * Fintype.card A ≤
        (insidePerms S T).card * (2*T.card) := by
      have hu := one_more ha T
      nlinarith
    rw [pow_succ,pow_succ]
    calc
      _ = ((insidePerms (insert a S) T).card * Fintype.card A) * Fintype.card A ^ S.card := by ring
      _ ≤ ((insidePerms S T).card * (2*T.card)) * Fintype.card A ^ S.card :=
        Nat.mul_le_mul_right _ hk
      _ = (insidePerms S T).card * (Fintype.card A ^ S.card) * (2*T.card) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ (ih (by omega))).trans_eq (by ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
