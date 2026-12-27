import Mettapedia.Combinatorics.WitnessRigidity.SortedPriceCertificate

/-!
# When are all correlations invisible to a price?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
open Finset Quantile
open scoped Classical

variable {I K : Type*} {A : I → Type*} [∀ i, LinearOrder (A i)]
variable {R : (∀ i, A i) → Prop} {t : Finset (∀ i, A i)}

noncomputable section

variable [Fintype I] [AddCommGroup K] {p : (∀ i, A i) → K}

/-- Each coordinate uses the same two values, counted with multiplicity. -/
theorem Unary.modular (h : Unary R p) (hr : Stable R) : ModularOn R p := by
  obtain ⟨c,q,hq⟩ := h
  intro x hx y hy
  rw [hq _ (hr.meet _ hx _ hy),hq _ (hr.join _ hx _ hy),hq _ hx,hq _ hy,
    add_add_add_comm c _ c _,add_add_add_comm c (∑ i, q i (x i)) c _,← sum_add_distrib,
    ← sum_add_distrib]
  apply congrArg ((c+c) + ·)
  apply sum_congr rfl
  intro i _
  rw [Pi.inf_apply,Pi.sup_apply]
  rcases le_total (x i) (y i) with h|h
  · rw [inf_eq_left.mpr h,sup_eq_right.mpr h]
  · rw [inf_eq_right.mpr h,sup_eq_left.mpr h,add_comm]

variable [∀ i, Fintype (A i)]

theorem modular_iff_unary (hr : Stable R) :
    ModularOn R p ↔ Unary R p := by
  refine ⟨?_,fun h => h.modular hr⟩
  intro h
  have he : Trace R ∅ := ⟨by simp,by simp⟩
  obtain ⟨L,hl,_,hL⟩ := he.certificate hr K
  exact (hL p).congr fun z hz => sub_eq_self.mpr (total_zero h (hl z hz))

variable [LinearOrder K] [IsOrderedAddMonoid K]

/-- Every trace has an additive lower support that is tight at all its points. -/
theorem Trace.supporting (h : Trace R t) (hr : Stable R) (hp : SubmodularOn R p) :
    ∃ q, Unary R q ∧ (∀ z, R z → q z ≤ p z) ∧ ∀ z ∈ t, q z = p z := by
  obtain ⟨L,hl,el,hL⟩ := h.certificate hr K
  exact ⟨_,hL p,fun z hz => sub_le_self _ (total_nonneg hp (hl z hz)),
    fun z hz => by simp [el z hz,total]⟩

/-- It suffices to be tight at comparable pairs. -/
theorem submodular_iff_support (hr : Stable R) :
    SubmodularOn R p ↔ ∀ a, R a → ∀ b, R b → a ≤ b →
      ∃ q, Unary R q ∧ (∀ z, R z → q z ≤ p z) ∧ q a = p a ∧ q b = p b := by
  constructor
  · intro hp a ha b hb hab
    have h : Trace R {a,b} := by
      constructor
      · intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl <;> assumption
      · intro z hz y hy
        simp only [mem_insert,mem_singleton] at hz hy
        rcases hz with rfl|rfl <;> rcases hy with rfl|rfl <;>
          first | exact .inl le_rfl | exact .inl hab | exact .inr hab
    obtain ⟨q,hq,hbnd,he⟩ := h.supporting hr hp
    exact ⟨q,hq,hbnd,he a (by simp),he b (by simp)⟩
  · intro h x hx y hy
    obtain ⟨q,hq,hb,hl,hu⟩ :=
      h _ (hr.meet _ hx _ hy) _ (hr.join _ hx _ hy) inf_le_sup
    rw [← hl,← hu,hq.modular hr x hx y hy]
    exact add_le_add (hb x hx) (hb y hy)

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
