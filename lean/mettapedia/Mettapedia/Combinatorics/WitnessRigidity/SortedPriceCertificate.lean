import Mettapedia.Combinatorics.WitnessRigidity.SortedPriceExchange

/-!
# A common certificate for all prices on a legal chain
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
open Finset Quantile
open scoped Classical

variable {I K : Type*} {A : I → Type*} [∀ i, LinearOrder (A i)]
variable {R : (∀ i, A i) → Prop} {t : Finset (∀ i, A i)}

noncomputable section

variable [Fintype I] [AddCommGroup K]

def Between (K : Type*) [AddCommGroup K] (R : (∀ i, A i) → Prop)
    (t : Finset (∀ i, A i)) (a b : ∀ i, A i) : Prop :=
  ∃ L : (∀ i, A i) → List ((∀ i, A i) × (∀ i, A i)),
    (∀ z, R z → Legal R (L z)) ∧ (∀ z ∈ t, L z = []) ∧
    ∀ p : (∀ i, A i) → K, Unary R (fun z => p (z ⊓ b) - p (z ⊓ a) - total p (L z))

variable {a b c : ∀ i, A i}

theorem Between.self (R : (∀ i, A i) → Prop) (t : Finset (∀ i, A i)) (a : ∀ i, A i) :
    Between K R t a a := by
  refine ⟨fun _ => [],by simp [Legal],by simp,fun p => ?_⟩
  simpa [total] using Unary.const R (0 : K)

theorem Between.trans (h : Between K R t a b) (g : Between K R t b c) :
    Between K R t a c := by
  obtain ⟨L,hl,el,ql⟩ := h
  obtain ⟨H,hh,eh,qh⟩ := g
  refine ⟨fun z => H z ++ L z,fun z hz => (hh z hz).append (hl z hz),
    fun z hz => by simp [eh z hz,el z hz],fun p => ?_⟩
  apply ((qh p).add (ql p)).congr
  intro z _
  rw [total_append,sub_add_sub_comm,sub_add_sub_cancel]

variable [∀ i, Fintype (A i)]

theorem Trace.interval (h : Trace R t) (hr : Stable R) (ha : R a) (hb : R b)
    (ga : Aligned t a) (gb : Aligned t b) (hab : a ≤ b) : Between K R t a b := by
  apply h.induction (Between K R t) (Between.self R t) (fun _ _ _ => Between.trans)
    _ ha hb ga gb hab
  intro u v huv g
  exact ⟨exchange u v,fun _ hz => exchange_legal hr huv.2.1 huv.2.2.1 hz,
    fun z hz => exchange_nil huv.1.le (g z hz),huv.charge hr⟩

theorem extremes (hr : Stable R) (he : ∃ z, R z) :
    ∃ a b, R a ∧ R b ∧ ∀ z, R z → a ≤ z ∧ z ≤ b := by
  let s := univ.filter R
  obtain ⟨z,hz⟩ := he
  have hn : s.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  exact ⟨s.inf' hn id,s.sup' hn id,
    inf'_induction _ _ hr.meet (fun _ h => (mem_filter.mp h).2),
    sup'_induction _ _ hr.join (fun _ h => (mem_filter.mp h).2),
    fun u hu => ⟨inf'_le id (mem_filter.mpr ⟨mem_univ _,hu⟩),
      le_sup' id (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩⟩

/-- After subtracting a sum of exchange gaps, every price is additive
across requests on the entire legal domain. Each list on the trace is empty.
The lists are chosen before the price. -/
theorem Trace.certificate (h : Trace R t) (hr : Stable R) (K : Type*) [AddCommGroup K] :
    ∃ L : (∀ i, A i) → List ((∀ i, A i) × (∀ i, A i)),
      (∀ z, R z → Legal R (L z)) ∧ (∀ z ∈ t, L z = []) ∧
      ∀ p : (∀ i, A i) → K, Unary R (fun z => p z - total p (L z)) := by
  by_cases he : ∃ z, R z
  · obtain ⟨a,b,ha,hb,hm⟩ := extremes hr he
    have ga : Aligned t a := fun z hz => .inl (hm z (h.legal z hz)).1
    have gb : Aligned t b := fun z hz => .inr (hm z (h.legal z hz)).2
    obtain ⟨L,hl,el,ql⟩ := h.interval (K := K) hr ha hb ga gb (hm b hb).1
    refine ⟨L,hl,el,fun p => ?_⟩
    apply ((ql p).add (Unary.const R (p a))).congr
    intro z hz
    obtain ⟨l,r⟩ := hm z hz
    rw [inf_eq_left.mpr r,inf_eq_right.mpr l]
    abel
  · exact ⟨fun _ => [],by simp [Legal],by simp,fun _ =>
      ⟨0,fun _ _ => 0,fun z hz => (he ⟨z,hz⟩).elim⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedPrice
