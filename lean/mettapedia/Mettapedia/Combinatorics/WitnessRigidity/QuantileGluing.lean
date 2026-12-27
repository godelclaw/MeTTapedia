import Mettapedia.Combinatorics.WitnessRigidity.QuantileTransport

/-!
# Gluing arbitrary overlapping scopes by one ordered coupling

Only the one-request marginals are prescribed. Each scope may have a different
finite arity, repeat requests, or impose a different lattice constraint.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Quantile
open Finset LatticePacking
open scoped Classical

variable {I Ω B M : Type*} {A : I → Type*}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable [∀ i, LinearOrder (A i)] [∀ i, Fintype (A i)]
variable {μ : ∀ i, A i → M} {m : M}
variable {t : Finset (∀ i, A i)} {w : (∀ i, A i) → M}

omit [IsOrderedAddMonoid M] in
/-- A common height defeats every separating cut. -/
theorem Stable.window [Fintype I] {R : (∀ i, A i) → Prop} (h : Stable R)
    (hne : ∃ y, R y) (hc : Respects R μ) {r : M} {x : ∀ i, A i}
    (hw : ∀ i, Window (μ i) r (x i)) : R x := by
  by_contra hn
  obtain ⟨i,j,hij⟩ := h.separate hne x hn
  exact (hw i).1.not_ge ((hw j).2.trans (hc i _ j _ hij))

theorem Sorted.local_law {J : Type*} [Fintype J] (h : Sorted t w μ m) (ρ : J → I)
    {R : (∀ j, A (ρ j)) → Prop} (hr : Stable R) (ha : Admits R (fun j => μ (ρ j)) m)
    {x : ∀ i, A i} (hx : x ∈ t) : R (fun j => x (ρ j)) := by
  have hp := (h.range hx).1.trans_le (h.range hx).2
  exact hr.window (ha.nonempty hp) ha.respects (r := cdf t w x) (fun j => h.endpoint hx (ρ j))

theorem cuts_iff [Fintype I] {R : (∀ i, A i) → Prop} (hr : Stable R)
    (hμ : Rows μ m) (hp : 0 < m) :
    Admits R μ m ↔ (∃ x, R x) ∧ Respects R μ := by
  refine ⟨fun h => ⟨h.nonempty hp,h.respects⟩,?_⟩
  rintro ⟨hne,h⟩
  obtain ⟨t,w,hs⟩ := exists_sorted hμ hp.le
  exact ⟨t,w,hs.toRealizes,fun x hx => hr.window hne h (r := cdf t w x) (fun i => hs.endpoint hx i)⟩

variable {E : Type*} {J : E → Type*} [∀ e, Fintype (J e)] (ρ : ∀ e, J e → I)
variable (R : ∀ e, (∀ j, A (ρ e j)) → Prop)

/-- The number of scopes need not be finite. -/
theorem simultaneous [Fintype I] (hr : ∀ e, Stable (R e)) (hμ : Rows μ m) (hm : 0 ≤ m) :
    (∀ e, Admits (R e) (fun j => μ (ρ e j)) m) ↔
      ∃ t w, Sorted t w μ m ∧ ∀ x ∈ t, ∀ e, R e (fun j => x (ρ e j)) := by
  constructor
  · intro h
    obtain ⟨t,w,hs⟩ := exists_sorted hμ hm
    exact ⟨t,w,hs,fun _ hx e => hs.local_law (ρ e) (hr e) (h e) hx⟩
  · rintro ⟨t,w,hs,h⟩ e
    exact (hs.toRealizes.restrict (ρ e)).admits (fun x hx => h x hx e)

/-- Gluing on the actual space of assignments, with repeated atoms combined. -/
theorem glue [Fintype I] (hr : ∀ e, Stable (R e)) (hμ : Rows μ m) (hm : 0 ≤ m) :
    Admits (fun x => ∀ e, R e (fun j => x (ρ e j))) μ m ↔
      ∀ e, Admits (R e) (fun j => μ (ρ e j)) m := by
  constructor
  · rintro ⟨s,w,hs,h⟩ e
    exact (hs.restrict (ρ e)).admits (fun x hx => h x hx e)
  · intro h
    obtain ⟨t,w,hs,hx⟩ := (simultaneous ρ R hr hμ hm).mp h
    exact ⟨t,w,hs.toRealizes,hx⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Quantile
