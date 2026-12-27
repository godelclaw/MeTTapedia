import Mettapedia.Combinatorics.WitnessRigidity.QuantileTwo
import Mettapedia.Combinatorics.WitnessRigidity.TournamentOrderLaminar

/-!
# Matching block masses and common quantile heights
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
open Finset TournamentOrder Quantile
open scoped Classical

variable {A I K M : Type*} {R : A → A → Prop}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable [Fintype A] {u v : A → M}

def Balanced (R : A → A → Prop) (u v : A → M) :=
  ∀ a, ∑ b with R a b, u b = ∑ b with R a b, v b

omit [LinearOrder M] [IsOrderedAddMonoid M] in
theorem Balanced.symm (h : Balanced R u v) : Balanced R v u := fun a => (h a).symm

omit [LinearOrder M] [IsOrderedAddMonoid M] in
theorem Balanced.saturated (h : Balanced R u v) (hr : Equivalence R)
    (s : Finset A) (hs : ∀ a ∈ s, ∀ b, R a b → b ∈ s) :
    ∑ a ∈ s, u a = ∑ a ∈ s, v a := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|⟨a,ha⟩
    · simp [h0]
    let r := univ.filter (R a)
    have sub : r ⊆ s := fun b hb => hs a ha b (mem_filter.mp hb).2
    have ne : r.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,hr.refl a⟩⟩
    have sat : ∀ b ∈ s \ r, ∀ c, R b c → c ∈ s \ r := by
      intro b hb c hc
      obtain ⟨bs,nb⟩ := mem_sdiff.mp hb
      exact mem_sdiff.mpr ⟨hs b bs c hc,fun hcr => nb (mem_filter.mpr ⟨mem_univ _,
        hr.trans (mem_filter.mp hcr).2 (hr.symm hc)⟩)⟩
    rw [← sum_sdiff (f := u) sub,← sum_sdiff (f := v) sub,ih _ (sdiff_ssubset sub ne) sat]
    exact congrArg (_ + ·) (h a)

variable [LinearOrder A] {a b : A} {r : M}

theorem Balanced.separate (h : Balanced R u v) (hr : Equivalence R)
    (hc : ∀ x, Consecutive (R x)) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hlt : a < b) (hne : ¬ R a b) :
    ∑ x with x ≤ a, u x ≤ ∑ y with y < b, v y := by
  let s := univ.filter (fun y => ∃ x, x ≤ a ∧ R x y)
  have sat : ∀ x ∈ s, ∀ y, R x y → y ∈ s := by
    intro x hx y hxy
    obtain ⟨c,hl,hrc⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,c,hl,hr.trans hrc hxy⟩
  have inside : univ.filter (· ≤ a) ⊆ s := fun x hx =>
    mem_filter.mpr ⟨mem_univ _,x,(mem_filter.mp hx).2,hr.refl x⟩
  have outside : s ⊆ univ.filter (· < b) := by
    intro y hy
    obtain ⟨x,hl,hxy⟩ := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (fun hby => hne ?_)⟩
    exact hr.trans (hr.symm (hc x x a y hl (hlt.le.trans hby) (hr.refl x) hxy))
      (hc x x b y (hl.trans hlt.le) hby (hr.refl x) hxy)
  exact (sum_le_sum_of_subset_of_nonneg inside (fun i _ _ => hu i)).trans
    ((h.saturated hr s sat).trans_le (sum_le_sum_of_subset_of_nonneg outside
      (fun i _ _ => hv i)))

theorem Balanced.matching (h : Balanced R u v) (hr : Equivalence R)
    (hc : ∀ x, Consecutive (R x)) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ha : Window u r a) (hb : Window v r b) : R a b := by
  by_contra hn
  rcases lt_trichotomy a b with hl|he|hg
  · exact hb.1.not_ge (ha.2.trans (h.separate hr hc hu hv hl hn))
  · exact hn (he ▸ hr.refl a)
  · exact ha.1.not_ge (hb.2.trans (h.symm.separate hr hc hv hu hg (fun h => hn (hr.symm h))))

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
