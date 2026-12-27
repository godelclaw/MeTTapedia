import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalAgreement

/-!
# The unique signed extension on the prescribed supports
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}

/-- The extension is integral when the local data are integral. No
normalization factor or divisibility hypothesis is needed. -/
theorem realizes (hf : Lower F) (hp : Consistent F p) (d : V → A) :
    Realizes F p (extend F d p) := by
  intro t ht b
  refine agreement hf (coherent F _) hp d ?_ ht b
  intro s hs a ha
  let c : V → A := fun i => if i ∈ s then a i else d i
  have he : Agrees s a c := by
    intro i hi
    simp [c,hi]
  have hc : support d c = s := by
    ext i
    rw [mem_support]
    by_cases h : i ∈ s
    · simp [c,h,ha i h]
    · simp [c,h]
  have hr := realizes_moments F d p c
  rw [moments,hc,ite_eq_left hs] at hr
  exact (observe_local _ he).trans (hr.trans (hp.local_eq s hs _ _ he).symm)

theorem sparse_moments (hf : Lower F) (hw : Sparse d F w) (ha : ¬ F (support d a)) :
    observe w (support d a) a = 0 := by
  apply sum_eq_zero
  intro b hb
  exact hw b (fun h => ha (hf (support_mono (mem_filter.mp hb).2) h))

theorem unique (hf : Lower F) (hr : Realizes F p w) (hw : Sparse d F w) :
    w = extend F d p := by
  apply moments_injective d
  intro a
  rw [realizes_moments,moments]
  split
  · next ha => exact hr _ ha _
  · next ha => exact sparse_moments hf hw ha

theorem necessary (hf : Lower F) (hr : Realizes F p w) : Consistent F p := by
  constructor
  · intro s hs a b he
    rw [← hr s hs a,← hr s hs b]
    exact observe_local w he
  · intro s i hi hs a
    have hh := hf (subset_insert i s) hs
    simp_rw [← hr _ hs,← hr _ hh]
    exact observe_extension w hi a

/-- Exact for arbitrary downward-closed observation families and
coefficients in any abelian group. -/
theorem iff_unique (hf : Lower F) (d : V → A) :
    Consistent F p ↔ ∃! w, Realizes F p w ∧ Sparse d F w := by
  constructor
  · intro hp
    exact ⟨_,⟨realizes hf hp d,sparse hf d p⟩,fun _ h => unique hf h.1 h.2⟩
  · rintro ⟨w,⟨hr,_⟩,_⟩
    exact necessary hf hr

theorem iff_any (hf : Lower F) (d : V → A) :
    Consistent F p ↔ ∃ w, Realizes F p w :=
  ⟨fun hp => ⟨_,realizes hf hp d⟩,fun ⟨_,h⟩ => necessary hf h⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
