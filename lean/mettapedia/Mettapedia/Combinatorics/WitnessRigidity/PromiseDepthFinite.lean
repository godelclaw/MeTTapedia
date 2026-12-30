import Mettapedia.Combinatorics.WitnessRigidity.PromiseDepthIncidence

/-!
# A finite tradeoff for depth-three promise majority
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
open Finset CrossRead CrossMass Concentration Real
open scoped Classical

noncomputable section

variable {I W K : Type*} {s q t : Pins I} {x : Bits I} {i : I} {b : Bool}

variable [Fintype I] [DecidableEq I]

variable {p : ℝ} {C : Finset W} {T : W → Pins I} {w d l : ℕ}

variable {B : K → Finset W} {k : K} {A H : ℝ}

variable [Fintype K] {R U : ℝ}

variable [Fintype W] {a c r δ α β : ℝ}

omit [Fintype K] in
theorem Frozen.bounds (h : Frozen T α β a c δ s) (hq : q ∈ region s R) :
    (PromiseDepth.zeros q : ℝ) ≤ (α+δ)*Fintype.card I + R ∧
    (PromiseDepth.ones q : ℝ) ≤ (β+δ)*Fintype.card I + R ∧
    (holes q : ℝ) ≤ (1-α+δ)*Fintype.card I := by
  obtain ⟨he,hc⟩ := mem_region.mp hq
  obtain ⟨hz,hz'⟩ := abs_le.mp h.zeros
  refine ⟨?_,?_,?_⟩
  · have hh : (PromiseDepth.zeros q : ℝ) ≤ PromiseDepth.zeros s + ((fresh s q).card : ℝ) := by
      exact_mod_cast he.zero_bound
    linarith only [hc,hh,hz']
  · have hh : (PromiseDepth.ones q : ℝ) ≤ PromiseDepth.ones s + ((fresh s q).card : ℝ) := by
      exact_mod_cast he.one_bound
    linarith only [hc,hh,(abs_le.mp h.ones).2]
  have hh : (holes q : ℝ) + PromiseDepth.zeros s ≤ Fintype.card I := by
    exact_mod_cast (show holes q + PromiseDepth.zeros s ≤ Fintype.card I by
      have := total s;have := he.holes_le;omega)
  linarith only [hh,hz]

/-- A finite lower bound for arbitrary shared signed terms. The probabilities
of pinning zero and one are α and β. The free-bit bias is p. The extra pin
budget R may be real. K indexes the middle gates and W the bottom terms. -/
theorem finite [Nonempty W] [Nonempty I] (hg : Gap T B A H)
    (ht : Tariff α β a (1+r)) (hd : 0 < δ) (hn : 4 ≤ δ^2*Fintype.card I)
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hu : 1 ≤ U) (hk : log (Fintype.card K) ≤ U)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : A ≤ Fintype.card I)
    (hh : (α+δ)*Fintype.card I + R + d + l ≤ H)
    (hl : (β+δ)*Fintype.card I + R + (1-α+δ)*Fintype.card I*p +
      Fintype.card I * ((Fintype.card K : ℝ)*(1-p^w)^d) < A) :
    a^w * r * R * l ≤ 4*U*Fintype.card W := by
  obtain ⟨s,hs⟩ := ht.freeze hd hn T
  have hm (q) (hq : q ∈ region s R) : (pool T B w l q).Nonempty := by
    obtain ⟨hz,ho,hf⟩ := hs.bounds hq
    have hh' : (PromiseDepth.zeros q : ℝ)+d+l ≤ H := by linarith only [hz,hh]
    have hl' : (PromiseDepth.ones q : ℝ)+holes q*p +
        Fintype.card I * ((Fintype.card K : ℝ)*(1-p^w)^d) < A := by
      linarith only [hl,ho,mul_le_mul_of_nonneg_right hf hp]
    obtain ⟨k,hk⟩ := hg.exists_viable hp hp' ha hh' hl'
    exact ⟨k,mem_pool.mpr hk⟩
  obtain ⟨q,hq,hc⟩ := control hR hu hk hm
  have hU : 0 ≤ U := by linarith
  apply (cost_bound (mem_region.mp hq).1 hc (hm _ hq) ht.pos hr hU hR).trans
  linarith only [mul_le_mul_of_nonneg_left hs.budget hU]

end

end Mettapedia.Combinatorics.WitnessRigidity.PromiseDepth
