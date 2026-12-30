import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderTypes

/-!
# Invariance under changes of potential and choice of price units
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {a' : ℝ} {f : X → ℝ}

def adjust (c : X → X → ℝ) (a : ℝ) (f : X → ℝ) (x y : X) :=
  a * c x y + (f y - f x)

theorem Normal.adjusted (hc : Normal c) (a : ℝ) (f : X → ℝ) : Normal (adjust c a f) := by
  intro x
  simp [adjust,hc x]

variable [Fintype X]

theorem Balanced.adjust {I : Type*} [Fintype I] {x y : I → X} (h : Balanced univ x y)
    (c : X → X → ℝ) (a : ℝ) (f : X → ℝ) :
    bill (AnchorOrder.adjust c a f) x y = a * bill c x y := by
  rw [bill,bill]
  simp only [AnchorOrder.adjust,sum_add_distrib,sum_sub_distrib,h.sum f,sub_self,add_zero,mul_sum]

theorem adjusted_iff (ha : 0 < a') {x y : Fin n → X} (h : Balanced univ x y) :
    Dangerous R (adjust c a' f) (Fin n) x y ↔ Dangerous R c (Fin n) x y := by
  have he (z : ℝ) : a' * z ≤ 0 ↔ z ≤ 0 := by
    constructor
    · exact fun hz => le_of_not_gt (fun hl => hz.not_gt (mul_pos ha hl))
    exact mul_nonpos_of_nonneg_of_nonpos ha.le
  simp only [Dangerous,h.adjust,he]

theorem potential {r s u v : ℝ} (hc : Normal c) (ha : 0 < a')
    (hr : Rate (cost R c) r) (hs : Rate (cost R (adjust c a' f)) s)
    (hu : Envelope (alpha R c) u) (hv : Envelope (alpha R (adjust c a' f)) v) :
    r = s ∧ u = v := by
  have h : Refines R c R (adjust c a' f) := fun _ _ _ hh => (adjusted_iff ha hh).mpr
  have h' : Refines R (adjust c a' f) R c := fun _ _ _ hh => (adjusted_iff ha hh).mp
  have hl := h.rates (hc.adjusted _ _) hr hs hu hv
  have hg := h'.rates hc hs hr hv hu
  exact ⟨le_antisymm hl.1 hg.1,le_antisymm hg.2 hl.2⟩

/-- Symmetric transitions make the sign of each round trip decisive
when all these signs are nonpositive. -/
theorem symmetric (hR : ∀ x y, R x y → R y x)
    (hc : ∀ x y, R x y → c x y + c y x ≤ 0) (n : ℕ) :
    cost R c n = number (Power (Fin n) R) ∧ alpha R c n = alpha R (fun _ _ => 0) n := by
  have he (x y : Fin n → X) (h : Power (Fin n) R x y) :
      Dangerous R c (Fin n) x y ∨ Dangerous R c (Fin n) y x := by
    have hh : bill c x y + bill c y x ≤ 0 := by
      rw [bill,bill,← sum_add_distrib]
      exact sum_nonpos fun i _ => hc _ _ (h i)
    rcases le_or_gt (bill c x y) 0 with hl|hl
    · exact .inl ⟨h,hl⟩
    exact .inr ⟨fun i => hR _ _ (h i),by linarith⟩
  constructor
  · refine le_antisymm (mono (fun _ _ h => h.1)) ?_
    obtain ⟨g,hg⟩ := realize (Dangerous R c (Fin n))
    have hg' : Proper (Power (Fin n) R) g := by
      intro x y hr heq
      rcases he _ _ hr with h|h
      · exact hg _ _ h heq
      exact (hg _ _ h heq.symm).symm
    simpa [cost] using upper hg'
  apply le_antisymm
  · obtain ⟨S,hs,es⟩ := maximal R c n
    have hs' : Stable R (fun _ _ => 0) S := by
      intro x hx y hy hr
      rcases he _ _ hr.1 with h|h
      · exact hs _ hx _ hy h
      exact (hs _ hy _ hx h).symm
    exact es ▸ hs'.le
  obtain ⟨S,hs,es⟩ := maximal R (fun _ _ => 0) n
  have hs' : Stable R c S :=
    fun x hx y hy hr => hs _ hx _ hy ⟨hr.1,by simp [bill]⟩
  exact es ▸ hs'.le
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
