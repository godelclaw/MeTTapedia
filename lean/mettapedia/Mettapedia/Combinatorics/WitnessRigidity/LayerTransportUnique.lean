import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportRamp
import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportSeparate

/-!
# The only two ordered maximizing population pairs are reversals
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


variable {n : ℕ} {p q : World n → ℝ}

theorem apart_diff {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a → 0 < b → False)
    (he : a - b = d) : a = max d 0 ∧ b = max (-d) 0 := by
  rcases ha.eq_or_lt with hh|hh
  · rw [← hh] at he ⊢
    rw [max_eq_right (by linarith : d ≤ 0),max_eq_left (by linarith : 0 ≤ -d)]
    constructor <;> linarith
  have hh' := le_of_not_gt (h hh)
  rw [max_eq_left (by linarith : 0 ≤ d),max_eq_right (by linarith : -d ≤ 0)]
  constructor <;> linarith

theorem positive_half (hp : Law p) (hq : Law q) (h : Apart p q) {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ l b x, change p q l b x = if b then -(2^l.val * a) else 2^l.val * a) :
    p = pop n false ∧ q = pop n true := by
  have hh (x : World n) : p x = ramp n false a x ∧ q x = ramp n true a x := by
    rcases x with ⟨l,b,t⟩
    have hu := apart_diff (hp.nn _) (hq.nn _) (h _) (he l b t)
    have ht : (0:ℝ) ≤ 2^l.val * a := by positivity
    cases b <;> simpa [ramp,max_eq_left ht,max_eq_right (neg_nonpos.mpr ht)] using hu
  have h₁ : p = ramp n false a := funext fun x => (hh x).1
  have h₂ : q = ramp n true a := funext fun x => (hh x).2
  exact ⟨h₁.trans (ramp_eq (h₁ ▸ hp)),h₂.trans (ramp_eq (h₂ ▸ hq))⟩

theorem pop_full (n : ℕ) (b : Bool) :
    saving (tariff n) (pop n b) (pop n (!b)) = 2 := by
  rw [extreme_iff (pop_law _ _) (pop_law _ _),kernel]
  refine ⟨⟨if b then -(denom n : ℝ)⁻¹ else (denom n : ℝ)⁻¹,?_⟩,?_⟩
  · intro l c x
    cases b <;> cases c <;> simp [change,pop,ramp]
  intro x hx hy
  rw [pop_pos] at hx hy
  simp [hx] at hy

theorem only (hp : Law p) (hq : Law q) :
    saving (tariff n) p q = 2 ↔ ∃ b : Bool, p = pop n b ∧ q = pop n (!b) := by
  constructor
  · rw [extreme_iff hp hq,kernel]
    rintro ⟨⟨a,he⟩,ha⟩
    rcases le_total 0 a with h|h
    · exact ⟨false,positive_half hp hq ha h he⟩
    have hh := positive_half hq hp (fun x hx hy => ha x hy hx) (neg_nonneg.mpr h) (by
      intro l b t
      have hu := he l b t
      unfold change at *
      cases b <;> simp at hu ⊢ <;> linarith)
    exact ⟨true,hh.2,hh.1⟩
  rintro ⟨b,rfl,rfl⟩
  exact pop_full n b

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
