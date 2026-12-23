import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportFamily
import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportSplit

/-!
# Simultaneous convex decomposition by support reduction

A whole family of plans is split using the same two positive coefficients.
Every constituent retains the zeros of every original plan.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
variable {E Z I : Type*} [Fintype E] [Fintype Z] [Fintype I]
variable {a b : E → Z} {L : Z → Prop} {u : I × E → ℝ} {w : Z → ℝ}
def Rigid (a b : E → Z) (u : I × E → ℝ) (L : Z → Prop) : Prop :=
  ∀ (d : I × E → ℝ) (v : Z → ℝ), Uses u d → onLeft L v = 0 →
    (∀ i, net a b (slice d i) = v) → d = 0

omit [Fintype I] in
theorem Rigid.fixed [Nonempty I] (h : Rigid a b u L) : Fixed a b (slice u) L := by
  intro v hv hk
  choose D hs he using hk
  let d : I × E → ℝ := fun z => D z.1 z.2
  have hd : d = 0 := h d v (fun z hz => hs z.1 z.2 hz) hv he
  obtain ⟨i⟩ := ‹Nonempty I›
  have hu : net a b (slice d i) = v := he i
  rw [← hu,hd]
  simp [net,slice]

theorem family_induction (P : (I × E → ℝ) → (Z → ℝ) → Prop)
    (hc : Across a b L) (hu : Family a b L u w)
    (base : ∀ x y, Family a b L x y → Uses u x → Rigid a b x L → P x y)
    (mix : ∀ x y x' y' (r s : ℝ), 0 < r → 0 < s → r+s = 1 →
      Family a b L x y → Family a b L x' y' → P x y → P x' y' →
      P (r • x + s • x') (r • y + s • y')) : P u w := by
  suffices hh : ∀ n : ℕ, ∀ x y, Family a b L x y → Uses u x →
      (support x).card = n → P x y from hh _ _ _ hu (fun _ hz => hz) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hx hs hn
    by_cases h : Rigid a b x L
    · exact base x y hx hs h
    unfold Rigid at h
    push Not at h
    obtain ⟨d,v,hd,hv,he,hne⟩ := h
    have hz : ∑ z, d z = 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_eq_zero fun i _ => ?_
      exact (hc.total (slice d i)).symm.trans ((congrArg (onLeft L) (he i)).trans hv)
    obtain ⟨r,s,hr,hp,h₁,h₂⟩ := split_moves hx.nn hd hz hne
    have f₁ := hx.shift hv he (-r) h₁.1
    have f₂ := hx.shift hv he s h₂.1
    have pos := add_pos hr hp
    have hm := mix _ _ _ _ _ _ (div_pos hp pos) (div_pos hr pos)
      (by rw [← add_div,add_comm s,div_self pos.ne']) f₁ f₂
      (ih _ (h₁.2.2.trans_eq hn) _ _ f₁ (hs.trans h₁.2.1) rfl)
      (ih _ (h₂.2.2.trans_eq hn) _ _ f₂ (hs.trans h₂.2.1) rfl)
    rwa [recover x d hr hp,recover y v hr hp] at hm

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
