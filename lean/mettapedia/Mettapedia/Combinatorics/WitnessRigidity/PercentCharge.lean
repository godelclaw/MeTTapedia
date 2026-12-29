import Mettapedia.Combinatorics.WitnessRigidity.PercentHundred

/-!
# Charging the number of blocks using an address
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipEdge SkipSparse SkipLoad
open scoped Classical

noncomputable section

variable {I B : Type*} [Fintype I] [Fintype B] {G : I → I → Prop} {k : ℕ}
variable {A K T S : Finset I} {D : B → Finset I} {i j : I} {p : I × I}
variable {d : B → Block I} {x : Bits I} {side : I → Bool} {a c : B} {t : Bool}


variable {C : Type*} [Fintype C] {paint : I × I → C}
variable {z ε : ℝ}

/-- The extra charge for pairwise interaction applies only at sites read
in exactly two blocks. The baseline incidence charge applies only at live sites. -/
def charge (G : I → I → Prop) (d : B → Block I) (x : Bits I) :=
  680000 * (liveGroup G x (repeated d x)).card +
  3400000 * (∑ a, ∑ c, (liveGroup G x (twiceIn d x a c)).card) +
  3750200 * (∑ a, ∑ c, (otherGroup G x (twiceIn d x a c)).card)

theorem charge_le (G : I → I → Prop) (d : B → Block I) (x : Bits I) :
    charge G d x ≤ 7500400 * (repeated d x).card := by
  have hh := live_split G x (repeated d x)
  unfold charge liveGroup otherGroup at *
  have hl := each_twice d x (Live G x)
  have ho := each_twice d x (fun i => ¬Live G x i)
  omega

/-- Only private live sites count towards the local size limit. -/
structure Fits (G : I → I → Prop) (d : B → Block I) (x : Bits I) (k : ℕ) : Prop where
  pass : Pass d x
  cap : ∀ a, (pool G d x a).card ≤ k
  cost : charge G d x ≤ 79200 * Fintype.card I

theorem fits_of_repeated (hp : Pass d x) (hk : ∀ a, (pool G d x a).card ≤ k)
    (hr : 95 * (repeated d x).card ≤ Fintype.card I) : Fits G d x k := by
  exact ⟨hp,hk,(charge_le G d x).trans (by omega)⟩

theorem Allowance.fits (h : Allowance d x k) (G : I → I → Prop) : Fits G d x k :=
  fits_of_repeated h.pass (fun a => pool_cap (h.cap a)) h.repeats

variable [Nonempty I]

theorem Costs.charged (h : Costs G side paint d x z ε) (hg : Host G side paint k)
    (hc : Correct G d) (hx : Fits G d x k) :
    3400 * ((edges G x).card : ℝ) ≤
      charge G d x + 34000 * ones x + 66768 * Fintype.card I +
      200000000 * (Fintype.card B : ℝ)^2 * ε := by
  have hh := sum_le_sum (s := univ) (fun a _ => sum_le_sum (s := univ)
    (fun c _ => h.pair hg.toSparse hg.across a c))
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_const,card_univ,nsmul_eq_mul] at hh
  have he := Nat.cast_le (α := ℝ) |>.mpr (census_pools hg.toSparse hg.half hc hx.pass hx.cap)
  have ht := Nat.cast_le (α := ℝ) |>.mpr (active_all hg.toSparse d x)
  simp only [charge,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at he ht ⊢
  linarith only [hh,he,ht]

theorem Fits.rare (hg : Host G side paint k) (hc : Correct G d)
    (ht : Plenty G x) (hx : Fits G d x k) {P : Bits I → Prop}
    (he : ∀ y, P y → Pass d y ∧ record G side paint d y = record G side paint d x)
    (hp : 0 < bulk (source G) P) :
    (Fintype.card I : ℝ) < amplitude (Fintype.card B) (Fintype.card C) *
      (1 - Real.log (bulk (source G) P)) := by
  by_contra! hh
  obtain ⟨ε,hε,hu⟩ := costs_of_mass hg hc he hp hh
  have hf := hu.charged hg hc hx
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hr := Nat.cast_le (α := ℝ) |>.mpr hx.cost
  have hv := Nat.cast_le (α := ℝ) |>.mpr (show 43 * Fintype.card I +
      10 * ones x ≤ (edges G x).card from ht)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at hr hv
  linarith only [hn,hf,hr,hv,hε]

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
