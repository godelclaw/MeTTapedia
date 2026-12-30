import Mettapedia.Combinatorics.WitnessRigidity.SpliceBalance
import Mettapedia.Combinatorics.WitnessRigidity.PercentRecord

/-!
# Exponential mass loss at fixed boundaries and fixed local counts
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

variable [Nonempty I]

variable {P : Bits I → Prop}

/-- A sufficiently heavy passing cell supplies all three local prices at once.
This depends only on the observed statistics, with no bound on block duration. -/
theorem costs_on (hg : Host G side paint k) (hc : Corners G d P)
    (he : ∀ y, P y → Pass d y ∧ record G side paint d y = record G side paint d x)
    (hp : 0 < bulk (source G) P)
    (hh : amplitude (Fintype.card B) (Fintype.card C) *
        (1 - Real.log (bulk (source G) P)) ≤ (Fintype.card I : ℝ)) :
    ∃ ε : ℝ, 1000000 * (Fintype.card B : ℝ)^2 * ε ≤ Fintype.card I ∧
      Costs G side paint d x (1 - Real.log (bulk (source G) P)) ε := by
  let δ := bulk (source G) P
  have hl : ∀ i, ¬ G i i := fun i hi => hg.across i i hi rfl
  have hm := source_law hg.sym hl
  have hu : δ ≤ 1 := (sum_le_sum (s := univ) (fun y _ => keep_le hm.pos P y)).trans_eq hm.total
  have hz : 1 ≤ 1 - Real.log δ := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < δ from hp),hu]
  obtain ⟨ε,θ,hε,hc',hz',hf,h₁,h₂,h₃⟩ := scale Fintype.card_pos hz hh
  refine ⟨ε,hf,?_⟩
  have hA (a c : B) (t : Bool) (y) (hy : P y) :=
    arm_profile hg.across (he _ hy).1 (he _ hy).2 a c t
  refine ⟨le_trans zero_le_one hz,hε,hc',hz',?_,?_,?_⟩
  · intro a c hn j
    exact crossing_on hc (hg.classes j) hg.sym hl hn
      (fun y hy => edge_profile (he y hy).1 (he y hy).2 a c j) hp
  · intro a c hn t
    have hu := skipped_on hc hg.across hg.sym hn (hA a c t) hp
    dsimp only [δ]
    linarith only [hu]
  · intro a c _ t
    have hw := SpliceMasks.shared_price (d := d) (a := a) (c := c) (t := t)
      hg.across hg.sym hp h₂
      (r := onSide side t x (shared d a c x)) (e := idle G side t x (shared d a c x))
      (fun y hy => ⟨(hA a c t y hy).active,(hA a c t y hy).live⟩)
    dsimp only [δ] at h₃ ⊢
    apply le_of_mul_le_mul_left _ h₁
    linarith only [hw,h₃]

theorem costs_of_mass (hg : Host G side paint k) (hc : Correct G d)
    (he : ∀ y, P y → Pass d y ∧ record G side paint d y = record G side paint d x)
    (hp : 0 < bulk (source G) P)
    (hh : amplitude (Fintype.card B) (Fintype.card C) *
        (1 - Real.log (bulk (source G) P)) ≤ (Fintype.card I : ℝ)) :
    ∃ ε : ℝ, 1000000 * (Fintype.card B : ℝ)^2 * ε ≤ Fintype.card I ∧
      Costs G side paint d x (1 - Real.log (bulk (source G) P)) ε :=
  costs_on hg (corners hc _) he hp hh

/-- No single record can carry a large fraction of the original law. -/
theorem rare_record (hg : Host G side paint k) (hc : Correct G d)
    (ht : Plenty G x) (hx : Allowance d x k)
    (he : ∀ y, P y → Pass d y ∧ record G side paint d y = record G side paint d x)
    (hp : 0 < bulk (source G) P) :
    (Fintype.card I : ℝ) < amplitude (Fintype.card B) (Fintype.card C) *
      (1 - Real.log (bulk (source G) P)) := by
  by_contra! hh
  obtain ⟨ε,hε,hu⟩ := costs_of_mass hg hc he hp hh
  exact hu.surplus hg hc hx ht hε

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
