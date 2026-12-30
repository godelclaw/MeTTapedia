import Mettapedia.Combinatorics.WitnessRigidity.PercentCharge

/-!
# An exponential bound on any part of the distribution covered by inexpensive histories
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

variable [Nonempty I] {Y : Type*} [Fintype Y]

/-- Every event on plentiful words that admits a cheap passing history
has small mass if there are few control records. -/
theorem mass_bound_on {S : Y → Bits I → Prop} (hg : Host G side paint k) {P : Bits I → Prop}
    {blocks : Y → B → Block I} (hc : ∀ y, Corners G (blocks y) (S y))
    (hb : ∀ x, Legal G x → P x → Plenty G x ∧ ∃ y, S y x ∧ Fits G (blocks y) x k) :
    bulk (source G) P ≤ Fintype.card Y *
      ((Fintype.card I : ℝ) + 1)^fields (Fintype.card B) (Fintype.card C) *
      Real.exp (1 - (Fintype.card I : ℝ) / amplitude (Fintype.card B) (Fintype.card C)) := by
  let A : ℝ := amplitude (Fintype.card B) (Fintype.card C)
  have hA : 0 < A := by unfold A; exact_mod_cast amplitude_pos _ _
  let f := fun (y : Y × Record (Fintype.card I) B C) x =>
    S y.1 x ∧ Plenty G x ∧ Fits G (blocks y.1) x k ∧ record G side paint (blocks y.1) x = y.2
  have hp := source_law hg.sym (fun i hi => hg.across i i hi rfl)
  have hn := cover hp.pos (P := P) (f := f) (by
    intro x hx ht
    obtain ⟨hl,y,hs,hy⟩ := hb x (hp.support hx).1 ht
    exact ⟨(y,record G side paint (blocks y) x),hs,hl,hy,rfl⟩)
  have ht (y : Y × Record (Fintype.card I) B C) :
      bulk (source G) (f y) ≤ Real.exp (1 - (Fintype.card I : ℝ) / A) := by
    rcases le_or_gt (bulk (source G) (f y)) 0 with hz|hz
    · exact hz.trans (Real.exp_pos _).le
    obtain ⟨x,_,hs,ht,hx,he⟩ := from_bulk hz
    have hh := hx.rare_on hg ((hc y.1).restrict (R := f y) (fun _ hu => hu.1))
      ((hc y.1).pinned hs hx.pass) ht
      (fun u hu => ⟨hu.2.2.1.pass,hu.2.2.2.trans he.symm⟩) hz
    have hu := (div_lt_iff₀' hA).mpr hh
    exact (Real.log_le_iff_le_exp hz).mp (by linarith only [hu])
  have he := hn.trans (sum_le_sum (s := univ) (fun y _ => ht y))
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,record_count,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,A] using he

theorem mass_bound (hg : Host G side paint k) {P : Bits I → Prop}
    {blocks : Y → B → Block I} (hc : ∀ y, Correct G (blocks y))
    (hb : ∀ x, Legal G x → P x → Plenty G x ∧ ∃ y, Fits G (blocks y) x k) :
    bulk (source G) P ≤ Fintype.card Y *
      ((Fintype.card I : ℝ) + 1)^fields (Fintype.card B) (Fintype.card C) *
      Real.exp (1 - (Fintype.card I : ℝ) / amplitude (Fintype.card B) (Fintype.card C)) :=
  mass_bound_on (S := fun _ _ => True) hg (fun y => corners (hc y) _) (by
    intro x hx ht
    obtain ⟨hl,y,hy⟩ := hb x hx ht
    exact ⟨hl,y,trivial,hy⟩)

variable [Nonempty Y]

theorem paid_capacity_on {S : Y → Bits I → Prop} (hg : Host G side paint k) {P : Bits I → Prop}
    (hp : 0 < bulk (source G) P) {blocks : Y → B → Block I}
    (hc : ∀ y, Corners G (blocks y) (S y))
    (hb : ∀ x, Legal G x → P x → Plenty G x ∧ ∃ y, S y x ∧ Fits G (blocks y) x k) :
    (Fintype.card I : ℝ) ≤ amplitude (Fintype.card B) (Fintype.card C) *
      (1 - Real.log (bulk (source G) P) + Real.log (Fintype.card Y) +
        fields (Fintype.card B) (Fintype.card C) * Real.log (Fintype.card I + 1)) := by
  have hY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hu := Real.log_le_log hp (mass_bound_on hg hc hb)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
    Real.log_mul hY.ne' (by positivity),Real.log_pow] at hu
  have hA : (0:ℝ) < amplitude (Fintype.card B) (Fintype.card C) := by
    exact_mod_cast amplitude_pos _ _
  apply (div_le_iff₀' hA).mp
  linarith only [hu]

theorem paid_capacity (hg : Host G side paint k) {P : Bits I → Prop}
    (hp : 0 < bulk (source G) P) {blocks : Y → B → Block I}
    (hc : ∀ y, Correct G (blocks y))
    (hb : ∀ x, Legal G x → P x → Plenty G x ∧ ∃ y, Fits G (blocks y) x k) :
    (Fintype.card I : ℝ) ≤ amplitude (Fintype.card B) (Fintype.card C) *
      (1 - Real.log (bulk (source G) P) + Real.log (Fintype.card Y) +
        fields (Fintype.card B) (Fintype.card C) * Real.log (Fintype.card I + 1)) :=
  paid_capacity_on (S := fun _ _ => True) hg hp (fun y => corners (hc y) _) (by
    intro x hx ht
    obtain ⟨hl,y,hy⟩ := hb x hx ht
    exact ⟨hl,y,trivial,hy⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
