import Mettapedia.Combinatorics.WitnessRigidity.ProbePullback

/-!
# Recovering the full history and transporting terminal costs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
open Finset CrossRead SkipProgram Silent
open scoped Classical

noncomputable section

namespace Wiring

variable {I J Q : Type*} [Fintype Q] {p : Wiring I J} {M : Machine J Q}
variable {x : Bits I} {s u z : Q} {h : List I} {r : ℕ}

theorem prefix_fixed (e : p.endpoint M s = some u) {l : List J}
    (hl : Halt M (p.bit x) u l z) :
    ∃ k, Halt M (p.bit x) s k z ∧ p.trace k = p.trace l := by
  obtain ⟨_,he⟩ := front_iff.mp e
  clear e
  induction he with
  | stop => exact ⟨_,hl,rfl⟩
  | @step a b c n ha _ ih =>
    obtain ⟨k,hk,hk'⟩ := ih hl
    cases ea : M.query a with
    | none => simp [advance,ea] at ha
    | some j =>
      cases ej : p.tap j with
      | some i => simp [advance,ea,ej] at ha
      | none =>
        have hb : M.next a (p.bit x j) = b := by simpa [advance,ea,ej,bit] using ha
        refine ⟨j::k,.ask ea (by rwa [hb]),?_⟩
        simpa [trace,ej] using hk'

theorem backwards (r : p.Reports M x s h z) :
    ∃ l, Halt M (p.bit x) s l z ∧ p.trace l = h := by
  obtain ⟨t,ht,he⟩ := r
  induction ht with
  | stop hq =>
    exact prefix_fixed he (.stop ((terminal_iff he).mp hq))
  | @ask a i l b hq _ ih =>
    obtain ⟨k,hk,hk'⟩ := ih he
    cases ea : p.endpoint M a with
    | none => simp [pull,ea] at hq
    | some v =>
      cases ev : M.query v with
      | none => simp [pull,ea,ev] at hq
      | some j =>
        obtain ⟨i',hj⟩ := visible ea ev
        obtain ⟨hi,hn⟩ := variable_step ea ev hj x
        obtain rfl := Option.some.inj (hq.symm.trans hi)
        rw [hn] at hk
        obtain ⟨k',hk'',he'⟩ := prefix_fixed ea (.ask ev hk)
        have eq : p.trace (j :: k) = i :: p.trace k := by simp [trace,hj]
        exact ⟨k',hk'',by rw [he',eq,hk']⟩

theorem reports_iff :
    p.Reports M x s h z ↔ ∃ l, Halt M (p.bit x) s l z ∧ p.trace l = h := by
  refine ⟨backwards,?_⟩
  rintro ⟨l,hl,rfl⟩
  exact forward hl

/-- This describes the exact set of budgets for the translated computation. -/
theorem cost_iff :
    Within (p.pull M) x s r ↔
      ∃ l z, Halt M (p.bit x) s l z ∧ M.final z ∧
        repeats l + p.duplicates l.toFinset ≤ r + repeats (p.silent l) := by
  rw [within_iff]
  constructor
  · rintro ⟨h,t,ht,⟨z,he,hz⟩,hr⟩
    obtain ⟨l,hl,rfl⟩ := backwards (show p.Reports M x s h z from ⟨t,ht,he⟩)
    exact ⟨l,z,hl,hz,by rw [← p.conservation]; exact Nat.add_le_add_right hr _⟩
  · rintro ⟨l,z,hl,hz,hr⟩
    obtain ⟨t,ht,he⟩ := forward hl
    rw [← p.conservation] at hr
    exact ⟨_,t,ht,⟨z,he,hz⟩,Nat.le_of_add_le_add_right hr⟩

theorem reflects (hb : Within (p.pull M) x s r) :
    ∃ t, accept M (run M (p.bit x) s t) := by
  obtain ⟨l,z,hl,hf,_⟩ := cost_iff.mp hb
  exact ⟨l.length,by rw [hl.runs.1]; exact ⟨hl.terminal,hf⟩⟩

theorem transfers {u : Finset J} (hb : Within M (p.bit x) s r)
    (hu : ∀ l z, Halt M (p.bit x) s l z → l.toFinset ⊆ u) :
    Within (p.pull M) x s (r + p.duplicates u) := by
  obtain ⟨l,z,hl,hf,hr⟩ := within_iff.mp hb
  exact cost_iff.mpr ⟨l,z,hl,hf,(Nat.add_le_add hr (p.duplicates_mono (hu l z hl))).trans
    (Nat.le_add_right _ _)⟩

theorem budget [Fintype J] (hb : Within M (p.bit x) s r) :
    Within (p.pull M) x s (r + p.duplicates univ) :=
  transfers hb (fun _ _ _ => subset_univ _)

theorem lossless [Fintype J] (hp : p.Separate univ) (hb : Within M (p.bit x) s r) :
    Within (p.pull M) x s r := by
  simpa [(p.duplicates_zero univ).mpr hp] using budget hb

end Wiring

end

end Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
