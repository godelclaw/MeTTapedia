import Mettapedia.Combinatorics.WitnessRigidity.AdviceReserve

/-!
# Recovering deterministic lower bounds from visible distributions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection Isolation
open scoped Classical

noncomputable section

variable {J K Y : Type*} [Fintype J] [Fintype Y] {Q : Type}
variable {dom : Bits J → Prop} {sat : Bits J → Bits Y → Prop}
variable {M : Machine J Q} {out : Q → K} {F : K → Finset (Bits Y)}
variable {r v D c : ℕ}

omit [Fintype J] [Fintype Y] in
theorem guaranteed (hs : Replication.Solves M out dom sat F r) :
    Reliable M (some ∘ out) (Allowed dom sat F) := by
  intro z l t k h he hp
  obtain ⟨l',u,hu,ho,_⟩ := hs z hp.1 hp.2
  obtain ⟨_,rfl⟩ := h.unique hu
  rw [← Option.some.inj he]
  exact ho

omit [Fintype Y] in
theorem always_issues (hs : Replication.Solves M out dom sat F r)
    {ν : Bits J → ℝ} (hν : UniqueLaw ν dom sat) :
    bulk ν (Issues M (some ∘ out) r ∘ id) = 1 := by
  rw [← hν.total]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : ν z = 0
  · simp [keep,hz]
  obtain ⟨hd,hh⟩ := hν.unique z hz
  obtain ⟨l,t,h,_,hr⟩ := hs z hd hh.exists
  have he : Issues M (some ∘ out) r z := ⟨l,t,out t,h,rfl,hr⟩
  simp [keep,he]

theorem Laws.lower {K : Type} [Fintype K] [Fintype Q] (h : Laws dom sat v D c)
    (hv : 0 < v) (hd : 0 < D) {F : K → Finset (Bits Y)} {out : Q → K}
    (hk : Fintype.card K * c < 2^Fintype.card Y)
    (hs : Replication.Solves M out dom sat F (v/95)) :
    2^(v/D) < Fintype.card Q := by
  obtain ⟨ν,hν,hb⟩ := h.2 K F hk
  by_contra! hq
  have he := hb Q M _ hq (guaranteed hs)
  rw [always_issues hs hν] at he
  have ht : tail v D < 1 := by
    apply Real.exp_lt_one_iff.mpr
    rw [neg_div]
    exact neg_neg_of_pos (by positivity)
  exact (not_lt_of_ge he) ht

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
