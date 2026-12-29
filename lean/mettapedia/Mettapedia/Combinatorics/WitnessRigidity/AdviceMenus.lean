import Mettapedia.Combinatorics.WitnessRigidity.AdviceUniform
import Mettapedia.Combinatorics.WitnessRigidity.AdviceTemplate

/-!
# Fixed menus and lotteries on arbitrary filter lists
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection Isolation LabelCover
open scoped Classical

noncomputable section

variable {I : Type} {J K L Y : Type*} [Fintype I] [Fintype J] [Fintype Y]
variable {p : Wiring I J} {T : I → Finset L} {dom : Bits J → Prop}
variable {sat : Bits J → Bits Y → Prop} {F : K → Finset (Bits Y)}
variable {G : I → I → Prop} {μ : Bits I → ℝ} {D : ℕ}

structure UniqueLaw (ν : Bits J → ℝ) (dom : Bits J → Prop)
    (sat : Bits J → Bits Y → Prop) : Prop extends Distribution ν where
  unique : ∀ z, ν z ≠ 0 → dom z ∧ ∃! y, sat z y

omit [Fintype I] [Fintype Y] in
theorem Template.only {g : Bits Y → L} {d : Bits Y} (h : Template T dom sat g d p)
    (ht : Represents T (Legal G)) {x : Bits I} (hx : Legal G x) :
    dom (p.bit x) ∧ ∃! y, sat (p.bit x) y := by
  refine ⟨(h.represents x).1,?_⟩
  rw [(h.represents x).2]
  exact ⟨d,Or.inl rfl,fun _ hy => (extend_alone d g ((ht x).mp hx) _).mp hy⟩

def tail (v D : ℕ) := Real.exp (-(v : ℝ) / D)

theorem tail_le (v D : ℕ) : tail v D ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  rw [neg_div]
  exact neg_nonpos.mpr (by positivity)

def mixed (v D k q n : ℕ) := tail v D + (1-tail v D) * loss k q n

variable [AddCommGroup L] [Fintype L]

/-- The order of choices is graph, distribution, then any list and its own
program. The distribution is on the physical input alone. -/
theorem universal (hg : Resistant D G μ) (ht : Represents T (Legal G))
    (he : Encodes T dom sat) (hq : 2 ≤ Fintype.card L) :
    ∃ ν, UniqueLaw ν dom sat ∧
      ∀ (K : Type) [Fintype K] (F : K → Finset (Bits Y)),
        AnswerBound ν id (Allowed dom sat F) (2^(Fintype.card I/D)) (Fintype.card I/95)
          (mixed (Fintype.card I) D (Fintype.card K) (Fintype.card L) (Fintype.card Y)) := by
  let Ω := Seed Y L × Bits Y
  have hh (w : Ω) : ∃ p, Template T dom sat (label w.1) w.2 p := by
    obtain ⟨p,hp,ht'⟩ := he w.1 w.2
    exact ⟨p,hp,ht'⟩
  choose p hp using hh
  let enc := fun w => (p w).bit
  refine ⟨lottery (flat Ω) μ enc,⟨lottery_law (flat_law Ω) hg.toDistribution enc,?_⟩,?_⟩
  · intro z hz
    obtain ⟨w,x,hx,rfl⟩ := lottery_support hg.toDistribution hz
    exact (hp w).only ht (hg.legal hx)
  intro K _ F
  exact AnswerBound.lottery (flat_law Ω) hg.toDistribution
    (fun w => Complete (label w.1) F w.2) (tail_le _ _) (affine_loss hq F)
    (fun w hw => (hp w).rare ht hg hw)

theorem fixed [Fintype K] (hg : Resistant D G μ) (ht : Represents T (Legal G))
    (he : Encodes T dom sat) (hq : 2 ≤ Fintype.card L) (F : K → Finset (Bits Y))
    (hk : Fintype.card K * Fintype.card L * (Fintype.card L - 1) < 2^Fintype.card Y) :
    ∃ ν, UniqueLaw ν dom sat ∧ AnswerBound ν id (Allowed dom sat F)
      (2^(Fintype.card I/D)) (Fintype.card I/95) (tail (Fintype.card I) D) := by
  obtain ⟨w,d,hc⟩ := affine_complete F hq hk
  obtain ⟨p,hp,hw⟩ := he w d
  have h : Template T dom sat (label w) d p := ⟨hp,hw⟩
  refine ⟨observe μ p.bit,⟨observed hg.toDistribution _,?_⟩,(h.rare ht hg hc).observe⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := observed_support hg.toDistribution hz
  exact h.only ht (hg.legal hx)

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
