import Mettapedia.Combinatorics.WitnessRigidity.LabelLookup
import Mettapedia.Combinatorics.WitnessRigidity.AdviceMenus

/-!
# Visible input laws parametrized by the expected number of bad deletions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection Isolation LabelCover
open scoped Classical

noncomputable section

variable {I : Type} {J K L Y : Type*} [Fintype I] [Fintype J] [Fintype Y]
variable {p : Wiring I J} {T : I → Finset L} {dom : Bits J → Prop}
variable {sat : Bits J → Bits Y → Prop} {F : K → Finset (Bits Y)}
variable {G : I → I → Prop} {μ : Bits I → ℝ} {D : ℕ}

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Fintype L] {g : Ω → Bits Y → L} {c : ℕ}

def Realizes (g : Ω → Bits Y → L) (T : I → Finset L)
    (dom : Bits J → Prop) (sat : Bits J → Bits Y → Prop) :=
  ∀ w d, ∃ p, Template T dom sat (g w) d p

def risk (v D k c n : ℕ) :=
  tail v D + (1-tail v D) * (((k*c : ℕ) : ℝ) / 2^n)

def Laws (dom : Bits J → Prop) (sat : Bits J → Bits Y → Prop) (v D c : ℕ) :=
  (∃ ν, UniqueLaw ν dom sat ∧
    ∀ (K : Type) [Fintype K] (F : K → Finset (Bits Y)),
      AnswerBound ν id (Allowed dom sat F) (2^(v/D)) (v/95)
        (risk v D (Fintype.card K) c (Fintype.card Y))) ∧
  ∀ (K : Type) [Fintype K] (F : K → Finset (Bits Y)), Fintype.card K * c < 2^Fintype.card Y →
    ∃ ν, UniqueLaw ν dom sat ∧ AnswerBound ν id (Allowed dom sat F) (2^(v/D)) (v/95) (tail v D)

theorem deletion_probability [Fintype K] (h : DeletionBound g c) (F : K → Finset (Bits Y)) :
    bulk (flat (Ω × Bits Y)) (fun w => ¬ Complete (g w.1) F w.2) ≤
      ((Fintype.card K * c : ℕ) : ℝ) / 2^Fintype.card Y := by
  have ho : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have he : Fintype.card (Bits Y) = 2^Fintype.card Y := by simp [Bits]
  rw [flat_bulk,Fintype.card_prod,he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ ho,mul_comm _ (Fintype.card Ω : ℝ)]
  exact_mod_cast h.loss F

theorem Realizes.laws (he : Realizes g T dom sat) (h : DeletionBound g c)
    (hg : Resistant D G μ) (ht : Represents T (Legal G)) :
    Laws dom sat (Fintype.card I) D c := by
  choose p hp using he
  constructor
  · let enc (w : Ω × Bits Y) := (p w.1 w.2).bit
    refine ⟨lottery (flat _) μ enc,⟨lottery_law (flat_law _) hg.toDistribution enc,?_⟩,?_⟩
    · intro z hz
      obtain ⟨w,x,hx,rfl⟩ := lottery_support hg.toDistribution hz
      exact (hp w.1 w.2).only ht (hg.legal hx)
    intro K _ F
    exact AnswerBound.lottery (flat_law _) hg.toDistribution
      (fun w => Complete (g w.1) F w.2) (tail_le _ _) (deletion_probability h F)
      (fun w hw => (hp w.1 w.2).rare ht hg hw)
  intro K _ F hk
  obtain ⟨w,d,hc⟩ := h.exists_complete F (by simpa [Bits] using hk)
  refine ⟨observe μ (p w d).bit,⟨observed hg.toDistribution _,?_⟩,((hp w d).rare ht hg hc).observe⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := observed_support hg.toDistribution hz
  exact (hp w d).only ht (hg.legal hx)

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
