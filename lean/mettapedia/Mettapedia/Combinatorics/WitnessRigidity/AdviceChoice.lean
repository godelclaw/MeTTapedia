import Mettapedia.Combinatorics.WitnessRigidity.AdviceHosts

/-!
# The cost of choosing a small sound decision program
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {G : I → I → Prop} {D : ℕ} {μ : Bits I → ℝ}
variable {A : Type*} [Fintype A] {J : A → Bits I → ℝ} {E : A → Bits I → Prop}
variable {Q : A → Type} [∀ a, Fintype (Q a)] {M : ∀ a, Machine I (Q a)}

/-- Each component is sound on every input, regardless of how it was
selected. On the specified success event it accepts within budget. -/
structure Portfolio (G : I → I → Prop) (D : ℕ) {Q : A → Type} [∀ a, Fintype (Q a)]
    (M : ∀ a, Machine I (Q a)) (E : A → Bits I → Prop) : Prop where
  size : ∀ a, Fintype.card (Q a) ≤ 2^(Fintype.card I / D)
  sound : ∀ a, SoundRun G (M a)
  cheap : ∀ a x, Legal G x → E a x → Replication.Within (M a) x (Fintype.card I / 95)

omit [Fintype A] in
theorem Portfolio.price (hp : Portfolio G D M E) (hg : Resistant D G μ)
    (a : A) : bulk μ (E a) ≤ Real.exp (-(Fintype.card I : ℝ) / D) := by
  apply le_trans _ (hg.small (Q a) (M a) (hp.size a) (hp.sound a))
  exact bulk_mono hg.pos fun x hx => hp.cheap a x (hg.legal hx)

theorem Portfolio.information (hp : Portfolio G D M E) (hg : Resistant D G μ)
    (hj : Joint J) (hi : input J = μ) :
    success J E * ((Fintype.card I : ℝ) / D) ≤
      AdviceChannel.information J + Real.binEntropy (success J E) := by
  rw [← entropy_eq]
  exact hj.common_rate _ (fun a => by rw [hi,← neg_div]; exact hp.price hg a)

theorem Portfolio.certain (hp : Portfolio G D M E) (hg : Resistant D G μ)
    (hj : Joint J) (hi : input J = μ) (hc : success J E = 1) :
    (Fintype.card I : ℝ) / D ≤ AdviceChannel.information J :=
  hj.certain E (fun a => by rw [hi,← neg_div]; exact hp.price hg a) hc

theorem Portfolio.advice (hp : Portfolio G D M E) (hg : Resistant D G μ)
    (hj : Joint J) (hi : input J = μ) :
    success J E * ((Fintype.card I : ℝ) / D) ≤ Real.log (Fintype.card A) + Real.log 2 :=
  (hp.information hg hj hi).trans (add_le_add hj.info_le_log Real.binEntropy_le_log_two)

theorem Portfolio.random (hp : Portfolio G D M E) (hg : Resistant D G μ)
    (hj : Joint J) (hi : input J = μ)
    (hf : ∀ a x, J a x = choice J a * input J x) :
    success J E ≤ Real.exp (-(Fintype.card I : ℝ) / D) :=
  hj.independent_rate hf (fun a => by rw [hi]; exact hp.price hg a)

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
