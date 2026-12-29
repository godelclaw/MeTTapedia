import Mettapedia.Combinatorics.WitnessRigidity.AdviceProjection

/-!
# Random or correlated choices of partial selectors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection
open scoped Classical

noncomputable section

variable {X J K A : Type*} [Fintype X] [Fintype A]
variable {s b : ℕ} {u : ℝ} {ν : X → ℝ} {enc : X → Bits J}
variable {ok : A → Bits J → K → Prop}
variable {Q : A → Type} [∀ a, Fintype (Q a)] {M : ∀ a, Machine J (Q a)}
variable {out : ∀ a, Q a → Option K} {law : A → X → ℝ}

/-- A choice may determine both the machine and its correctness relation. -/
structure Ensemble (s : ℕ) (ok : A → Bits J → K → Prop)
    {Q : A → Type} [∀ a, Fintype (Q a)]
    (M : ∀ a, Machine J (Q a)) (out : ∀ a, Q a → Option K) : Prop where
  size : ∀ a, Fintype.card (Q a) ≤ s
  sound : ∀ a, Reliable (M a) (out a) (ok a)

def answered (M : ∀ a, Machine J (Q a)) (out : ∀ a, Q a → Option K)
    (b : ℕ) (enc : X → Bits J) (a : A) (x : X) :=
  Issues (M a) (out a) b (enc x)

def Simultaneous (ν : X → ℝ) (enc : X → Bits J) (ok : A → Bits J → K → Prop)
    (s b : ℕ) (u : ℝ) :=
  ∀ a, AnswerBound ν enc (ok a) s b u

omit [Fintype A] in
theorem Ensemble.price (hs : Ensemble s ok M out) (ht : Simultaneous ν enc ok s b u)
    (a : A) : bulk ν (answered M out b enc a) ≤ u :=
  ht a (Q a) (M a) (out a) (hs.size a) (hs.sound a)

theorem Ensemble.random (hs : Ensemble s ok M out) (ht : Simultaneous ν enc ok s b u)
    (hj : Joint law) (hi : input law = ν)
    (hf : ∀ a x, law a x = choice law a * input law x) :
    success law (answered M out b enc) ≤ u :=
  hj.independent_rate hf (fun a => by rw [hi]; exact hs.price ht a)

theorem Ensemble.worst_case (hs : Ensemble s ok M out)
    (ht : Simultaneous ν enc ok s b u) (hν : Distribution ν)
    {w : A → ℝ} (hw : Distribution w) {p : ℝ}
    (hp : ∀ x, ν x ≠ 0 → p ≤ bulk w (fun a => Issues (M a) (out a) b (enc x))) :
    p ≤ u :=
  averaging hν hw (hs.price ht) hp

theorem Ensemble.information (hs : Ensemble s ok M out)
    (ht : Simultaneous ν enc ok s b u) (hu : 0 < u)
    (hj : Joint law) (hi : input law = ν) :
    success law (answered M out b enc) * (-Real.log u) ≤
      AdviceChannel.information law + Real.binEntropy (success law (answered M out b enc)) := by
  rw [← entropy_eq]
  exact hj.common_rate _ (fun a => by rw [hi,neg_neg,Real.exp_log hu]; exact hs.price ht a)

theorem Ensemble.cover (hs : Ensemble s ok M out)
    (ht : Simultaneous ν enc ok s b u) (hν : Distribution ν) :
    bulk ν (fun x => ∃ a, Issues (M a) (out a) b (enc x)) ≤ Fintype.card A * u := by
  have hh := SkipLaw.cover hν.pos (P := fun x => ∃ a, answered M out b enc a x)
    (f := answered M out b enc) (fun _ _ h => h)
  simpa only [answered,sum_const,card_univ,nsmul_eq_mul] using
    hh.trans (sum_le_sum (s := univ) (fun a _ => hs.price ht a))

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
