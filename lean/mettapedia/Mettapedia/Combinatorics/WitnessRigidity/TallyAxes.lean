import Mettapedia.Combinatorics.WitnessRigidity.TallyReflection

/-!
# Crossing two legal lines in each letter

All ternary multiples of either axis give legal reflected endpoints.
Choose a primary axis per site. The second may be used wherever the
primary coefficient vanishes.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Tally
open Finset Module Cross Cross.Ternary
variable {I Y T : Type*} [AddCommGroup Y] [Module F Y] [Fintype I] [Fintype T]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {c : Word I}

variable [DecidableEq I]

def dir (c : Word I) (b : Bool) (i : I) : Word I :=
  Pi.single i (if b then c i else (1,-1))

def step (c : Word I) (b : I → Bool) (r s : I → F) : Word I :=
  ∑ i, (r i • dir c (b i) i + s i • dir c (!(b i)) i)

theorem site (c : Word I) (b : I → Bool) (r s : I → F) (i : I) :
    step c b r s i = r i • (if b i then c i else (1,-1)) +
      s i • (if !(b i) then c i else (1,-1)) := by
  rw [step,Finset.sum_apply,sum_eq_single i]
  · simp [dir]
  · intro j _ n
    simp [dir,Ne.symm n]
  · simp

theorem ends (g : signs c) (b : I → Bool) (r s : I → F) (a : ∀ i, r i = 0 ∨ s i = 0) :
    legal (c+step c b r s) ∧ legal (c-step c b r s) := by
  have one (i : I) (x y : F) (zero : x = 0 ∨ y = 0) :
      let u := x • c i + y • ((1,-1) : F × F)
      (c i+u ≠ (1,2) ∧ c i+u ≠ (2,1)) ∧ (c i-u ≠ (1,2) ∧ c i-u ≠ (2,1)) := by
    obtain ⟨p,q⟩ := letter (c i) x y (g i)
    dsimp only
    rw [p,q]
    rcases zero with t|t
    · simp [t]
    · simp [t]
  have two (i : I) :
      (c i+step c b r s i ≠ (1,2) ∧ c i+step c b r s i ≠ (2,1)) ∧
        (c i-step c b r s i ≠ (1,2) ∧ c i-step c b r s i ≠ (2,1)) := by
    rw [site]
    cases e : b i
    · simpa only [Bool.not_false,Bool.false_eq_true,↓reduceIte,add_comm]
        using one i (s i) (r i) (a i).symm
    · exact one i (r i) (s i) (a i)
  exact ⟨fun i => (two i).1,fun i => (two i).2⟩

theorem primary (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y) (g : signs c) :
    ∃ b, Function.Injective (fun r : I → F => jacobian L B c (step c b r 0)) := by
  let J := (jacobian L B c).rangeRestrict
  obtain ⟨b,h⟩ := transversal (sound d L B sep c g)
  have e (r : I → F) : Fintype.linearCombination F (select b (radial J c) (vertical J)) r =
      J (step c b r 0) := by
    rw [step,map_sum,Fintype.linearCombination_apply]
    apply sum_congr rfl
    intro i _
    cases t : b i <;> simp [select,t,dir,radial,vertical]
  refine ⟨b,fun x y p => h.fintypeLinearCombination_injective ?_⟩
  rw [e,e]
  exact Subtype.ext p

end Mettapedia.Combinatorics.WitnessRigidity.Tally
