import Mettapedia.Combinatorics.WitnessRigidity.ParityRules

/-!
# Sharp direct products for affine ternary readers

Each output may use every raw input bit. The theorem applies to
any subset of outputs, leaving the other input blocks free.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

open Interpolation

variable {B L : Type*} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]

def predict (A : B → L → B → F) (z : B → F) (b : B) (x : B → L → Bool) :=
  reader A z x b

def restrictOut (S : Finset B) := LinearMap.funLeft F F (Subtype.val : S → B)

def cut (S : Finset B) (A : B → L → B → F) (b : B) (j : L) := restrictOut S (A b j)

noncomputable def share (S : Finset B) (A : B → L → B → F) (z : B → F) :=
  𝔼 x, hit (agrees S (predict A z) x)

variable (S : Finset B) (A : B → L → B → F) (z : B → F)

def program (i : B) : Rule (space B L) where
  offset := z i
  term b := ⟨asRule L (fun j => A b j i),_,rfl⟩

omit [DecidableEq B] [DecidableEq L] in
theorem program_value (i : B) (x : B → L → Bool) :
    (program A z i).eval x = predict A z i x := by
  simp [program,Rule.eval,asRule,signedSum,predict,reader,Finset.sum_apply]

theorem share_prob : share S A z = prob (goals B L) (program A z) S := by
  unfold share prob correct agrees
  simp_rw [program_value]
  rfl

theorem projection_bound (many : 8 ≤ Fintype.card L) : share S A z ≤ (1/2 : ℝ)^#S := by
  rw [share_prob]
  exact half_bound (block_limit B many) _ _

theorem direct_product (many : 8 ≤ Fintype.card L) :
    (𝔼 x, hit ((fun b => signedParity (x b)) = reader A z x)) ≤
      (1/2 : ℝ)^Fintype.card B := by
  have h := projection_bound univ A z many
  simpa only [share,agrees,predict,mem_univ,forall_const,card_univ,funext_iff] using h

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
