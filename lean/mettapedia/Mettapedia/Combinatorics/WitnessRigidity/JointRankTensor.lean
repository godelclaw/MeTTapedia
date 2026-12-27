import Mettapedia.Combinatorics.WitnessRigidity.SwitchCutBasis
import Mettapedia.Combinatorics.WitnessRigidity.TestTensorRank

/-!
# Rectangular products and rank on independently chosen letters
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.JointRank
open Matrix Finset
open scoped Classical

variable {I A B K : Type*} [Field K] [Fintype A] [Fintype B]

open scoped Kronecker

variable {C D : Type*} [Fintype C] [Fintype D]

theorem repeated (M : Matrix A B K) :
    (M.submatrix (Prod.fst : A × B → A) (Prod.snd : A × B → B)).rank = M.rank :=
  SwitchCut.sample _ _ _ (fun a b _ => ⟨(a,b),rfl⟩) (fun a b _ => ⟨(a,b),rfl⟩)

theorem tensor
    (M : Matrix A B K) (N : Matrix C D K) :
    (M ⊗ₖ N).rank = M.rank * N.rank := by
  let r : (A × B) × (C × D) → A × C := fun x => (x.1.1,x.2.1)
  let c : (A × B) × (C × D) → B × D := fun x => (x.1.2,x.2.2)
  have e := SwitchCut.sample (M ⊗ₖ N) r c
    (fun x y _ => ⟨((x.1,y.1),(x.2,y.2)),rfl⟩)
    (fun x y _ => ⟨((x.1,y.1),(x.2,y.2)),rfl⟩)
  rw [← e,← repeated M,← repeated N,← TestTensor.multiplicative]
  rfl

theorem ones [Nonempty A] [Nonempty B] :
    (Matrix.of fun (_ : A) (_ : B) => (1 : K)).rank = 1 := by
  let M : Matrix Unit Unit K := 1
  obtain ⟨x⟩ := ‹Nonempty A›
  obtain ⟨y⟩ := ‹Nonempty B›
  have e := SwitchCut.sample M (fun _ : A => ()) (fun _ : B => ())
    (fun _ _ _ => ⟨x,rfl⟩) (fun _ _ _ => ⟨y,rfl⟩)
  have E : (Matrix.of fun (_ : A) (_ : B) => (1 : K)) =
      M.submatrix (fun _ => ()) (fun _ => ()) := by ext; simp [M]
  rw [E,e]
  simp [M]

end Mettapedia.Combinatorics.WitnessRigidity.JointRank
