import Mettapedia.Combinatorics.WitnessRigidity.TallyModes

/-!
# A product lower bound using both derivative and curvature

A square site raises the factor from three to four even though the
extra direction contributes zero to every derivative label. The
directions used for squares may interact with every primary input.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Tally
open Finset Module Cross Cross.Ternary
variable {I Y T : Type*} [AddCommGroup Y] [Module F Y] [Fintype I] [Fintype T]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {c : Word I}

variable [DecidableEq I]

theorem product (d : Y) (g : signs c) (b : I → Bool) (m : I → Mode)
    (distinct : Function.Injective (fun z => jacobian L B c (base c b m z)))
    (hidden : ∀ i, m i = .square → jacobian L B c (spare c b i) = 0)
    (orth : ∀ i j, m i = .square → m j = .square → i ≠ j →
      crossTerm B (spare c b i) (spare c b j) = 0)
    (ind : LinearIndependent F (fun i : Squares m => B (spare c b i) (spare c b i))) :
    let N := (colours d L B).ncard
    let W := ∏ i, rate (m i)
    W ≤ N ^ 2 ∧ W + N ≤ N ^ 2 + 2 ^ Fintype.card (Squares m) := by
  let z : Rows m := fun _ => ⟨(0,0),Or.inl rfl⟩
  have zero : base c b m z = 0 := by simp [base,step,z]
  have size : Fintype.card (Free m z) = Fintype.card (Squares m) := by
    simp [Fintype.card_subtype,Free,available,z,Squares]
  have p := charge d (base c b m) (extra c b m) (legal_rows g b m) distinct
    (fun _ i => hidden _ i.property.1)
    (fun _ i j n => orth _ _ i.property.1 j.property.1 (fun t => n (Subtype.ext t)))
    (fun r => ind.comp (fun i : Free m r => (⟨i.val,i.property.1⟩ : Squares m))
      (fun _ _ h => Subtype.ext (congrArg (fun u : Squares m => u.val) h)))
  intro N W
  unfold W
  rw [← total,← size]
  exact ⟨p.1,p.2 z zero⟩

theorem enough (d : Y) (g : signs c) (b : I → Bool) (m : I → Mode)
    (distinct : Function.Injective (fun z => jacobian L B c (base c b m z)))
    (hidden : ∀ i, m i = .square → jacobian L B c (spare c b i) = 0)
    (orth : ∀ i j, m i = .square → m j = .square → i ≠ j →
      crossTerm B (spare c b i) (spare c b j) = 0)
    (ind : LinearIndependent F (fun i : Squares m => B (spare c b i) (spare c b i)))
    (threshold : 4 ^ Fintype.card I ≤ ∏ i, rate (m i)) :
    2 ^ Fintype.card I ≤ (colours d L B).ncard := by
  have t := threshold.trans (product d g b m distinct hidden orth ind).1
  rw [show (4 : ℕ) = 2 ^ 2 by decide,← pow_mul,mul_comm,pow_mul] at t
  by_contra! a
  exact t.not_gt (Nat.pow_lt_pow_left a (by decide))

theorem squares (d : Y) (g : signs c) (b : I → Bool)
    (primaryInj : Function.Injective (fun r : I → F => jacobian L B c (step c b r 0)))
    (hidden : ∀ i, jacobian L B c (spare c b i) = 0)
    (orth : ∀ i j, i ≠ j → crossTerm B (spare c b i) (spare c b j) = 0)
    (ind : LinearIndependent F (fun i => B (spare c b i) (spare c b i))) :
    2 ^ Fintype.card I ≤ (colours d L B).ncard := by
  let m (_ : I) := Mode.square
  have h (z : Rows m) (i) : (z i).val.2 = 0 :=
    (z i).property.resolve_right (fun k => by cases k.1)
  apply enough d g b m _ (fun i _ => hidden i) (fun i j _ _ => orth i j)
    (ind.comp (fun i : Squares m => i.val) Subtype.val_injective) (by simp [m,rate])
  intro z u e
  have eq (z : Rows m) : base c b m z = step c b (fun i => (z i).val.1) 0 := by
    unfold base
    rw [show (fun i => (z i).val.2) = 0 from funext (h z)]
  dsimp only at e
  rw [eq,eq] at e
  have t := primaryInj e
  exact funext fun i => Subtype.ext (Prod.ext (congrFun t i) ((h z i).trans (h u i).symm))

end Mettapedia.Combinatorics.WitnessRigidity.Tally
