import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeMixed

/-!
# Extending a test on the three anchors to all sign centres
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe
variable {I Y : Type*} [DecidableEq I] [Fintype I] [AddCommGroup Y] [Module F Y]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {x : Word I} {i j : I}

theorem supported (L : Word I →ₗ[F] Y) (i : I)
    (h : ∀ j, j ≠ i → L (horizontal j) = 0 ∧ L (upright j) = 0)
    {w : Word I} (e : w i = 0) : L w = 0 := by
  have u : w = ∑ j, Detach.slot j ((w j).1 + (w j).2,(w j).1) := by
    funext j
    simp [Detach.slot,Finset.sum_apply,Pi.single_apply]
  rw [u,map_sum]
  apply sum_eq_zero
  intro j _
  by_cases n : j = i
  · simp [n,e,Detach.slot_eq]
  simp [Detach.slot_eq,(h _ n).1,(h _ n).2]

theorem Pass.local_derivative (p : Pass L B)
    (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (x : Word I) (i : I) (b : Bool) :
    jacobian L B x (axis i b) = jacobian L B (anchor (x i)) (axis i b) := by
  let c : Word I := anchor (x i)
  let w := x-c
  have e : w i = 0 := by simp [w,c,anchor]
  have v : crossTerm B w (axis i b) = 0 := by
    change (B.flip (axis i b) + B (axis i b)) w = 0
    refine supported _ i ?_ e
    intro j n
    change crossTerm B (horizontal j) (axis i b) = 0 ∧ crossTerm B (upright j) (axis i b) = 0
    cases b
    · exact ⟨p.one sep n.symm,p.vertical_pair n⟩
    exact ⟨p.two sep n.symm,by simpa only [crossTerm,axis,↓reduceIte,add_comm] using p.one sep n⟩
  have r : c + w = x := by simp [w]
  have a := jac_add L B c w (axis i b)
  rw [r,v,add_zero] at a
  exact a

theorem Pass.everywhere (p : Pass L B)
    (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y) :
    Ternary.quiet L B := by
  intro c s i
  have v : D L B c i = D L B (anchor (c i)) i := p.local_derivative sep c i false
  have h : jacobian L B c (horizontal i) = jacobian L B (anchor (c i)) (horizontal i) :=
    p.local_derivative sep c i true
  have g : A L B c i = A L B (anchor (c i)) i := by
    have r : ray c i = ((c i).1+(c i).2) • horizontal i + (c i).1 • upright i := by
      rw [← Detach.slot_eq i ((c i).1+(c i).2,(c i).1)]
      simp [ray,Detach.slot]
    change jacobian L B c (ray c i) = jacobian L B (anchor (c i)) (ray c i)
    change jacobian L B c (upright i) = jacobian L B _ (upright i) at v
    rw [r,map_add,map_add,map_smul,map_smul,map_smul,map_smul,h,v]
  change D L B c i = 0 ∨ A L B c i = 0
  rw [v,g]
  by_contra! e
  exact p.constant _ (s i) i e

theorem flags (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y) :
    Test d L B ↔ Pass L B := by
  constructor
  · intro p
    have t (c : Word I) (s : signs c) (i : I) : ¬active L B i c :=
      fun h => (SignRank.quiet p i c s).elim h.1 h.2
    exact ⟨fun _ n => t _ (fun _ => n),fun _ h j u => t _ (rise_signs h.sign j u),
      fun _ h _ => t _ (stays _ h.sign)⟩
  exact fun p => ⟨sep,SignRank.rank_of_quiet (p.everywhere sep)⟩

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
