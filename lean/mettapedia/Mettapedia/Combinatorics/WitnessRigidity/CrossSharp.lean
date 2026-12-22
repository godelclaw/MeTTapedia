import Mettapedia.Combinatorics.WitnessRigidity.CrossCube
import Mettapedia.Combinatorics.WitnessRigidity.CrossPartner

/-!
# Sharp lower bound and a necessary local obstruction

For a deficient image there must be a sign centre of excess Jacobian
rank or a pair with equal radial columns and proportional vertical
columns, all four nonzero. No output dimension bound is assumed.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Cross.Ternary
open Finset Module
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]

variable [Fintype I] {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}

theorem sharp (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (q : quiet L B) :
    2 ^ Fintype.card I ≤ (eval d L B '' {x | legal x}).ncard := by
  let c : Word I := fun _ => (0,1)
  have s : signs c := by intro i; simp [c]
  obtain ⟨b,h⟩ := transversal (sound d L B sep c s)
  apply cube d L B c (fun i => axis i (b i)) _ (fun _ _ n => axes sep q n _ _) (allowed b)
  let J := (jacobian L B c).rangeRestrict
  have eq : (fun i => J (axis i (b i))) = select b (radial J c) (vertical J) := by
    funext i
    cases t : b i <;> simp [select,axis,t,horizontal,upright,radial,vertical,c]
  rw [← eq] at h
  exact h

def paired (J : Word I →ₗ[F] Y) (c : Word I) :=
  ∃ i j : I, j ≠ i ∧ radial J c i ≠ 0 ∧ vertical J i ≠ 0 ∧
    radial J c j = radial J c i ∧ ∃ t : F, t ≠ 0 ∧ vertical J j = t • vertical J i

theorem obstruction (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (few : (eval d L B '' {x | legal x}).ncard < 2 ^ Fintype.card I) :
    ∃ c, signs c ∧
      (Fintype.card I < finrank F (jacobian L B c).range ∨ paired (jacobian L B c) c) := by
  have n : ¬quiet L B := fun q => (sharp sep q).not_gt few
  unfold quiet at n
  push Not at n
  obtain ⟨c,s,i,v,r⟩ := n
  refine ⟨c,s,or_iff_not_imp_left.mpr fun k => ?_⟩
  obtain ⟨u,T,_,p,h⟩ := rigidity d L B sep c s (le_of_not_gt k)
  let J := (jacobian L B c).rangeRestrict
  have a : radial J c i ≠ 0 := fun e => r (congrArg Subtype.val e)
  have b : vertical J i ≠ 0 := fun e => v (congrArg Subtype.val e)
  obtain ⟨j,l,e,t,m,g⟩ := partners p h a b
  exact ⟨i,j,l,r,v,congrArg Subtype.val e,t,m,congrArg Subtype.val g⟩

theorem minimum (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (cap : ∀ c, signs c → finrank F (jacobian L B c).range ≤ Fintype.card I)
    (free : ∀ c, signs c → ¬paired (jacobian L B c) c) :
    2 ^ Fintype.card I ≤ (eval d L B '' {x | legal x}).ncard := by
  by_contra! h
  obtain ⟨c,s,a|a⟩ := obstruction sep h
  · exact (cap c s).not_gt a
  exact free c s a

end Mettapedia.Combinatorics.WitnessRigidity.Cross.Ternary
