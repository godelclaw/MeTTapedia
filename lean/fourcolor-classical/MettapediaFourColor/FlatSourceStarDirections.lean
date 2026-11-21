import MettapediaFourColor.FlatSourceVectorForm

/-! The supplied common direction advances once along each actual source star turn. -/
namespace FourColor.FlatSourceStarDirections

open SimpleGraph Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation EulerianSphere

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (inside : V → Prop)
  (flat : ∀ v, inside v → G.degree v = 6) (a : {v // inside v} → ZMod 6)

local notation "R" => rotation.toRotationSystem

theorem turn (d : G.Dart) (member : inside d.fst)
    (next : inside ((R).rho d).fst) :
    FlatSourceVectorForm.index rotation sphere inside flat a ((R).rho d) next =
      FlatSourceVectorForm.index rotation sphere inside flat a d member + 1 := by
  unfold FlatSourceVectorForm.index
  have same_vertex : (⟨((R).rho d).fst,next⟩ : {v // inside v}) = ⟨d.fst,member⟩ :=
    Subtype.ext ((R).vert_rho d)
  rw [FlatStarConnection.phase_rotation R (ofSimple rotation sphere) inside
    (FlatSourceLoop.native_flat rotation inside flat) d member,congrArg a same_vertex]
  ring

theorem power (d : G.Dart) (member : inside d.fst) (k : ℕ)
    (at_power : inside (((R).rho ^ k) d).fst) :
    FlatSourceVectorForm.index rotation sphere inside flat a (((R).rho ^ k) d) at_power =
      FlatSourceVectorForm.index rotation sphere inside flat a d member + k := by
  induction k with
  | zero => simp only [pow_zero,Perm.one_apply,Nat.cast_zero,add_zero]
  | succ k ih =>
    have at_k : inside (((R).rho ^ k) d).fst :=
      by
        change inside ((R).vertOf (((R).rho ^ k) d))
        rw [EulerianDartDeletion.vertex_pow]
        exact member
    have step := turn rotation sphere inside flat a (((R).rho ^ k) d) at_k
      (by simpa only [pow_succ',Perm.mul_apply] using at_power)
    calc
      FlatSourceVectorForm.index rotation sphere inside flat a (((R).rho ^ (k + 1)) d) at_power =
          FlatSourceVectorForm.index rotation sphere inside flat a (((R).rho ^ k) d) at_k + 1 := by
        simpa only [pow_succ',Perm.mul_apply] using step
      _ = FlatSourceVectorForm.index rotation sphere inside flat a d member +
          ((k+1 : ℕ) : ZMod 6) := by
        rw [ih at_k,Nat.cast_add,Nat.cast_one,add_assoc]

end
end FourColor.FlatSourceStarDirections
