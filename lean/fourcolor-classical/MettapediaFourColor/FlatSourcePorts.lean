import MettapediaFourColor.FlatSourceVectorForm

/-!
# Every flat source vertex supplies exactly one actual dart in each direction

The port is chosen from the actual cyclic six-dart star. Its common direction
index and original source vertex jointly identify the dart.
-/
namespace FourColor.FlatSourcePorts

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation EulerianSphere

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (inside : V → Prop)
  (flat : ∀ v, inside v → G.degree v = 6) (a : {v // inside v} → ZMod 6)

local notation "R" => rotation.toRotationSystem

def port (v : {v // inside v}) (i : ZMod 6) : G.Dart :=
  ((FlatStarConnection.starEquiv R (ofSimple rotation sphere) v.val
    (FlatSourceLoop.native_flat rotation inside flat v.val v.property)) (i-a v)).val

theorem source (v : {v // inside v}) (i : ZMod 6) :
    (port rotation sphere inside flat a v i).fst = v.val :=
  ((FlatStarConnection.starEquiv R (ofSimple rotation sphere) v.val
    (FlatSourceLoop.native_flat rotation inside flat v.val v.property)) (i-a v)).property

theorem member (v : {v // inside v}) (i : ZMod 6) :
    inside (port rotation sphere inside flat a v i).fst :=
  (source rotation sphere inside flat a v i).symm ▸ v.property

theorem reading (v : {v // inside v}) (i : ZMod 6) :
    FlatSourceVectorForm.index rotation sphere inside flat a
      (port rotation sphere inside flat a v i) (member rotation sphere inside flat a v i) = i := by
  unfold FlatSourceVectorForm.index
  rw [FlatStarConnection.phase_at R (ofSimple rotation sphere) inside
    (FlatSourceLoop.native_flat rotation inside flat) v.val v.property
    (port rotation sphere inside flat a v i) (source rotation sphere inside flat a v i)]
  have base : (⟨(port rotation sphere inside flat a v i).fst,
      member rotation sphere inside flat a v i⟩ : {v // inside v}) = v :=
    Subtype.ext (source rotation sphere inside flat a v i)
  rw [congrArg a base]
  change (FlatStarConnection.starEquiv R (ofSimple rotation sphere) v.val
    (FlatSourceLoop.native_flat rotation inside flat v.val v.property)).symm
      ((FlatStarConnection.starEquiv R (ofSimple rotation sphere) v.val
        (FlatSourceLoop.native_flat rotation inside flat v.val v.property)) (i-a v)) + a v = i
  rw [Equiv.symm_apply_apply]
  ring

theorem injective : Function.Injective
    (fun p : {v // inside v} × ZMod 6 => port rotation sphere inside flat a p.1 p.2) := by
  rintro ⟨v,i⟩ ⟨u,j⟩ same
  have bases : v = u := by
    apply Subtype.ext
    exact (source rotation sphere inside flat a v i).symm.trans
      ((congrArg (fun d : G.Dart => d.fst) same).trans
        (source rotation sphere inside flat a u j))
  subst u
  have star_equal := Subtype.ext same
  have indices : i-a v = j-a v :=
    (FlatStarConnection.starEquiv R (ofSimple rotation sphere) v.val
      (FlatSourceLoop.native_flat rotation inside flat v.val v.property)).injective star_equal
  exact Prod.ext rfl (by linear_combination indices)

end
end FourColor.FlatSourcePorts
