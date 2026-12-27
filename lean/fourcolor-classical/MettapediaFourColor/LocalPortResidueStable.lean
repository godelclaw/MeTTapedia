import MettapediaFourColor.LocalPortResidueBlock

/-!
# Termination and the geometry of the residual constraints

Tightening stops after at most the initial dimension in strict
changes. At that point a minimum obstruction has distinct projective
evaluations and no three of them have a linear dependence with
nonzero coefficients.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type*} {W U : Submodule K (I → K)} {F T : Finset I}
  {i j k : I} {a b : K}

def Stable (W : Submodule K (I → K)) (F : Finset I) : Prop :=
  ∀ ⦃i j k a b⦄, Triple W F i j k a b → ∀ x ∈ W, x i = a * x j

theorem stable_exists [Finite I] (W : Submodule K (I → K)) (F : Finset I) :
    ∃ U, Tighten F W U ∧ Stable U F := by
  let dim (U : Submodule K (I → K)) := Module.finrank K U
  have some : ∃ n, ∃ U, Tighten F W U ∧ dim U = n := ⟨_,W,.start,rfl⟩
  obtain ⟨U,t,d⟩ := Nat.find_spec some
  refine ⟨U,t,fun i j k a b r x p => ?_⟩
  have low : restrict U i j a ≤ U := fun _ h => h.1
  have high : dim U ≤ dim (restrict U i j a) := by
    rw [d]
    exact Nat.find_min' some ⟨_,t.step r,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le low high
  have h : x ∈ restrict U i j a := eq.symm ▸ p
  exact h.2

def Cap (W : Submodule K (I → K)) (T : Finset I) : Prop :=
  Separate W T ∧ ∀ ⦃i j k a b⦄, Triple W T i j k a b → i = j

theorem Block.cap (t : Block W T) (sub : T ⊆ F) (s : Stable W F) : Cap W T := by
  refine ⟨t.separate,?_⟩
  intro i j k a b r
  by_contra ne
  obtain ⟨x,p,e,v⟩ := t.separate _ r.left _ r.right ne
  have r' : Triple W F i j k a b :=
    ⟨sub r.left,sub r.right,sub r.last,r.first_unit,r.second_unit,r.balance⟩
  exact mul_ne_zero r.first_unit v ((s r' x p).symm.trans e)

/-- Only the linear space and the active indices enter this test. -/
def PairMove (W : Submodule K (I → K)) (T : Finset I) : Prop :=
  ∃ y ∈ W, ∃ i ∈ T, y i ≠ 0 ∧ ∃ j, ∀ k ∈ T, y k ≠ 0 → k = i ∨ k = j

theorem Block.no_pair (t : Block W T) : ¬ PairMove W T := by
  rintro ⟨y,u,i,m,h,j,g⟩
  obtain ⟨_,_,_,_,l,v,k,w,f,b,c,r,q,_,_⟩ := t.both m u h
  exact c (((g l v r).resolve_left f).trans ((g k w q).resolve_left b).symm)

def Peel (W : Submodule K (I → K)) (F : Finset I) : Prop :=
  ∀ T ⊆ F, T.Nonempty → Separate W T → PairMove W T

theorem Peel.success (s : Peel W F) : Works W F := by
  by_contra h
  obtain ⟨T,sub,t⟩ := extract h
  exact t.no_pair (s T sub t.here t.separate)

theorem reduces (s : Stable U F) (t : Tighten F W U)
    (test : ∀ T ⊆ F, T.Nonempty → Cap U T → PairMove U T) : Works W F := by
  rw [← t.works]
  by_contra h
  obtain ⟨T,sub,v⟩ := extract h
  exact v.no_pair (test T sub v.here (v.cap sub s))

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
