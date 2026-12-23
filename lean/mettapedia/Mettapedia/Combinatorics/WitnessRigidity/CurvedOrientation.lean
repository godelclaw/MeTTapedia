import Mettapedia.Combinatorics.WitnessRigidity.CurvedLines

/-!
# Matched columns with the common square in the vertical span
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Curved
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins Anisotropic
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

def Nonzero (B : Word I →ₗ[F] Word I →ₗ[F] Y) := ∀ i, E B i i ≠ 0

variable [Fintype I]

theorem same (nz : Nonzero B) (p : Test d L B) (s : signs c) (l : Link (D L B c) i j) :
    E B i i = E B j j :=
  (twins p s l).resolve_right (not_or.mpr ⟨nz i,nz j⟩)

theorem orientation (nz : Nonzero B) (p : Test d L B) (s : signs c)
    (l : Link (D L B c) i j) (ne : e ≠ 0) (o : D L B c j = e • D L B c i)
    (g : E B i j ≠ -(e • E B i i)) : ∃ α β, Chart d L B c i j e α β := by
  obtain ⟨a,x,y,u,v⟩ := anchors p s l 1 0
  obtain ⟨b,z,w,m,t⟩ := anchors p s l 0 1
  refine ⟨a,b,p,s,l,ne,o,same nz p s l,?_,x,y,u,v,z,w,m,t⟩
  intro h
  have ee : e * e = 1 := (by decide : ∀ t : F, t ≠ 0 → t*t = 1) _ ne
  have a := congrArg (fun w : Y => e • w) h
  simp only [smul_add,smul_smul,ee,one_smul,smul_zero] at a
  exact g (eq_neg_of_add_eq_zero_right a)

theorem vertical (nz : Nonzero B) (p : Test d L B) (s : signs c)
    (l : Link (D L B c) i j) (ne : e ≠ 0) (o : D L B c j = e • D L B c i)
    (h : E B i i ∈ VSpace L B c) : E B i j = -(e • E B i i) := by
  by_contra g
  obtain ⟨_,_,u⟩ := orientation nz p s l ne o g
  exact nz i (Submodule.disjoint_def.mp (NormalSpace.disjoint p s) _ u.member h)

omit [Fintype I] in
theorem move (B : Word I →ₗ[F] Word I →ₗ[F] Y) (L : Word I →ₗ[F] Y)
    (c : Word I) (i j : I) (e t : F)
    (o : D L B c j = e • D L B c i) (g : E B i j = -(e • E B i i)) :
    D L B (rise c i t) j = e • (D L B c i - t • E B i i) := by
  rw [rise_D,o,show crossTerm B (upright i) (upright j) = _ from g,smul_neg,smul_sub,
    smul_comm t e,sub_eq_add_neg]

end Mettapedia.Combinatorics.WitnessRigidity.Curved
