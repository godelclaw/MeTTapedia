import Mettapedia.Combinatorics.WitnessRigidity.SignRankParity

/-!
# Vertical readings at a matched pair
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SignRank
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins Detach
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}
  {α β : Form Y} {k l : I}
variable [Fintype I]

theorem scalar : ∀ a b : F,
    fits 1 1 (0,0,a) (0,0,b) → fits 1 1 (0,0,a+b) (0,0,b) →
      fits 1 1 (0,0,a-b) (0,0,b) → b = 0 := by
  decide +kernel

theorem vertical (p : Test d L B) (s : signs c) (l : Link (D L B c) i j) :
    E B i j ∈ VSpace L B c := by
  by_contra n
  obtain ⟨f,v,h⟩ := Submodule.exists_le_ker_of_notMem n
  obtain ⟨α,x,_,r,_⟩ := anchors p s l 1 0
  obtain ⟨e,ne,o⟩ := l.rel
  have g : focused (D L B c) i j f := fun k _ _ => h (vmem L B c k)
  have z : f (D L B c i) = 0 := h (vmem L B c i)
  have t := plane p s l ne o r g
  obtain ⟨u,w⟩ := Mixed.linked p s l
  simp only [x,z,shape,LinearMap.coe_mk,AddHom.coe_mk,u,w,map_zero] at t
  exact mul_ne_zero ne v ((by decide : ∀ a b : F, fits 1 0 (0,0,a) (0,0,b) → b = 0) _ _ t)

theorem origin (p : Test d L B) (s : signs c) (l : Link (D L B c) i j)
    (r : ∀ k, β (A L B c k) = 0) (v : β (D L B c i) = 1)
    (z : focused (D L B c) i j β) : β (E B i j) = 0 := by
  obtain ⟨α,x,_,a,_⟩ := anchors p s l 1 0
  obtain ⟨e,ne,o⟩ := l.rel
  have b : focused (A L B c) i j β := fun k _ _ => r k
  obtain ⟨u,w⟩ := Mixed.linked p s l
  have test {f : Form Y} (h : focused (A L B c) i j f) (y : f (A L B c i) = 1) :
      fits 1 1 (0,0,e*f (E B i j)) (0,0,e*β (E B i j)) := by
    simpa only [shape,LinearMap.coe_mk,AddHom.coe_mk,y,v,u,w,map_zero] using plane p s l ne o h z
  have plus := test (a.add b) (by simp [x,r])
  have minus := test (a.sub b) (by simp [x,r])
  rw [LinearMap.add_apply,mul_add] at plus
  rw [LinearMap.sub_apply,mul_sub] at minus
  exact (mul_eq_zero.mp (scalar _ _ (test a x) plus minus)).resolve_left ne

end Mettapedia.Combinatorics.WitnessRigidity.SignRank
