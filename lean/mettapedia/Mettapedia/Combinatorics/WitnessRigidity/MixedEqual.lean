import Mettapedia.Combinatorics.WitnessRigidity.MixedOutside

/-!
# A matched pair cannot have exactly one zero vertical square
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mixed
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}
  {α β : Form Y} {k l : I}
variable [Fintype I]

theorem chart (p : Test d L B) (s : signs c) (l : Link (D L B c) i j)
    (same : E B i i = E B j j) {e : F} (ne : e ≠ 0)
    (o : D L B c j = e • D L B c i) (g : E B i j ≠ -(e • E B i i)) :
    ∃ α β, Anisotropic.Chart d L B c i j e α β := by
  obtain ⟨α,x,y,u,v⟩ := anchors p s l 1 0
  obtain ⟨β,z,w,m,t⟩ := anchors p s l 0 1
  refine ⟨α,β,p,s,l,ne,o,same,?_,x,y,u,v,z,w,m,t⟩
  intro q
  have ee : e * e = 1 := (by decide : ∀ t : F, t ≠ 0 → t*t = 1) _ ne
  have b := congrArg (fun w : Y => e • w) q
  simp only [smul_add,smul_smul,ee,one_smul,smul_zero] at b
  exact g (eq_neg_of_add_eq_zero_right b)

theorem orientation (p : Test d L B) (s : signs c) (l : Link (D L B c) i j)
    (n : E B i i ≠ 0) (same : E B i i = E B j j) {e : F} (ne : e ≠ 0)
    (o : D L B c j = e • D L B c i) (h : E B i i ∈ VSpace L B c) :
    E B i j = -(e • E B i i) := by
  by_contra g
  obtain ⟨_,_,a⟩ := chart p s l same ne o g
  exact n (Submodule.disjoint_def.mp (NormalSpace.disjoint p s) _ a.member h)

theorem Frame.impossible (h : Frame d L B c i j α β) : False := by
  let b := β (E B i i)
  have bn : b ≠ 0 := h.read.2.2.1
  let x := rise c i (-b)
  have s : signs x := rise_signs h.sign i _
  obtain ⟨k,l⟩ := (h.test.pattern s).match_of_both i (h.live bn) h.radial
  have q : β (D L B x i) = 0 := by
    unfold x
    rw [rise_D,map_add,map_smul,h.v,smul_eq_mul]
    exact (by decide : ∀ b : F, b ≠ 0 → 1 + -b*b = 0) _ bn
  have r := read_zero l.rel β q
  have y : k ≠ j := by
    rintro rfl
    rw [h.stable] at r
    exact read_ne h.link.rel β (by rw [h.v];decide) r
  have n : E B k k ≠ 0 := by
    intro z
    obtain ⟨a,b,t⟩ := frame h.test s l h.first z
    exact h.requires l t.polar_zero
  have e := (twins h.test s l).resolve_right (not_or.mpr ⟨h.first,n⟩)
  obtain ⟨t,nt,o⟩ := l.rel
  have a := orientation h.test s l h.first e nt o (h.square_mem (neg_ne_zero.mpr bn))
  unfold x at r
  rw [rise_D,map_add,h.bv k l.diff y,zero_add,map_smul,
    show crossTerm B (upright i) (upright k) = _ from a,map_neg,map_smul] at r
  exact smul_ne_zero (neg_ne_zero.mpr bn) (neg_ne_zero.mpr (smul_ne_zero nt bn)) r

theorem equal (p : Test d L B) (s : signs c) (l : Link (D L B c) i j) :
    E B i i = E B j j := by
  rcases twins p s l with e|e|e
  · exact e
  · by_contra n
    obtain ⟨_,_,u⟩ := frame p s l.symm (fun z => n (e.trans z.symm)) e
    exact u.impossible
  by_contra n
  obtain ⟨_,_,u⟩ := frame p s l (fun z => n (z.trans e.symm)) e
  exact u.impossible

end Mettapedia.Combinatorics.WitnessRigidity.Mixed
