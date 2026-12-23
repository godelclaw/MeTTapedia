import Mettapedia.Combinatorics.WitnessRigidity.MixedSparse

/-!
# The two dual coordinates at a mixed pair

Five comparisons force the polar square to have nonzero vertical
coordinate. Both readings kill the mixed coefficient.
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

structure Frame (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i j : I) (α β : Form Y) : Prop where
  test : Test d L B
  sign : signs c
  link : Link (D L B c) i j
  first : E B i i ≠ 0
  second : E B j j = 0
  a : α (A L B c i) = 1
  b : α (D L B c i) = 0
  ar : focused (A L B c) i j α
  av : focused (D L B c) i j α
  u : β (A L B c i) = 0
  v : β (D L B c i) = 1
  br : focused (A L B c) i j β
  bv : focused (D L B c) i j β

theorem frame (p : Test d L B) (s : signs c) (h : Link (D L B c) i j)
    (n : E B i i ≠ 0) (z : E B j j = 0) : ∃ α β, Frame d L B c i j α β := by
  obtain ⟨α,a,b,x,y⟩ := anchors p s h 1 0
  obtain ⟨β,u,v,r,t⟩ := anchors p s h 0 1
  exact ⟨α,β,p,s,h,n,z,a,b,x,y,u,v,r,t⟩

set_option maxHeartbeats 600000 in
theorem coordinates : ∀ a b : Triple, a.2.1 = 0 → b.2.1 = 0 →
    pass a b → fits 1 1 a b → (a.1 = 0 ∧ b.1 = 0) ∨
      (a.1 = 0 ∧ a.2.2 = 0 ∧ b.1 ≠ 0 ∧ b.2.2 = 0) := by
  decide +kernel

theorem Frame.read (h : Frame d L B c i j α β) :
    α (E B i i) = 0 ∧ α (E B i j) = 0 ∧ β (E B i i) ≠ 0 ∧ β (E B i j) = 0 := by
  obtain ⟨e,ne,o⟩ := h.link.rel
  let Q := shape B i j e
  have pair {μ ν : Form Y} {m n : F}
      (a : focused (A L B c) i j μ) (b : focused (D L B c) i j ν)
      (g : μ (A L B c i) = m) (l : ν (D L B c i) = n) :
      fits m n (Q μ) (Q ν) := g ▸ l ▸ plane h.test h.sign h.link ne o a b
  have plus : (α+β) (A L B c i) = 1 := by simp [h.a,h.u]
  have minus : (α-β) (A L B c i) = 1 := by simp [h.a,h.u]
  have val : (α+β) (D L B c i) = 1 := by simp [h.b,h.v]
  have check : pass (Q α) (Q β) := by
    unfold pass
    rw [← map_add]
    simp only [Bool.and_eq_true_iff]
    exact ⟨⟨⟨pair h.ar h.av h.a h.b,pair h.br h.av h.u h.b⟩,
      pair (h.ar.add h.br) (h.av.add h.bv) plus val⟩,pair h.ar (h.av.add h.bv) h.a val⟩
  have z (f : Form Y) : (Q f).2.1 = 0 := by change f (E B j j) = 0; rw [h.second,map_zero]
  have m := coordinates _ _ (z α) (z β) check (pair h.ar h.bv h.a h.v)
  rcases m with m|m
  swap
  · simpa [Q,shape,ne] using m
  apply False.elim
  apply h.first
  apply vanish h.test h.sign
  intro f k
  have l : Twins.valid (Q α) (Q β) (Q f) := by
    rcases k with k|k
    · exact Or.inl (pair (fun l _ _ => k (rmem L B c l)) h.bv (k (rmem L B c i)) h.v)
    have fz : focused (D L B c) i j f := fun l _ _ => k (vmem L B c l)
    have dn : f (D L B c i) = 0 := k (vmem L B c i)
    apply Or.inr
    rw [← map_add,← map_sub]
    exact ⟨pair h.ar fz h.a dn,pair (h.ar.add h.br) fz plus dn,pair (h.ar.sub h.br) fz minus dn⟩
  have r := Twins.table _ _ check (Q f) l
  simp only [relation,m.1,m.2,z,ite_true,and_self] at r
  exact r

end Mettapedia.Combinatorics.WitnessRigidity.Mixed
