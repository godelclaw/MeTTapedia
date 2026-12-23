import Mettapedia.Combinatorics.WitnessRigidity.AnisotropicTable

/-!
# The two sides of the comparison at equal squares
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

variable [Fintype I]

structure Chart (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i j : I) (e : F) (α β : Form Y) : Prop where
  test : Test d L B
  signs : Ternary.signs c
  link : Link (D L B c) i j
  ne : e ≠ 0
  orient : D L B c j = e • D L B c i
  eq : E B i i = E B j j
  reg : E B i i + e • E B i j ≠ 0
  x : α (A L B c i) = 1
  y : α (D L B c i) = 0
  u : focused (A L B c) i j α
  v : focused (D L B c) i j α
  z : β (A L B c i) = 0
  w : β (D L B c i) = 1
  r : focused (A L B c) i j β
  t : focused (D L B c) i j β

namespace Chart

variable (h : Chart d L B c i j e α β)
include h

theorem bal (f : Form Y) : balanced (shape B i j e f) :=
  congrArg f h.eq

theorem pair {m n : F}
    (a : focused (A L B c) i j μ) (b : focused (D L B c) i j ν)
    (g : μ (A L B c i) = m) (l : ν (D L B c i) = n) :
    fits m n (shape B i j e μ) (shape B i j e ν) :=
  g ▸ l ▸ plane h.test h.signs h.link h.ne h.orient a b

theorem passes : pass (shape B i j e α) (shape B i j e β) := by
  unfold pass
  rw [← map_add]
  simp only [Bool.and_eq_true_iff]
  have plus : (α+β) (A L B c i) = 1 := by simp [h.x,h.z]
  have val : (α+β) (D L B c i) = 1 := by simp [h.y,h.w]
  exact ⟨⟨⟨h.pair h.u h.v h.x h.y,h.pair h.r h.v h.z h.y⟩,
    h.pair (h.u.add h.r) (h.v.add h.t) plus val⟩,h.pair h.u (h.v.add h.t) h.x val⟩

theorem onV (f : Form Y) (k : VSpace L B c ≤ f.ker) :
    side (shape B i j e α) (shape B i j e β) (shape B i j e f) := by
  have g : focused (D L B c) i j f := fun l _ _ => k (vmem L B c l)
  have dn : f (D L B c i) = 0 := k (vmem L B c i)
  unfold side
  rw [← map_add,← map_sub]
  exact ⟨h.bal f,h.pair h.u g h.x dn,h.pair h.u (h.v.add g) h.x (by simp [h.y,dn]),
    h.pair h.r (h.v.sub g) h.z (by simp [h.y,dn])⟩

theorem onR (f : Form Y) (k : RSpace L B c ≤ f.ker) :
    top (shape B i j e α) (shape B i j e β) (shape B i j e f) := by
  have g : focused (A L B c) i j f := fun l _ _ => k (rmem L B c l)
  have an : f (A L B c i) = 0 := k (rmem L B c i)
  unfold top
  rw [← map_add,← map_sub]
  exact ⟨h.bal f,h.pair g (h.v.add h.t) an (by simp [h.y,h.w]),
    h.pair g (h.t.sub h.v) an (by simp [h.y,h.w])⟩

end Chart

end Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
