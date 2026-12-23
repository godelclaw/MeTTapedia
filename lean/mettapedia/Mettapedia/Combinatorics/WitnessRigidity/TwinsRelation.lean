import Mettapedia.Combinatorics.WitnessRigidity.TwinsAnchors

/-!
# All readings select the same relation
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Twins
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}

omit [DecidableEq I] in
theorem focused.add {a : I → Y} (h : focused a i j μ) (k : focused a i j ν) :
    focused a i j (μ+ν) := by
  intro l m n
  simp [h l m n,k l m n]

omit [DecidableEq I] in
theorem focused.sub {a : I → Y} (h : focused a i j μ) (k : focused a i j ν) :
    focused a i j (μ-ν) := by
  intro l m n
  simp [h l m n,k l m n]

variable [Fintype I]

theorem readings (p : Test d L B) (s : signs c) (h : Link (D L B c) i j)
    {e : F} (ne : e ≠ 0) (o : D L B c j = e • D L B c i) :
    ∃ a b, ∀ f : Form Y, RSpace L B c ≤ f.ker ∨ VSpace L B c ≤ f.ker →
      relation a b (shape B i j e f) := by
  obtain ⟨α,x,y,u,v⟩ := anchors p s h 1 0
  obtain ⟨β,z,w,r,t⟩ := anchors p s h 0 1
  let Q := shape B i j e
  have pair {μ ν : Form Y} {m n : F}
      (a : focused (A L B c) i j μ) (b : focused (D L B c) i j ν)
      (g : μ (A L B c i) = m) (l : ν (D L B c i) = n) :
      fits m n (Q μ) (Q ν) := g ▸ l ▸ plane p s h ne o a b
  have plus : (α+β) (A L B c i) = 1 := by simp [x,z]
  have minus : (α-β) (A L B c i) = 1 := by simp [x,z]
  have val : (α+β) (D L B c i) = 1 := by simp [y,w]
  have check : pass (Q α) (Q β) := by
    unfold pass
    rw [← map_add]
    simp only [Bool.and_eq_true_iff]
    exact ⟨⟨⟨pair u v x y,pair r v z y⟩,pair (u.add r) (v.add t) plus val⟩,
      pair u (v.add t) x val⟩
  refine ⟨Q α,Q β,fun f k => table _ _ check (Q f) ?_⟩
  rcases k with k|k
  · exact Or.inl (pair (fun l _ _ => k (rmem L B c l)) t (k (rmem L B c i)) w)
  have fz : focused (D L B c) i j f := fun l _ _ => k (vmem L B c l)
  have dn : f (D L B c i) = 0 := k (vmem L B c i)
  apply Or.inr
  rw [← map_add,← map_sub]
  exact ⟨pair u fz x dn,pair (u.add r) fz plus dn,pair (u.sub r) fz minus dn⟩

theorem vanish (p : Test d L B) (s : signs c) {w : Y}
    (h : ∀ f : Form Y, RSpace L B c ≤ f.ker ∨ VSpace L B c ≤ f.ker → f w = 0) : w = 0 := by
  have mem (U : Submodule F Y) (e : U = RSpace L B c ∨ U = VSpace L B c) : w ∈ U := by
    by_contra v
    obtain ⟨f,n,k⟩ := Submodule.exists_le_ker_of_notMem v
    rcases e with rfl|rfl
    · exact n (h f (.inl k))
    exact n (h f (.inr k))
  exact (Submodule.disjoint_def.mp (NormalSpace.disjoint p s)) w (mem _ (.inl rfl)) (mem _ (.inr rfl))

theorem twins (p : Test d L B) (s : signs c) (h : Link (D L B c) i j) :
    E B i i = E B j j ∨ E B i i = 0 ∨ E B j j = 0 := by
  obtain ⟨e,ne,o⟩ := h.rel
  obtain ⟨a,b,t⟩ := readings p s h ne o
  unfold relation at t
  split_ifs at t
  · apply Or.inl
    apply sub_eq_zero.mp
    apply vanish p s
    intro f k
    rw [map_sub]
    exact sub_eq_zero.mpr (t f k)
  · exact Or.inr (Or.inl (vanish p s (fun f k => t f k)))
  exact Or.inr (Or.inr (vanish p s (fun f k => t f k)))

end Mettapedia.Combinatorics.WitnessRigidity.Twins
