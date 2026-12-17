import Mettapedia.Combinatorics.WitnessRigidity.TribesProducts

/-!
# Multiplicativity of the signed optimum on independent factors

An all-zero row and column of a predicate become an all-ones
border in the complement. Eliminating the border leaves an
invertible minor of the original predicate. These minors tensor.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {K : Type*} [Field K]
  {m n s : ℕ} {u : ℤ → K} {i j : ℤ}
variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop} {a : Bool}
variable {I : Type} [Fintype I] {f : I → I → D.Out} {M : I → I → Prop}

theorem Independent.interior [DecidableEq I] (v : Independent K (fun x y => ¬M x y))
    (i : I) (l : ∀ j, ¬M i j) (r : ∀ j, ¬M j i) :
    Independent K (fun x y : {j // j ≠ i} => M x.val y.val) := by
  intro c e x
  let d (j : I) := if h : j ≠ i then c ⟨j,h⟩ else -(∑ k, c k)
  have t (y : I) : ∑ j : {k // k ≠ i}, c j * flag K (M j.val y) = 0 := by
    by_cases h : y = i
    · subst y
      simp [flag,r]
    exact e ⟨y,h⟩
  have g : ∀ y, ∑ j, d j * flag K (¬ M j y) = 0 := by
    intro y
    rw [← Equiv.sum_comp (Equiv.optionSubtypeNe i),Fintype.sum_option]
    have p (j : {k // k ≠ i}) : d j.val = c j := by simp [d,j.property]
    change d i * flag K (¬M i y) + ∑ j : {k // k ≠ i}, d j.val * flag K (¬M j.val y) = 0
    simp only [p,flag_not,mul_sub,mul_one,sum_sub_distrib,t,sub_zero]
    simp [flag,l,d]
  have z := v d g x.val
  simpa [d,x.property] using z

theorem Cross.direct (h : D.Cross f) (z : Independent K (fun x y => P (f x y)))
    (e : D.Expansion K (fun w => flag K (P w)) n) : Fintype.card I ≤ n := by
  obtain ⟨J,t,S,c,v,q,u⟩ := e
  choose l r hr using fun i => h.separate (q i)
  apply le_trans (z.rank (fun x j => c j * flag K (l j x)) (fun y j => flag K (r j y)) _) v
  intro x y
  simp only [u,hr,flag_and,mul_assoc]

structure ExactSpan (D : Diagram) (K : Type*) [Field K] (P : D.Out → Prop) (n : ℕ) : Prop where
  upper : D.Expansion K (fun w => flag K (P w)) n
  minor : ∃ (I : Type) (_ : Fintype I) (f : I → I → D.Out),
    Fintype.card I = n ∧ D.Cross f ∧ Independent K (fun x y => P (f x y))

theorem ExactSpan.iff (h : D.ExactSpan K P s) :
    D.Expansion K (fun w => flag K (P w)) n ↔ s ≤ n := by
  obtain ⟨I,w,f,c,g,e⟩ := h.minor
  exact ⟨fun l => c ▸ g.direct e l,h.upper.weaken⟩

theorem Tribes.exactSpan (h : D.Tribes m P s) (r : 2 ≤ m) (K : Type*) [Field K] :
    D.ExactSpan K P (2^s-1) := by
  classical
  obtain ⟨I,w,f,c,g,e,i,l,v⟩ := h.rank_with_zero r K
  refine ⟨(h.small K).linear,{j // j ≠ i},inferInstance,_,?_,
    g.map Subtype.val Subtype.val,Independent.interior (M := fun x y => P (f x y)) e i l v⟩
  rw [← c]
  have z := Fintype.card_congr (Equiv.optionSubtypeNe i)
  rw [Fintype.card_option] at z
  omega

theorem ExactSpan.prod (h : D.ExactSpan K P s) (g : E.ExactSpan K R n) (a : Bool) :
    (node a D E).ExactSpan K (fun w => P w.1 ∧ R w.2) (s*n) := by
  obtain ⟨I,w,f,i,c,r⟩ := h.minor
  obtain ⟨J,u,d,j,x,k⟩ := g.minor
  refine ⟨(h.upper.prod g.upper a).congr (fun _ => (flag_and K _ _).symm),
    I × J,inferInstance,_,?_,(c.map Prod.fst Prod.fst).prod
      (x.map Prod.snd Prod.snd) a,r.prod k⟩
  rw [Fintype.card_prod,i,j]

theorem Joint.linear {e l : ℕ} (h : D.Joint m P e l) (r : 2 ≤ m)
    (K : Type*) [Field K] : ∃ n, D.ExactSpan K P n := by
  induction h with
  | odd t => exact ⟨_,t.exactSpan r K⟩
  | even t => exact ⟨_,t.exactSpan r K⟩
  | both a _ _ l g =>
    obtain ⟨_,x⟩ := l
    obtain ⟨_,y⟩ := g
    exact ⟨_,x.prod y a⟩

/-- A matching packing bound for covers. -/
structure ExactCover (D : Diagram) (P : D.Out → Prop) (n : ℕ) : Prop where
  upper : D.Cover P n
  witnesses : ∃ (I : Type) (_ : Fintype I) (g : I → D.Out),
    Fintype.card I = n ∧ (∀ i, P (g i)) ∧ ∀ i j, i ≠ j →
      ∃ z, ¬P (D.median (g i) (g j) z)

theorem ExactCover.iff (h : D.ExactCover P s) :
    D.Cover P n ↔ s ≤ n := by
  refine ⟨?_,h.upper.weaken⟩
  rintro ⟨J,t,S,l,b,e⟩
  obtain ⟨I,w,x,c,d,v⟩ := h.witnesses
  choose f hf using fun i => (e _).mp (d i)
  rw [← c]
  apply le_trans (Fintype.card_le_of_injective f _) l
  intro i j k
  by_contra r
  have a := hf i
  rw [k] at a
  obtain ⟨z,g⟩ := v i j r
  obtain ⟨_,m⟩ := b (f j)
  exact g ((e _).mpr ⟨_,m.convex _ _ a (hf j) z⟩)

theorem Tribes.exactCover (h : D.Tribes m P s) (r : 0 < m) : D.ExactCover P s := by
  obtain ⟨I,w,x,y,c,d,v,g⟩ := h.private_points r
  exact ⟨(h.small ℤ).cover,I,w,y,c,g,fun i j e => ⟨x,by rwa [d.median _ _ e]⟩⟩

theorem ExactCover.prod (h : D.ExactCover P s) (g : E.ExactCover R n) (a : Bool) :
    (node a D E).ExactCover (fun w => P w.1 ∧ R w.2) (s*n) := by
  obtain ⟨I,w,f,i,c,r⟩ := h.witnesses
  obtain ⟨J,u,d,j,x,k⟩ := g.witnesses
  refine ⟨h.upper.prod g.upper a,I × J,inferInstance,fun t => (f t.1,d t.2),?_,
    fun t => ⟨c _,x _⟩,?_⟩
  · rw [Fintype.card_prod,i,j]
  rintro ⟨b,e⟩ ⟨v,z⟩ l
  by_cases q : b = v
  · obtain ⟨t,t'⟩ := k e z (fun t => l (Prod.ext q t))
    exact ⟨(f b,t),fun h => t' h.2⟩
  obtain ⟨t,t'⟩ := r b v q
  exact ⟨(t,d e),fun h => t' h.1⟩

theorem Joint.cover {e l : ℕ} (h : D.Joint m P e l) (r : 0 < m) :
    ∃ n, D.ExactCover P n := by
  induction h with
  | odd t => exact ⟨_,t.exactCover r⟩
  | even t => exact ⟨_,t.exactCover r⟩
  | both a _ _ l g =>
    obtain ⟨_,x⟩ := l
    obtain ⟨_,y⟩ := g
    exact ⟨_,x.prod y a⟩

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
