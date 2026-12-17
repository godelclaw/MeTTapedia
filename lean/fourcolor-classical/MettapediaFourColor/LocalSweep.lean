import MettapediaFourColor.LocalSeam

/-!
# Width controls the temporary loss throughout a sweep

A sweep adds at most k vertices at once and cuts at most w edges
between stages. A complete target may be reached with 3w spare
pairs, measured from the *running best*, independent of the number
of stages. The moves have bounded size, without a spatial claim.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G M N : SimpleGraph V} {p q : V → F2}
  {S T : Finset V} {w k : ℕ}

def Sweep (G : SimpleGraph V) (w k : ℕ) :=
  Relation.ReflTransGen (fun S T : Finset V =>
    S ⊆ T ∧ (T \ S).card ≤ k ∧ Seam G w T) ∅ Finset.univ

structure Stage (M N : SimpleGraph V) (w : ℕ) (S : Finset V) (a : Actual G) : Prop where
  edits : Edits (3*w) (join M N S) a.val.1
  upper : value a ≤ pending M S + 4*w
  lower : pending M S ≤ value a + 2*w

theorem stage [DecidableRel G.Adj] (g : Geometry G)
    (s : State G M p) (t : State G N q) (f : ∀ i, ¬Free N i) (h : Seam G w S) :
    ∃ a : Actual G, Stage M N w S a := by
  obtain ⟨E,k,c⟩ := h.exceptions s t
  have m : PairingChange G M := ⟨s.sub,s.unique⟩
  have n : Full G N := ⟨⟨t.sub,t.unique⟩,fun i => not_forall_not.mp (f i)⟩
  obtain ⟨a,u,v,z⟩ := stabilize g (joined m n.toPairingChange S) c
  obtain ⟨b,d⟩ := h.rank_bounds m n
  exact ⟨a,u.more (Nat.mul_le_mul_left 3 k),by omega,by omega⟩

omit [Fintype V] in
theorem Edits.same (M : SimpleGraph V) (k : ℕ) : Edits k M M :=
  ⟨∅,by simp [Width],fun _ _ h => (h.elim (fun a => a.2 a.1) (fun a => a.2 a.1)).elim⟩

theorem buffered_sweep [DecidableRel G.Adj] (g : Geometry G)
    (s : State G M p) (t : State G N q) (f : ∀ i, ¬ Free N i) (o : Sweep G w k) :
    Buffered (Width (6*w + 2*k)) (3*w) (now s) (now t) := by
  classical
  have m : PairingChange G M := ⟨s.sub,s.unique⟩
  have n : PairingChange G N := ⟨t.sub,t.unique⟩
  let R := Paid (G := G) (Width (6*w + 2*k)) (3*w)
  have last : ∀ T, Seam G w T → ∃ a : Actual G, Stage M N w T a ∧
      (T = Finset.univ → a = now t) := by
    intro T h
    by_cases u : T = Finset.univ
    · subst T
      have j : join M N Finset.univ = N := by ext; simp [join]
      refine ⟨now t,⟨by rw [j]; exact Edits.same _ _,?_,?_⟩,fun _ => rfl⟩
      · change rank N ≤ _
        have eq : rank N = 0 := by simp [rank,f]
        omega
      simp [pending]
    obtain ⟨a,l⟩ := stage g s t f h
    exact ⟨a,l,fun b => (u b).elim⟩
  have build : ∀ T, Relation.ReflTransGen (fun S T : Finset V =>
      S ⊆ T ∧ (T \ S).card ≤ k ∧ Seam G w T) ∅ T →
      ∃ (a : Actual G) (r : ℕ), Stage M N w T a ∧ (T = Finset.univ → a = now t) ∧
        pending M T ≤ r + 2*w ∧ Relation.ReflTransGen R (now s,rank M) (a,r) := by
    intro T v
    induction v with
    | refl =>
      have j : join M N ∅ = M := by ext; simp [join]
      have a : pending M ∅ = rank M := by simp [pending,rank]
      have ne : (∅ : Finset V) ≠ Finset.univ := by
        obtain ⟨i⟩ := g.conn.nonempty
        intro e
        exact Finset.notMem_empty i (e.symm ▸ Finset.mem_univ _)
      refine ⟨now s,rank M,⟨by rw [j]; exact Edits.same _ _,?_,?_⟩,
        fun h => (ne h).elim,by rw [a]; omega,.refl⟩
      · rw [a]; exact Nat.le_add_right _ _
      rw [a]; exact Nat.le_add_right _ _
    | @tail S T _ h ih =>
      obtain ⟨a,r,u,_,b,path⟩ := ih
      obtain ⟨c,l,d⟩ := last T h.2.2
      have near := (u.edits.rev.chain (joined_changes m n h.1 h.2.1)).chain l.edits
      have j := pending_anti M h.1
      have low := l.lower
      have high := l.upper
      refine ⟨c,min r (value c),l,d,by omega,.tail path ?_⟩
      exact ⟨near.more (by omega),rfl,show value c ≤ r + 2*(3*w) by omega⟩
  obtain ⟨a,r,_,last,_,path⟩ := build _ o
  rw [last rfl] at path
  exact ⟨_,path⟩

end
end FourColor.Augment.Local
