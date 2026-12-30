import MettapediaFourColor.LocalPortPush

/-!
# Where two proposed colourings need a third choice
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Weave
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor Push
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {A : W → Ink → Prop}
  {i j k : W} {S T : Finset W} {n : ℕ}

/-- A directed path without repetitions. The endpoints and the exact set
of visited sites are indices. A single site is also a possible conflict. -/
inductive Thread (H : SimpleGraph W) (p q : W → Ink) (i : W) : W → Finset W → Prop where
  | start : Thread H p q i i {i}
  | grow {j k : W} {S : Finset W} : Thread H p q i j S →
      Arrow H p q j k → k ∉ S → Thread H p q i k (insert k S)

theorem Thread.first (h : Thread H p q i j S) : i ∈ S := by
  induction h with
  | start => simp
  | grow _ _ _ a => exact Finset.mem_insert_of_mem a

theorem Thread.last (h : Thread H p q i j S) : j ∈ S := by
  cases h with
  | start => simp
  | grow => exact Finset.mem_insert_self _ _

theorem Thread.prefix (h : Thread H p q i j S) (m : k ∈ S) :
    ∃ T ⊆ S, Thread H p q i k T := by
  induction h with
  | start =>
    rw [Finset.mem_singleton] at m
    subst k
    exact ⟨_,Finset.Subset.refl _,.start⟩
  | @grow j l U h a f ih =>
    rcases (Finset.mem_insert.mp m) with rfl|b
    · exact ⟨_,Finset.Subset.refl _,h.grow a f⟩
    obtain ⟨V,u,w⟩ := ih b
    exact ⟨V,u.trans (Finset.subset_insert _ _),w⟩

theorem Thread.path (h : Thread H p q i j S) : From H p q i j := by
  induction h with
  | start => exact .refl
  | grow _ a _ h => exact h.tail a

theorem thread_of_path (h : From H p q i j) : ∃ S, Thread H p q i j S := by
  induction h with
  | refl => exact ⟨_,.start⟩
  | @tail j k _ a ih =>
    obtain ⟨S,h⟩ := ih
    by_cases v : k ∈ S
    · obtain ⟨T,_,r⟩ := h.prefix v
      exact ⟨T,r⟩
    exact ⟨_,h.grow a v⟩

/-- The first site cannot keep p. The last cannot take q. -/
def Blocked (H : SimpleGraph W) (p q : W → Ink) (A : W → Ink → Prop) (S : Finset W) :=
  ∃ i j, ¬A i (p i) ∧ ¬A j (q j) ∧ Thread H p q i j S

def Outside (p q : W → Ink) (j : W) (c : Ink) := c ≠ p j ∧ c ≠ q j

theorem Thread.follows (h : Thread H p q i j S) (ok : Vertex.Proper H r)
    (start : r i = q i) (menu : ∀ t ∈ S, r t = p t ∨ r t = q t) : r j = q j := by
  induction h with
  | start => exact start
  | @grow j k T h a f ih =>
    have prev := ih (fun t m => menu t (Finset.mem_insert_of_mem m))
    refine (menu k (Finset.mem_insert_self _ _)).resolve_left ?_
    exact fun e => ok a.1 (prev.trans (a.2.trans e.symm))

theorem Blocked.witness (h : Blocked H p q A S)
    (ok : Vertex.Proper H r) (allow : ∀ i, A i (r i)) :
    ∃ j ∈ S, Outside p q j (r j) := by
  obtain ⟨i,k,u,v,path⟩ := h
  by_contra no
  have b (j) (m : j ∈ S) : r j = p j ∨ r j = q j :=
    or_iff_not_imp_left.mpr fun x => by_contra fun y => no ⟨j,m,x,y⟩
  have t := (b i path.first).resolve_left (fun e => u (e ▸ allow i))
  have z := path.follows ok t b
  exact v (z ▸ allow k)

end
end FourColor.Augment.Local.Port.Dual.Moment.Weave
