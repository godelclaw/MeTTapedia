import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Reconstructing an annular layer while retaining a boundary chord

The retained graph is arbitrary, including all original chords and outside
attachments. A new cyclic layer has exactly two consecutive retained
neighbours at each vertex. Its smaller replacement adds one chord to the
retained boundary. Every proper replacement colouring reconstructs the
layer, fixes the entire retained graph, and satisfies the corresponding
outer chord. This last observation permits successive reconstructions.

Planar embedding and occurrence supply are separate geometric obligations.
The law must not be applied when a layer has additional outside neighbours.
-/

namespace Mettapedia.GraphTheory.FourColor.AnnularLayerReduction

open SimpleGraph

variable {V α : Type*} {k : Nat} [NeZero k]

def next (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1,h⟩ else 0

@[simp] theorem zero_value : (0 : Fin k).val = 0 := by
  change 0 % k = 0
  exact Nat.zero_mod k

theorem one_value (large : 3 ≤ k) : (1 : Fin k).val = 1 := by
  change 1 % k = 1
  exact Nat.mod_eq_of_lt (by omega)

theorem next_ne_self (large : 3 ≤ k) (i : Fin k) : next i ≠ i := by
  intro same
  unfold next at same
  split at same
  · have h := congrArg Fin.val same
    simp only at h
    omega
  · have h := congrArg Fin.val same
    rw [zero_value] at h
    omega

theorem next_zero (large : 3 ≤ k) : next (0 : Fin k) = 1 := by
  unfold next
  have h : (0 : Fin k).val + 1 < k := by rw [zero_value]; omega
  rw [dite_eq_left h]
  apply Fin.ext
  change (0 : Fin k).val + 1 = (1 : Fin k).val
  rw [zero_value,one_value large]

theorem next_one (large : 3 ≤ k) : next (1 : Fin k) = Fin.ofNat k 2 := by
  have h1 := one_value large
  have h : (1 : Fin k).val + 1 < k := by rw [h1]; omega
  unfold next
  rw [dite_eq_left h]
  apply Fin.ext
  change (1 : Fin k).val + 1 = 2 % k
  rw [h1,Nat.mod_eq_of_lt (by omega)]

/-- The original graph and all of its edges remain in the replacement. -/
def addChord (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ u ≠ v ∧ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))
  symm := ⟨by
    intro u v h
    rcases h with h | ⟨ne,h | h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨ne.symm,Or.inr ⟨h.2,h.1⟩⟩
    · exact Or.inr ⟨ne.symm,Or.inl ⟨h.2,h.1⟩⟩⟩
  loopless := ⟨by intro u h; rcases h with h | h; exact h.ne rfl; exact h.1 rfl⟩

def replacement (G : SimpleGraph V) (rim : Fin k → V) : SimpleGraph V :=
  addChord G (rim 0) (rim (Fin.ofNat k 2))

/-- Complete literal incidences of the added layer. -/
def layer (G : SimpleGraph V) (rim : Fin k → V) : SimpleGraph (V ⊕ Fin k) where
  Adj u v := match u,v with
    | .inl x,.inl y => G.Adj x y
    | .inl x,.inr i => x = rim i ∨ x = rim (next i)
    | .inr i,.inl x => x = rim i ∨ x = rim (next i)
    | .inr i,.inr j => i ≠ j ∧ (next i = j ∨ next j = i)
  symm := ⟨by
    intro u v h
    cases u <;> cases v
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by
    intro u h
    cases u
    · exact h.ne rfl
    · exact h.1 rfl⟩

def chordedLayer (G : SimpleGraph V) (rim : Fin k → V) :
    SimpleGraph (V ⊕ Fin k) :=
  addChord (layer G rim) (.inr 0) (.inr (Fin.ofNat k 2))

section Colours

variable [Fintype α] [DecidableEq α]

private theorem avoid_three (palette : 4 ≤ Fintype.card α) (a b c : α) :
    ∃ d : α, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  let used : Finset α := {a,b,c}
  have count : used.card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (by simp)) 1)
  have small : used.card < Fintype.card α := by omega
  have outside : ∃ d, d ∉ used := by
    by_contra! every
    have all : used = Finset.univ := Finset.eq_univ_iff_forall.mpr every
    rw [all,Finset.card_univ] at small
    exact Nat.lt_irrefl _ small
  obtain ⟨d,hd⟩ := outside
  exact ⟨d,by simpa only [used,Finset.mem_insert,Finset.mem_singleton,not_or] using hd⟩

private def Good (rim : Fin k → V) (C : V → α) (f : Fin k → α) (i : Fin k) : Prop :=
  f i ≠ C (rim i) ∧ f i ≠ C (rim (next i)) ∧ f i ≠ f (next i)

/-- Restore the nonzero layer vertices backwards. Every step avoids at
most three already chosen colours. The same value at zero is retained. -/
private theorem fill (palette : 4 ≤ Fintype.card α) (large : 3 ≤ k)
    (rim : Fin k → V) (C : V → α) (count : Nat) (bound : count < k) :
    ∃ f : Fin k → α, f 0 = C (rim (Fin.ofNat k 2)) ∧
      ∀ i, k-count ≤ i.val → Good rim C f i := by
  induction count with
  | zero =>
    exact ⟨fun _ => C (rim (Fin.ofNat k 2)),rfl,fun i hi => by omega⟩
  | succ count ih =>
    obtain ⟨f,h0,hf⟩ := ih (by omega)
    let j : Fin k := ⟨k-(count+1),by omega⟩
    have jpositive : 1 ≤ j.val := by dsimp [j]; omega
    have jzero : j ≠ 0 := by
      intro h
      have eq := congrArg Fin.val h
      rw [zero_value] at eq
      omega
    have nextj : next j ≠ j := next_ne_self large j
    obtain ⟨a,ha,hb,hc⟩ := avoid_three palette (C (rim j)) (C (rim (next j))) (f (next j))
    let g : Fin k → α := fun i => if i = j then a else f i
    refine ⟨g,by simp only [g,jzero.symm,ite_false]; exact h0,?_⟩
    intro i hi
    by_cases same : i = j
    · subst i
      simpa only [Good,g,ite_true,nextj,ite_false] using And.intro ha (And.intro hb hc)
    · have later : k-count ≤ i.val := by
        have jne : i.val ≠ j.val := fun h => same (Fin.ext h)
        dsimp [j] at jne
        omega
      have nexti : next i ≠ j := by
        unfold next
        split
        · intro h
          have eq := congrArg Fin.val h
          simp only at eq
          have jval : j.val = k-(count+1) := rfl
          omega
        · exact jzero.symm
      simpa only [Good,g,same,nexti,ite_false] using hf i later

/-- Every proper replacement colouring reconstructs the literal annulus.
All retained colours are fixed, including every outside attachment in G.
The reconstructed outer chord is also proper, so the law can repeat. -/
theorem reconstruct (palette : 4 ≤ Fintype.card α) (large : 3 ≤ k)
    (G : SimpleGraph V) (rim : Fin k → V) (injective : Function.Injective rim)
    (boundary : ∀ i, G.Adj (rim i) (rim (next i)))
    (C : (replacement G rim).Coloring α) :
    ∃ D : (chordedLayer G rim).Coloring α,
      (∀ v, D (.inl v) = C v) ∧ D (.inr 0) = C (rim (Fin.ofNat k 2)) := by
  have twoVal : (Fin.ofNat k 2).val = 2 := Nat.mod_eq_of_lt (by omega)
  have zeroTwo : (0 : Fin k) ≠ Fin.ofNat k 2 := by
    intro h
    have := congrArg Fin.val h
    rw [zero_value,twoVal] at this
    omega
  have chord : C (rim 0) ≠ C (rim (Fin.ofNat k 2)) :=
    C.valid (Or.inr ⟨injective.ne zeroTwo,Or.inl ⟨rfl,rfl⟩⟩)
  obtain ⟨f,h0,hf⟩ := fill palette large rim C (k-1) (by omega)
  have all (i : Fin k) : Good rim C f i := by
    by_cases hz : i = 0
    · subst i
      have h1 := hf (1 : Fin k) (by rw [one_value large]; omega)
      have edge : C (rim 1) ≠ C (rim (Fin.ofNat k 2)) :=
        C.valid (Or.inl (next_one large ▸ boundary 1))
      rw [Good,h0,next_zero large]
      exact ⟨chord.symm,edge.symm,by
        have h := h1.2.1
        rw [next_one large] at h
        exact h.symm⟩
    · exact hf i (by
        have positive : 0 < i.val := by
          by_contra h
          apply hz
          apply Fin.ext
          rw [zero_value]
          exact Nat.eq_zero_of_not_pos h
        omega)
  let values : V ⊕ Fin k → α := Sum.elim C f
  have proper : ∀ u v, (layer G rim).Adj u v → values u ≠ values v := by
    intro u v edge
    cases u with
    | inl u =>
      cases v with
      | inl v => exact C.valid (Or.inl edge)
      | inr v =>
        rcases edge with h | h
        · exact h ▸ (all v).1.symm
        · exact h ▸ (all v).2.1.symm
    | inr u =>
      cases v with
      | inl v =>
        rcases edge with h | h
        · exact h ▸ (all u).1
        · exact h ▸ (all u).2.1
      | inr v =>
        rcases edge.2 with h | h
        · exact h ▸ (all u).2.2
        · exact (h ▸ (all v).2.2).symm
  have outerChord : f 0 ≠ f (Fin.ofNat k 2) := by
    rw [h0]
    exact (all (Fin.ofNat k 2)).1.symm
  refine ⟨.mk values ?_,fun _ => rfl,h0⟩
  intro u v edge
  rcases edge with edge | ⟨_,h | h⟩
  · exact proper u v edge
  · simpa only [h.1,h.2,values,Sum.elim_inr] using outerChord
  · simpa only [h.1,h.2,values,Sum.elim_inr] using outerChord.symm

end Colours

omit [NeZero k] in
theorem strict_decrease [Fintype V] (large : 3 ≤ k) :
    Fintype.card V < Fintype.card (V ⊕ Fin k) := by
  rw [Fintype.card_sum,Fintype.card_fin]
  omega

section Iteration

/-- Original core vertices remain literal vertices at every height. -/
def Carrier (V : Type*) (k : Nat) : Nat → Type _
  | 0 => V
  | n+1 => Carrier V k n ⊕ Fin k

def boundaryAt (rim : Fin k → V) : (n : Nat) → Fin k → Carrier V k n
  | 0 => rim
  | _+1 => Sum.inr

def graphAt (G : SimpleGraph V) (rim : Fin k → V) :
    (n : Nat) → SimpleGraph (Carrier V k n)
  | 0 => G
  | n+1 => layer (graphAt G rim n) (boundaryAt rim n)

def markedAt (G : SimpleGraph V) (rim : Fin k → V) (n : Nat) :=
  replacement (graphAt G rim n) (boundaryAt rim n)

def originalAt : (n : Nat) → V → Carrier V k n
  | 0 => id
  | n+1 => Sum.inl ∘ originalAt n

omit [NeZero k] in
theorem boundaryAt_injective (rim : Fin k → V) (injective : Function.Injective rim)
    (n : Nat) : Function.Injective (boundaryAt rim n) := by
  cases n with
  | zero => exact injective
  | succ n => exact Sum.inr_injective

theorem boundaryAt_edges (large : 3 ≤ k) (G : SimpleGraph V) (rim : Fin k → V)
    (boundary : ∀ i, G.Adj (rim i) (rim (next i))) (n : Nat) :
    ∀ i, (graphAt G rim n).Adj (boundaryAt rim n i) (boundaryAt rim n (next i)) := by
  cases n with
  | zero => exact boundary
  | succ n => exact fun i => ⟨(next_ne_self large i).symm,Or.inl rfl⟩

variable [Fintype α] [DecidableEq α]

/-- At every height, each smaller input supplies a compatible larger
witness. The new chord stays at the next boundary; original core edges
and observations are retained without a new colouring certificate. -/
theorem reconstruct_step (palette : 4 ≤ Fintype.card α) (large : 3 ≤ k)
    (G : SimpleGraph V) (rim : Fin k → V) (injective : Function.Injective rim)
    (boundary : ∀ i, G.Adj (rim i) (rim (next i))) (n : Nat)
    (C : (markedAt G rim n).Coloring α) :
    ∃ D : (markedAt G rim (n+1)).Coloring α,
      ∀ v, D (.inl v) = C v := by
  obtain ⟨D,retained,_⟩ := reconstruct palette large (graphAt G rim n)
    (boundaryAt rim n) (boundaryAt_injective rim injective n)
    (boundaryAt_edges large G rim boundary n) C
  exact ⟨D,retained⟩

/-- Two applications share the same actual middle graph and colouring. -/
theorem reconstruct_twice (palette : 4 ≤ Fintype.card α) (large : 3 ≤ k)
    (G : SimpleGraph V) (rim : Fin k → V) (injective : Function.Injective rim)
    (boundary : ∀ i, G.Adj (rim i) (rim (next i))) (n : Nat)
    (C : (markedAt G rim n).Coloring α) :
    ∃ M : (markedAt G rim (n+1)).Coloring α,
    ∃ D : (markedAt G rim ((n+1)+1)).Coloring α,
      (∀ v, M (.inl v) = C v) ∧ (∀ v, D (.inl v) = M v) := by
  obtain ⟨M,hM⟩ := reconstruct_step palette large G rim injective boundary n C
  obtain ⟨D,hD⟩ := reconstruct_step palette large G rim injective boundary (n+1) M
  exact ⟨M,D,hM,hD⟩

/-- A native terminal witness extends to all heights while retaining the
same original core values. No colourability premise is added at later stops. -/
theorem reconstruct_many (palette : 4 ≤ Fintype.card α) (large : 3 ≤ k)
    (G : SimpleGraph V) (rim : Fin k → V) (injective : Function.Injective rim)
    (boundary : ∀ i, G.Adj (rim i) (rim (next i)))
    (C : (replacement G rim).Coloring α) (n : Nat) :
    ∃ D : (markedAt G rim n).Coloring α, ∀ v, D (originalAt n v) = C v := by
  induction n with
  | zero => exact ⟨C,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨D,hD⟩ := reconstruct_step palette large G rim injective boundary n M
    exact ⟨D,fun v => (hD _).trans (hM v)⟩

instance carrierFintype [Fintype V] (n : Nat) : Fintype (Carrier V k n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype V)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Carrier V k n ⊕ Fin k))

omit [NeZero k] in
theorem vertex_count [Fintype V] (n : Nat) :
    Fintype.card (Carrier V k n) = Fintype.card V + n*k := by
  induction n with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact Fintype.card_congr (Equiv.refl V)
  | succ n ih =>
    change Fintype.card (Carrier V k n ⊕ Fin k) = _
    rw [Fintype.card_sum,Fintype.card_fin,ih]
    simp only [Nat.add_mul,Nat.one_mul,Nat.add_assoc]

omit [NeZero k] in
theorem step_strict_decrease [Fintype V] (large : 3 ≤ k) (n : Nat) :
    Fintype.card (Carrier V k n) < Fintype.card (Carrier V k (n+1)) := by
  rw [vertex_count,vertex_count,Nat.add_mul,Nat.one_mul]
  omega

end Iteration

end Mettapedia.GraphTheory.FourColor.AnnularLayerReduction
