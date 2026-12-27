import MettapediaFourColor.LocalPortPipeNames

/-!
# Each fork is read at its actual vertex
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 4096
variable {n : ℕ}

def labels (n : ℕ) : Rows n (Index n) where
  pent := fun i => .inl i
  link := fun i => .inr (.inl i)
  turn := fun i => .inr (.inr (.inl i))
  wire := fun j i => .inr (.inr (.inr (.inl (j,i))))
  right := fun j i => .inr (.inr (.inr (.inr (.inl (j,i)))))
  left := fun j i => .inr (.inr (.inr (.inr (.inr (.inl (j,i))))))
  top := fun i => .inr (.inr (.inr (.inr (.inr (.inr i)))))

inductive Site (n : ℕ) where
  | inner (i : Mouth)
  | front (i : Mouth)
  | outer (i : Column)
  | down (j : Fin n) (i : Column)
  | up (j : Fin n) (i : Column)
  | cap (i : Column)

def atNode : Site n → Node n
  | .inner i => P i.succ
  | .front i => T (intake i)
  | .outer i => T (outlet i)
  | .down j i => D j i
  | .up j i => U j i
  | .cap i => Q i

def prongs : Site n → Index n × Index n × Index n
  | .inner i => ((labels n).link i,(labels n).pent i.castSucc,(labels n).pent i.succ)
  | .front i => ((labels n).link i,(labels n).turn (intake i-1),(labels n).turn (intake i))
  | .outer i => ((labels n).wire 0 i,(labels n).turn (outlet i-1),(labels n).turn (outlet i))
  | .down j i => ((labels n).wire j.castSucc i,(labels n).left j (i-1),(labels n).right j i)
  | .up j i => ((labels n).wire j.succ i,(labels n).right j i,(labels n).left j i)
  | .cap i => ((labels n).wire (Fin.last n) i,(labels n).top (i-1),(labels n).top i)

theorem legal_iff (f : Field n) : Legal f ↔ ∀ s : Site n,
    Fork (f.get (prongs s).1) (f.get (prongs s).2.1) (f.get (prongs s).2.2) := by
  constructor
  · intro h s
    cases s with
    | inner i => exact h.inner i
    | front i => exact h.front i
    | outer i => exact h.outer i
    | down j i => exact h.down j i
    | up j i => exact h.up j i
    | cap i => exact h.cap i
  intro t
  exact ⟨fun i => t (.inner i),fun i => t (.front i),fun i => t (.outer i),
    fun j i => t (.down j i),fun j i => t (.up j i),fun i => t (.cap i)⟩

theorem interior (s : Site n) : Interior (P 0) (T 0) (atNode s) := by
  have a : ∀ i, intake i ≠ 0 := by decide +kernel
  have b : ∀ i, outlet i ≠ 0 := by decide +kernel
  cases s <;> simp [atNode,Interior,P,T,D,U,Q,a,b]

theorem cover {v : Node n} (h : Interior (P 0) (T 0) v) : ∃ s, atNode s = v := by
  rcases v with i|i|⟨j,i⟩|⟨j,i⟩|i
  · cases i using Fin.cases with
    | zero => exact (h.1 rfl).elim
    | succ k => exact ⟨.inner k,rfl⟩
  · rcases (show ∀ j : Fin 11, j ≠ 0 → (∃ k, intake k = j) ∨ ∃ k, outlet k = j
        by decide +kernel) i (fun e => h.2 (by rw [e]; rfl)) with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact ⟨.front k,rfl⟩
    exact ⟨.outer k,rfl⟩
  · exact ⟨.down j i,rfl⟩
  · exact ⟨.up j i,rfl⟩
  exact ⟨.cap i,rfl⟩

theorem apart_prongs (s : Site n) :
    (prongs s).1 ≠ (prongs s).2.1 ∧ (prongs s).1 ≠ (prongs s).2.2 ∧
    (prongs s).2.1 ≠ (prongs s).2.2 := by
  have e : ∀ i : Fin 4, i.castSucc ≠ i.succ := by decide +kernel
  cases s <;> simp [prongs,labels,e]

theorem meet (s : Site n) : atNode s ∈ name (prongs s).1 ∧
    atNode s ∈ name (prongs s).2.1 ∧ atNode s ∈ name (prongs s).2.2 := by
  cases s with
  | inner i =>
    have e : (i.castSucc : Fin 5) + 1 = i.succ :=
      (show ∀ i : Fin 4, i.castSucc + 1 = i.succ by decide +kernel) _
    simp [prongs,atNode,name,ends,labels,Rows.get,e]
  | _ => simp [prongs,atNode,name,ends,labels,Rows.get,lo,hi]

end
end FourColor.Augment.Local.Port.Pipe
