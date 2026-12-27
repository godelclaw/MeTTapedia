import MettapediaFourColor.LocalPortPipeWidth
import MettapediaFourColor.LocalPortSwitch

/-!
# The cubic graph of the strip

Each physical edge has one name. There are two separate copies of the
six positions in each intermediate polygon, one for each direction
across the cylinder. Wire j joins consecutive levels j+1 and j+2.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 4096
abbrev Node (n : ℕ) :=
  Fin 5 ⊕ Fin 11 ⊕ (Fin n × Column) ⊕ (Fin n × Column) ⊕ Column

variable {n : ℕ}

def P (i : Fin 5) : Node n := .inl i
def T (i : Fin 11) : Node n := .inr (.inl i)
def D (j : Fin n) (i : Column) : Node n := .inr (.inr (.inl (j,i)))
def U (j : Fin n) (i : Column) : Node n := .inr (.inr (.inr (.inl (j,i))))
def Q (i : Column) : Node n := .inr (.inr (.inr (.inr i)))

def lo (j : Fin (n + 1)) (i : Column) : Node n :=
  Fin.cases (T (outlet i)) (fun k => U k i) j

def hi (j : Fin (n + 1)) (i : Column) : Node n :=
  Fin.lastCases (Q i) (fun k => D k i) j

def level : Node n → ℕ :=
  Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 1) <|
  Sum.elim (fun p => p.1.val + 2) <| Sum.elim (fun p => p.1.val + 2) (fun _ => n + 2)

theorem level_lo (j : Fin (n + 1)) (i : Column) : level (lo j i) = j.val + 1 := by
  cases j using Fin.cases <;> simp [lo,T,U,level]

theorem level_hi (j : Fin (n + 1)) (i : Column) : level (hi j i) = j.val + 2 := by
  cases j using Fin.lastCases <;> simp [hi,Q,D,level]

theorem lo_inj (j : Fin (n + 1)) : Function.Injective (lo j) := by
  intro i r
  cases j using Fin.cases
  · simp only [lo,Fin.cases_zero,T,Sum.inr.injEq,Sum.inl.injEq]
    exact (show ∀ i r, outlet i = outlet r → i = r by decide +kernel) i r
  simp [lo,U]

def ends (n : ℕ) : Rows n (Node n × Node n) where
  pent := fun i => (P i, P (i+1))
  link := fun i => (P i.succ, T (intake i))
  turn := fun i => (T i, T (i+1))
  wire := fun j i => (lo j i, hi j i)
  right := fun j i => (D j i, U j i)
  left := fun j i => (U j i, D j (i+1))
  top := fun i => (Q i, Q (i+1))

def name (k : Index n) : Sym2 (Node n) :=
  s(((ends n).get k).1, ((ends n).get k).2)

def gap (n : ℕ) : Sym2 (Node n) := s(P 0,T 0)

def graph (n : ℕ) : SimpleGraph (Node n) where
  Adj u v := u ≠ v ∧ (s(u,v) = gap n ∨ ∃ k, name k = s(u,v))
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance graphDec (n : ℕ) : DecidableRel (graph n).Adj :=
  fun _ _ => Classical.propDecidable _

theorem ends_ne (k : Index n) : ((ends n).get k).1 ≠ ((ends n).get k).2 := by
  rintro h
  have t := congrArg level h
  rcases k with i|i|i|⟨j,i⟩|⟨j,i⟩|⟨j,i⟩|i
  all_goals first
    | simp only [Rows.get,ends,Sum.elim_inr,Sum.elim_inl,Function.uncurry_apply_pair,
        level_lo,level_hi] at t; omega
    | simp [ends,Rows.get,P,T,U,D,Q] at h

end
end FourColor.Augment.Local.Port.Pipe
