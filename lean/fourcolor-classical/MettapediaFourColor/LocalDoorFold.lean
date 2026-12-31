import MettapediaFourColor.LocalDoorScripts
import MettapediaFourColor.LocalDoorBands

/-!
# Folding every even cap with its actual colouring

A cap with different rail colours factors through a path of length two.
For equal rail colours, fold by the three remaining colours onto a triangle.
The last vertex tells which way to label that triangle. At most one
transposition aligns the two caps, using the same permutation on both.
Substitution preserves the whole sequence, including all intermediate states.
-/
namespace FourColor.Augment.Local.Port.Door
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
open Place
variable {A B V : Type} {G : SimpleGraph V} {s t : V} {D : Panel A} {E : Panel B}

def align : Perm := Equiv.swap 1 2

def Fits (D : Panel A) (north : Bool) :=
  ∀ p, D 0 0 1 2 p → ∃ (split : Bool) (f : A → Pocket),
    Substitute (Table split) D f ∧ Mix align p (seed north split ∘ f)

theorem pole_fits (n : Bool) : Fits Pole n := by
  intro p h
  have a : p () = 3 := by unfold Pole C at *; omega
  refine ⟨false,fun _ => 0,?_,fun i => .inl ?_⟩
  · intro x y u v q g
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r⟩ := g
    exact (r rfl).2
  cases i
  cases n <;> exact a.symm

def index (f : V → Pocket) : Place V → Pocket
  | left => 1
  | right => 2
  | peg i => f i

def InRow (a : Pocket) := a = 3 ∨ a = 4 ∨ a = 5

theorem distribute {b : Bool} (f : V → Pocket) (hs : f s = 3) (ht : f t = 5)
    (ok : ∀ i, InRow (f i))
    (diff : ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j ∧ (b = true → f i = 4 ∨ f j = 4)) :
    Substitute (Table b) (Band G s t) (index f) := by
  intro x y a d q h
  obtain ⟨u,v,w,z,l,r,m,n,r₁,r₂,r₃,s₁,s₂,s₃,a₁,a₂,c⟩ := h
  refine ⟨u,v,w,z,?_,?_,?_,?_,?_,?_⟩
  · exact (hs.symm ▸ l : q (f s) ≠ a)
  · exact (hs.symm ▸ r : q (f s) ≠ d)
  · exact (ht.symm ▸ m : q (f t) ≠ x)
  · exact (ht.symm ▸ n : q (f t) ≠ y)
  · intro i
    change q 1 ≠ q (f i) ∧ q 2 ≠ q (f i)
    rcases ok i with h|h|h <;> rw [h] <;> exact ⟨by assumption,by assumption⟩
  intro i j e
  change q (f i) ≠ q (f j)
  have ij := diff e
  have le : b = false → q 3 ≠ q 5 := fun d => (c d).1
  have i₁ := ok i
  have j₁ := ok j
  unfold InRow at i₁ j₁
  grind

private theorem slot {n : Bool} {z c : C} (ez : z = 1 ∨ z = 2) (ec : c ≠ 3) :
    let k : Pocket := if c = 0 then 3 else if c = z then 5 else 4
    seed n false k = c ∨ seed n false k = align c := by
  revert n z c
  decide

theorem band_fits (e : Even G s t) (d : s ≠ t) (n : Bool) : Fits (Band G s t) n := by
  classical
  intro p h
  have edges := h.2.2.2.2.2.2.2.2.2
  rcases types e h with ⟨l,r,a,b,m⟩|⟨l,r,a,b,m⟩
  · let f : V → Pocket := fun i => if p (peg i) = 0 then 4 else if i = t then 5 else 3
    refine ⟨true,index f,distribute f (by simp [f,a,d]) (by simp [f,b]) ?_ ?_,?_⟩
    · intro i
      unfold f InRow
      split_ifs <;> simp
    · intro i j u
      have := edges u
      have h₁ := m i
      have h₂ := m j
      unfold f
      grind
    · rintro (_|_|i)
      · exact .inl l.symm
      · exact .inl r.symm
      left
      change seed n true (f i) = p (peg i)
      rcases m i with h₀|h₃
      · simp only [f,h₀]
        rfl
      · simp only [f,h₃,ite_eq_right (show (3 : C) ≠ 0 by decide)]
        split <;> rfl
  · let f : V → Pocket := fun i =>
      if p (peg i) = 0 then 3 else if p (peg i) = p (peg t) then 5 else 4
    have nz : p (peg t) ≠ 0 := by rcases b with b|b <;> simp [b]
    refine ⟨false,index f,distribute f (by simp [f,a]) (by simp [f,nz]) ?_ ?_,?_⟩
    · intro i
      unfold f InRow
      split_ifs <;> simp
    · intro i j u
      have ij := edges u
      have h₁ := m i
      have h₂ := m j
      unfold f
      refine ⟨?_,by simp⟩
      unfold Pocket C at *
      split_ifs <;> omega
    · rintro (_|_|i)
      · cases n <;> exact .inl l.symm
      · cases n <;> exact .inl r.symm
      exact slot b (m i)

theorem ready (d : Fits D true) (e : Fits E false) {p : A → C} {q : B → C}
    (h : Valid D E ⟨fixed, p, q⟩) : Escape D E 4 ⟨fixed, p, q⟩ := by
  obtain ⟨a,f,v,m⟩ := d p h.2.1
  obtain ⟨b,g,u,n⟩ := e q h.2.2
  exact .step (q := (init a b).pull f g) align h ⟨fun _ => .inl rfl,m,n⟩ ((scripts a b).pull v u)
end FourColor.Augment.Local.Port.Door
