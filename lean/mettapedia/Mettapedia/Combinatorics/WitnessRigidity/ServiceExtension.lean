import Mettapedia.Combinatorics.WitnessRigidity.ServiceAtoms

/-!
# Adding individual request and offer pairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}

def ask (x : X) : Finset X := {x}

def addPairs (d : X → Y) (s : Z → Y) (E : Finset (X × Z)) (z : Z) :=
  univ.filter (fun x => d x ≤ s z ∨ (x,z) ∈ E)

omit [Fintype Z] in
theorem new_edge {E : Finset (X × Z)} {x : X} {z : Z} :
    ask x ≤ addPairs d s E z ↔ d x ≤ s z ∨ (x,z) ∈ E := by
  simp [ask,addPairs]

omit [Fintype Z] in
theorem extension (d : X → Y) (s : Z → Y) (E : Finset (X × Z)) :
    Extends d s ask (addPairs d s E) :=
  fun _ _ h => new_edge.mpr (Or.inl h)

/-- An edit breaks a tight set only when it serves one of its requests
from outside the whole old neighborhood. -/
def Breaks (d : X → Y) (s : Z → Y) (E : Finset (X × Z)) (u : Finset X) :=
  ∃ e ∈ E, e.1 ∈ u ∧ e.2 ∉ access d s u

theorem breaks_iff (d : X → Y) (s : Z → Y) (E : Finset (X × Z)) (u : Finset X) :
    Breaks d s E u ↔ access d s u ≠ access ask (addPairs d s E) u := by
  constructor
  · rintro ⟨⟨x,z⟩,he,hx,hz⟩ ht
    apply hz
    rw [ht]
    exact mem_access.mpr ⟨x,hx,new_edge.mpr (Or.inr he)⟩
  intro hn
  by_contra hb
  apply hn
  apply Subset.antisymm ((extension d s E).subset u)
  intro z hz
  obtain ⟨x,hx,he⟩ := mem_access.mp hz
  rcases new_edge.mp he with hi|hi
  · exact mem_access.mpr ⟨x,hx,hi⟩
  exact by_contra fun ht => hb ⟨(x,z),hi,hx,ht⟩

def Improves (d : X → Y) (s : Z → Y) (p q : ℕ) (E : Finset (X × Z)) :=
  ¬ ExactFactor ask (addPairs d s E) p q

theorem improves_iff (h : ExactFactor d s p q) (hp : 0 < p) (E : Finset (X × Z)) :
    Improves d s p q E ↔ ∀ u, Tight d s p q u → u.Nonempty → Breaks d s E u := by
  unfold Improves
  rw [h.preserved hp (extension d s E)]
  simp only [not_exists,not_and,card_pos,Tight,breaks_iff]
  tauto

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
