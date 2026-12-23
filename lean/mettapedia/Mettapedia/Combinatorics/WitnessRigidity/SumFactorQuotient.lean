import Mettapedia.Combinatorics.WitnessRigidity.SumFactorLaw

/-!
# The finest reading that survives every compatible sum

Identifying two values is contagious when several different contexts
must be accommodated by one reading. The quotient below imposes just
the identifications witnessed by two-element contexts. Values outside A
are unconstrained, so the factorization also holds for total functions.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SumFactor
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] {A B C : Set G} {a b : G}

def indistinct (A B : Set G) (a b : G) : Prop :=
  a ∈ A ∧ b ∈ A ∧ ¬protectedPair A B a b

def component (A B : Set G) : G → Quot (indistinct A B) := Quot.mk _

theorem component_reads (s : Disjoint A B) : reads A B (component A B) := by
  rw [reads_iff s]
  intro a ha b hb n
  by_contra q
  exact n (Quot.sound (show indistinct A B a b from ⟨ha,hb,q⟩))

theorem factor_iff {R : Type*} (s : Disjoint A B) (r : G → R) :
    reads A B r ↔ ∃! f : Quot (indistinct A B) → R, r = f ∘ component A B := by
  constructor
  · intro h
    have e (a b : G) (u : indistinct A B a b) : r a = r b := by
      by_contra n
      exact u.2.2 ((reads_iff s).mp h a u.1 b u.2.1 n)
    refine ⟨Quot.lift r (fun {a b} => e a b),rfl,?_⟩
    intro f he
    funext x
    exact Quot.inductionOn x (fun a => (congrFun he a).symm)
  · rintro ⟨f,rfl,_⟩ C hs a ha b hb c hc d hd e
    exact congrArg f (component_reads s C hs a ha b hb c hc d hd e)

/-- One decoder per context. The value on unattained sums can be arbitrary. -/
theorem decoder_iff {R : Type*} (r : G → R) :
    reads A B r ↔ ∀ C : Set G, Disjoint (A + C) (B + C) →
      ∃ f : G → R, ∀ a ∈ A, ∀ c ∈ C, f (a + c) = r a := by
  constructor
  · intro h C hs
    let P (z a : G) := a ∈ A ∧ ∃ c ∈ C, a + c = z
    refine ⟨fun z => if e : ∃ a, P z a then r e.choose else r 0, ?_⟩
    intro a ha c hc
    have t : ∃ b, P (a+c) b := ⟨a,ha,c,hc,rfl⟩
    simp only [dite_eq_left t]
    obtain ⟨hb,d,hd,e⟩ := t.choose_spec
    exact h C hs _ hb a ha d hd c hc e
  · intro h C hs a ha b hb c hc d hd e
    obtain ⟨f,hf⟩ := h C hs
    rw [← hf a ha c hc,← hf b hb d hd,e]

end Mettapedia.Combinatorics.WitnessRigidity.SumFactor
