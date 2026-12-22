import MettapediaFourColor.ColouredHexagonFilling

/-!
# Removing redundant uses of the fourth colour

Starting from a supplied proper colouring, recolour a fourth-colour
vertex whenever one of the other three colours is absent from its
neighbourhood. The number of fourth-colour vertices strictly decreases.
The resulting fourth-colour class is independent and every selected
vertex sees all three remaining colours. This is normalization of an
existing witness, not a colour-existence theorem.
-/
namespace FourColor.SaturatedFourthColouring
open Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def fourth (C : G.Coloring (Fin 4)) : Finset V := Finset.univ.filter fun v => C v = 3

def Saturated (C : G.Coloring (Fin 4)) : Prop := ∀ v, C v = 3 →
  ∀ c : Fin 3, ∃ w, G.Adj v w ∧ C w = c.castSucc

def recolour (C : G.Coloring (Fin 4)) (v : V) (c : Fin 3)
    (missing : ∀ w, G.Adj v w → C w ≠ c.castSucc) : G.Coloring (Fin 4) := by
  refine .mk (fun w => if w = v then c.castSucc else C w) ?_
  intro a b edge same
  by_cases av : a = v
  · subst a
    have bv : b ≠ v := fun same => G.loopless.irrefl v (same ▸ edge)
    simp only [ite_true,ite_eq_right bv] at same
    exact missing b edge same.symm
  · by_cases bv : b = v
    · subst b
      simp only [ite_true,ite_eq_right av] at same
      exact missing a edge.symm same
    · exact C.valid edge (by simpa only [ite_eq_right av,ite_eq_right bv] using same)

theorem fourth_recolour (C : G.Coloring (Fin 4)) (v : V) (c : Fin 3)
    (missing : ∀ w, G.Adj v w → C w ≠ c.castSucc) :
    fourth G (recolour G C v c missing) = (fourth G C).erase v := by
  ext w
  have notFourth : c.castSucc ≠ (3 : Fin 4) := by
    intro same
    have h := congrArg Fin.val same
    have bound := c.isLt
    change c.val = 3 at h
    omega
  simp only [fourth,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
  change (if w = v then c.castSucc else C w) = 3 ↔ w ≠ v ∧ C w = 3
  by_cases equal : w = v
  · simp only [equal,ite_true,notFourth,ne_eq,not_true_eq_false,false_and]
  · simp only [equal,ite_false,ne_eq,not_false_eq_true,true_and]

/-- Every supplied colouring normalizes by strictly decreasing the size
of one colour class. No search for an initial colouring is concealed. -/
theorem exists_saturated (C : G.Coloring (Fin 4)) :
    ∃ D : G.Coloring (Fin 4), Saturated G D := by
  generalize size : (fourth G C).card = n
  induction n using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases done : Saturated G C
    · exact ⟨C,done⟩
    · simp only [Saturated] at done
      push_neg at done
      obtain ⟨v,hv,c,missing⟩ := done
      let D := recolour G C v c missing
      have card : (fourth G D).card + 1 = (fourth G C).card := by
        rw [fourth_recolour]
        exact Finset.card_erase_add_one (by simp [fourth,hv])
      exact ih (fourth G D).card (by omega) D rfl

/-- Normalization preserves every vertex that did not initially use the
fourth colour. In particular a prescribed three-coloured exterior remains
the same complete witness throughout the reduction. -/
theorem exists_saturated_preserving (C : G.Coloring (Fin 4)) :
    ∃ D : G.Coloring (Fin 4), Saturated G D ∧
      ∀ v, C v ≠ 3 → D v = C v := by
  generalize size : (fourth G C).card = n
  induction n using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases done : Saturated G C
    · exact ⟨C,done,fun _ _ => rfl⟩
    · simp only [Saturated] at done
      push_neg at done
      obtain ⟨v,hv,c,missing⟩ := done
      let D := recolour G C v c missing
      have card : (fourth G D).card + 1 = (fourth G C).card := by
        rw [fourth_recolour]
        exact Finset.card_erase_add_one (by simp [fourth,hv])
      obtain ⟨F,saturated,preserved⟩ := ih (fourth G D).card (by omega) D rfl
      refine ⟨F,saturated,?_⟩
      intro w original
      have different : w ≠ v := fun same => original (same ▸ hv)
      have unchanged : D w = C w := by
        change (if w = v then c.castSucc else C w) = C w
        exact if_neg different
      exact (preserved w (unchanged ▸ original)).trans unchanged


/-- A complete colouring avoiding the fourth colour uses only three. -/
def lower (C : G.Coloring (Fin 4)) (absent : ∀ v, C v ≠ 3) : G.Coloring (Fin 3) := by
  let value (v : V) : Fin 3 := ⟨(C v).val,by
    have bound := (C v).isLt
    have ne : (C v).val ≠ 3 := fun h => absent v (Fin.ext h)
    omega⟩
  refine .mk value ?_
  intro x y edge same
  apply C.valid edge
  apply Fin.ext
  exact congrArg (fun z : Fin 3 => z.val) same

end
end FourColor.SaturatedFourthColouring
