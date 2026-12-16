import Mettapedia.Combinatorics.WitnessRigidity.Subcubes

/-!
# Saturation with one outside bit of slack

To attach a formula as a neutral factor one needs all live codes
and the neutral constant. At equal block and outside sizes these
consume the entire input cube with exactly one point per outcome.
In a full tree with one more outside leaf, exactly one child must
be a factor of that kind.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {a b : Bool} {r : Code D.Live}

def Full (D : Diagram) := Function.Surjective D.cut

structure Side (D : Diagram) (a : Bool) : Prop where
  active : D.Active
  neutral : D.Forced (!a)

structure Thin (D : Diagram) (a : Bool) : Prop where
  exactSize : D.n = D.c
  misses : ¬ D.Forced a
  point : ∀ r, r ≠ .inl a → D.Box (D.cell r) 0

def tag (D : Diagram) (v : D.Out) : Unit ⊕ D.Live :=
  Sum.map (fun _ => ()) id (D.cut v)

theorem tag_card (t : Formula D) : Fintype.card (Unit ⊕ D.Live) = 2^D.c := by
  simp [← t.live_card, Nat.add_comm]

theorem Side.onto (h : D.Side a) : Function.Surjective D.tag := by
  rintro (⟨⟩|i)
  · obtain ⟨v,e⟩ := h.neutral
    exact ⟨v,by simp [tag,e]⟩
  obtain ⟨v,e⟩ := h.active i
  exact ⟨v,by simp [tag,e]⟩

theorem Side.lower (h : D.Side a) (t : Formula D) : D.c ≤ D.n := by
  have := Fintype.card_le_of_surjective D.tag h.onto
  rwa [tag_card t,env_card t,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at this

theorem Side.hits (h : D.Side a) (e : r ≠ .inl a) : D.Hits r := by
  rcases r with b|i
  · rcases bool_split a b with eq|eq
    · exact (e (congrArg Sum.inl eq)).elim
    subst b
    exact h.neutral
  exact h.active i

theorem Side.full (h : D.Side a) (k : D.Forced a) : D.Full := by
  intro r
  by_cases e : r = .inl a
  · subst r; exact k
  exact h.hits e

theorem Side.thin (h : D.Side a) (t : Formula D) (e : D.n = D.c) : D.Thin a := by
  have inj := ((Fintype.bijective_iff_surjective_and_card D.tag).mpr
    ⟨h.onto,by rw [tag_card t,env_card t,e]⟩).1
  constructor
  · exact e
  · rintro ⟨u,i⟩
    obtain ⟨v,j⟩ := h.neutral
    have := inj (show D.tag u = D.tag v by simp [tag,i,j])
    subst u
    simp [i] at j
  intro r ne
  obtain ⟨v,i⟩ := h.hits ne
  apply (Box.point v).of_iff
  intro u
  constructor
  · rintro rfl; exact i
  intro j
  exact inj (by simp [tag,show D.cut u = r from j,i])

theorem Thin.hits (h : D.Thin a) (e : r ≠ .inl a) : D.Hits r := by
  classical
  have x := (h.point r e).volume_eq
  rw [volume_card,pow_zero] at x
  have h := Fintype.card_pos_iff.mp (Nat.zero_lt_one.trans_eq x.symm)
  obtain ⟨v⟩ := h
  exact ⟨v.val,v.property⟩

theorem Full.active (h : D.Full) : D.Active := fun i => h (.inr i)
theorem Full.forced (h : D.Full) (b : Bool) : D.Forced b := h _

theorem Full.lower (h : D.Full) (t : Formula D) : D.c + 1 ≤ D.n := by
  have := Fintype.card_le_of_surjective D.cut h
  rw [t.code_card,env_card t] at this
  by_contra! e
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show D.n ≤ D.c by omega)
  omega

theorem full_iff (t : Formula D) : D.count univ = 2^D.c + 1 ↔ D.Full := by
  rw [t.full_iff]
  simp [Full,Function.Surjective]

theorem Full.split (h : (node a D E).Full) (t : Formula D) (u : Formula E)
    (e : (node a D E).n = (node a D E).c + 1) :
    (D.Full ∧ D.n = D.c + 1 ∧ E.Thin a) ∨ (E.Full ∧ E.n = E.c + 1 ∧ D.Thin a) := by
  change D.n + E.n = D.c + E.c + 1 at e
  obtain ⟨l,r⟩ := (h.forced (!a)).neutral
  have x : D.Side a := ⟨h.active.left,l⟩
  have y : E.Side a := ⟨h.active.right,r⟩
  rcases (h.forced a).absorber with i|i
  · have := (x.full i).lower t
    have := y.lower u
    exact .inl ⟨x.full i,by omega,y.thin u (by omega)⟩
  have := (y.full i).lower u
  have := x.lower t
  exact .inr ⟨y.full i,by omega,x.thin t (by omega)⟩

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
