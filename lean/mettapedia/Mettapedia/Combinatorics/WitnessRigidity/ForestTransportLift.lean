import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportCover

/-!
# A binary coordinate per edge gives finite families of locally acyclic matchings
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


variable {I X : Type*}

abbrev Palette (I X : Type*) := I → Equiv.Perm X

def left (e : I × X) : Bool × X := (false,e.2)
def right (σ : Palette I X) (e : I × X) : Bool × X := (true,σ e.1 e.2)

abbrev Sheet (I X : Type*) := I × X → Bool

def turn (e : I × X) (t : Sheet I X) : Sheet I X := fun d =>
  if d = e then !(t d) else t d

theorem turn_turn (e : I × X) (t : Sheet I X) : turn e (turn e t) = t := by
  ext d
  by_cases h : d = e <;> simp [turn,h]

def lift (σ : Palette I X) : Palette I (X × Sheet I X) := fun i =>
  ⟨fun z => (σ i z.1, turn (i,z.1) z.2),
   fun z => ((σ i).symm z.1, turn (i,(σ i).symm z.1) z.2),
   by rintro ⟨x,t⟩; simp [turn_turn],
   by rintro ⟨x,t⟩; simp [turn_turn]⟩

def project (e : I × X × Sheet I X) : I × X := (e.1,e.2.1)

theorem higher {σ : Palette I X} {m : ℕ} (h : LocalForest left (right σ) m) :
    LocalForest left (right (lift σ)) (m+1) := by
  apply extend project _ _ h
  · apply cover project (fun w => (w.1,w.2.1)) (fun e => rfl) (fun e => rfl)
    rintro w ⟨i,x,t⟩ ⟨j,y,s⟩ hx hy he
    simp only [project,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rcases hx with rfl|rfl <;> rcases hy with he|he
    · exact congrArg (Prod.mk i) (congrArg Prod.snd he)
    · cases he
    · cases he
    · exact congrArg (Prod.mk i) ((lift σ i).injective (congrArg Prod.snd he))
  intro e
  refine ⟨fun w => w.2.2 (project e),?_,?_⟩
  · change e.2.2 (project e) ≠ turn (project e) e.2.2 (project e)
    simp [turn]
  intro d hd
  change d.2.2 (project e) = turn (project d) d.2.2 (project e)
  simp [turn,Ne.symm hd]

theorem arbitrarily_high (I : Type) [Fintype I] (m : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (σ : Palette I X),
      LocalForest left (right σ) m := by
  induction m with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,fun _ => Equiv.refl _,?_⟩
    intro s hs
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]
    exact forest_empty _ _
  | succ m ih =>
    obtain ⟨X,hX,hx,σ,hσ⟩ := ih
    exact ⟨_,inferInstanceAs (Fintype (X × Sheet I X)),
      inferInstanceAs (Nonempty (X × Sheet I X)),lift σ,higher hσ⟩

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
