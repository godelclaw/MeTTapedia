import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceVerification

/-!
# Exact selection for arbitrary restrictions on the list of tests
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}

variable {U : Set (X × Y)} {g : Y → X} {f : X → Y}

open Disclosure Disclosure.Strategy
variable {Z O : Type*}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable {p : Strategy (X × Y) (X → Y)}


theorem price (hd : Sym d) (he : Sym e) (hw : Cuts d e)
    (allowed : List (X × Y) → Prop) :
    (∃ p, Selects d e p ∧ ∀ b, feasible d e b → allowed (run b p).1) ↔
      ∃ (f : X → Y) (l : List (X × Y)), Legal d e f ∧ allowed l ∧
        ∀ x y, f x ≠ y → (x,y) ∈ l := by
  constructor
  · rintro ⟨p,hp,ha⟩
    obtain ⟨b,hb,h⟩ := forced hd he hw hp
    exact ⟨(run b p).2,_,(hp b hb).2,ha b hb,h⟩
  rintro ⟨f,l,hf,ha,h⟩
  have hh := (schedule (d := d) (e := e) l).mpr ((omission_graph hd he hw).mpr
    ⟨f,hf,fun x y hn => Classical.byContradiction fun hh => hn (h x y hh)⟩)
  obtain ⟨q,hq,hl⟩ := hh
  exact ⟨q,hq,fun b _ => by rwa [hl]⟩

omit [Nonempty X] [Nonempty Y] in
theorem complement (f : X → Y) :
    ((graph f)ᶜ).card = Fintype.card X * (Fintype.card Y - 1) := by
  have hi : Function.Injective (fun x => (x,f x)) := by intro x y he; exact congrArg Prod.fst he
  rw [card_compl,graph,card_image_of_injective _ hi,card_univ,Fintype.card_prod,Nat.mul_sub,
    Nat.mul_one]

theorem exact_price (hd : Sym d) (he : Sym e) (hw : Cuts d e) (r : ℕ) :
    (∃ p, Selects d e p ∧ ∀ b, feasible d e b → (run b p).1.length ≤ r) ↔
      Fintype.card X * (Fintype.card Y - 1) ≤ r := by
  rw [price hd he hw (fun l => l.length ≤ r)]
  constructor
  · rintro ⟨f,l,_,hr,h⟩
    have hh : (graph f)ᶜ ⊆ l.toFinset := by
      rintro ⟨x,y⟩ hx
      exact List.mem_toFinset.mpr (h x y (fun he => mem_compl.mp hx ((mem_graph _ _ _).mpr he)))
    rw [← complement f]
    exact (card_le_card hh).trans (l.toFinset_card_le.trans hr)
  intro h
  obtain ⟨y⟩ := ‹Nonempty Y›
  let f : X → Y := fun _ => y
  exact ⟨f,((graph f)ᶜ).toList,fun _ _ => Or.inl rfl,by rwa [length_toList,complement],
    fun x v hn => mem_toList.mpr (mem_compl.mpr (fun hm => hn ((mem_graph _ _ _).mp hm)))⟩

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
