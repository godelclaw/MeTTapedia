import MettapediaFourColor.LocalPortBridgeDistance

/-!
# The family with an octagonal boundary

The central edge joins positions 0 and 4. Positions 1, 7 and 6
attach to the start of the strip. Positions 2, 3 and 5 attach to
its other end. All claims here concern these explicit simple graphs.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Barrier
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {K A B C : SimpleGraph V} {W : Finset V}
  {S T : V → Prop} {x y i j k b q : V}

namespace Track
variable {n : ℕ} {u v : Fin n} {a d : Fin 36}

namespace Example

abbrev Node (n : ℕ) := Fin 8 ⊕ Fin n × Fin 36

def attach (k : Fin 8) (i : Fin n) (a : Fin 36) :=
  (i.val = 0 ∧ ((k = 1 ∧ a = 0) ∨ (k = 7 ∧ a = 1) ∨ (k = 6 ∧ a = 3))) ∨
  (i.val + 1 = n ∧ ((k = 2 ∧ a = 32) ∨ (k = 3 ∧ a = 34) ∨ (k = 5 ∧ a = 35)))

def localEdge (k l : Fin 8) :=
  even8 k = l ∨ odd8 k = l ∨ (k = 0 ∧ l = 4) ∨ (k = 4 ∧ l = 0)

def line : Node n → Node n → Prop
  | .inl k, .inl l => localEdge k l
  | .inl k, .inr (i,a) => attach k i a
  | .inr (i,a), .inl k => attach k i a
  | .inr (i,a), .inr (j,b) => edge i a j b

theorem flip (k l : Fin 8) (h : localEdge k l) : localEdge l k := by
  have f : ∀ i j, localEdge i j → localEdge j i := by unfold localEdge; decide
  exact f k l h

def graph (n : ℕ) : SimpleGraph (Node n) where
  Adj := line
  symm := by
    constructor
    rintro (i|⟨u,a⟩) (j|⟨v,b⟩) e
    · exact flip i j e
    · exact e
    · exact e
    change edge v b u a
    change edge u a v b at e
    rcases e with ⟨rfl,z⟩|h|h
    · exact .inl ⟨rfl,z.symm⟩
    · exact .inr (.inr h)
    exact .inr (.inl h)
  loopless := by
    constructor
    rintro (i|⟨u,a⟩)
    · exact (by unfold localEdge; decide : ∀ j, ¬ localEdge j j) i
    change ¬ edge u a u a
    unfold edge forward
    omega

def rim (n : ℕ) : Fin 8 ↪ Node n := ⟨Sum.inl,Sum.inl_injective⟩

def rows (n : ℕ) : Layout (graph n) (rimSet (rim n)) n where
  loc := ⟨Sum.inr,Sum.inr_injective⟩
  all := by
    rintro (i|x)
    · simp [rimSet,rim]
    simp [rimSet,rim]
  lines := by intros; rfl

theorem inside (n : ℕ) : Interior (rows n) := by
  rintro i a h (k|x) e
  · change attach k i a at e
    simp only [pent,Finset.mem_insert,Finset.mem_singleton] at h
    unfold attach at e
    omega
  exact ((rows n).all _).mpr ⟨x,rfl⟩

theorem both (n : ℕ) : BoundaryPair (graph n) (rim n) even8 odd8 := by
  refine ⟨⟨by unfold Function.Involutive; decide,?_⟩,
    ⟨by unfold Function.Involutive; decide,?_⟩,by decide⟩
  · exact fun _ => Or.inl rfl
  exact fun _ => Or.inr (.inl rfl)

theorem exact_steps (n : ℕ) :
    IsLeast (attainable (graph n) (rimSet (rim n)) (first (rows n))) n :=
  distance _ (both n) (inside n)

end Example
end Track

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
