import MettapediaFourColor.ShoreMinor

/-!
# Strictness with forgotten vertices and prescribed singletons
-/
namespace FourColor.Augment.Local.Port.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open PhysicalKempeBoundary QuotientDartGeometry SingleClusterQuotient
variable {V U : Type} {G : SimpleGraph V} {q : V → U} {S T : Set V} {x y : V}

variable {B : U → Set V}

/-- One vertex that is not itself a singleton branch suffices. It may
lie in a nontrivial branch, or have been discarded. -/
theorem Branches.strict [Finite V] (b : Branches G B) (hole : ∀ i, B i ≠ {x}) :
    Nat.card U < Nat.card V := by
  have pick (i) : ∃ v, v ∈ B i ∧ v ≠ x := by
    by_contra bad
    have eq {v} (h : v ∈ B i) : v = x := Classical.byContradiction fun k => bad ⟨v,h,k⟩
    obtain ⟨a,m⟩ := b.occupied i
    exact hole i (Set.Subset.antisymm (fun _ h => eq h)
      (Set.singleton_subset_iff.mpr (eq m ▸ m)))
  choose v hv diff using pick
  have inj : Function.Injective v := fun i j h =>
    b.separate (hv i) (h.symm ▸ hv j)
  have miss : ¬ Function.Surjective v := fun s => by
    obtain ⟨i,k⟩ := s x
    exact diff i k
  let : Fintype V := Fintype.ofFinite _
  have : Finite U := Finite.of_injective v inj
  let : Fintype U := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective v inj miss

/-- Adjoin a singleton branch at every additional vertex whose colour
has to be retained. -/
abbrev More (B : U → Set V) (S : Set V) := {v : V // v ∈ S ∧ ¬ ∃ i, v ∈ B i}

def pad (B : U → Set V) (S : Set V) : U ⊕ More B S → Set V :=
  Sum.elim B (fun v => {v.val})

theorem Branches.pad (b : Branches G B) (S : Set V) : Branches G (pad B S) := by
  constructor
  · rintro (i|v)
    · exact b.occupied i
    · exact ⟨v.val,rfl⟩
  · rintro (i|v)
    · exact b.solid i
    · exact singleton_solid G _
  · rintro (i|v) (j|w) u p h
    · exact congrArg Sum.inl (b.separate p h)
    · exact (w.property.2 ⟨i,(show u = w.val from h) ▸ p⟩).elim
    · exact (v.property.2 ⟨j,(show u = v.val from p) ▸ h⟩).elim
    · exact congrArg Sum.inr (Subtype.ext ((Eq.symm p).trans h))

theorem Branches.proper [Finite V] (b : Branches G B)
    (out : x ∉ S) (hole : ∀ i, B i ≠ {x}) :
    Nat.card (U ⊕ More B S) < Nat.card V := by
  apply (b.pad S).strict (x := x)
  rintro (i|v)
  · exact hole i
  · intro eq
    have e : v.val = x := Set.singleton_injective eq
    exact out (e ▸ v.property.1)

/-- The minor colouring also gives colours on unused vertices of S.
All contacts with the original branches use this very same witness. -/
theorem Supply.partial_branches [Finite V] (small : Supply G) (conn : G.Connected)
    (b : Branches G B) (out : x ∉ S) (hole : ∀ i, B i ≠ {x}) :
    ∃ c : U ⊕ More B S → Ink,
      ∀ ⦃i j⦄, i ≠ j → Meets G (pad B S i) (pad B S j) → c i ≠ c j :=
  small.branches conn (b.pad S) (b.proper out hole)

end
end FourColor.Augment.Local.Port.Region
