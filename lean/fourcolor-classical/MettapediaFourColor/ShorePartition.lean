import MettapediaFourColor.LocalPortRegionSupply

/-!
# Connected pieces tested by propagation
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

/-- Any predicate propagated by the edges inside a piece is either
everywhere true or everywhere false there. The empty piece is allowed. -/
def Solid (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ t : V → Prop,
    (∀ ⦃i j⦄, i ∈ S → j ∈ S → G.Adj i j → t i → t j) →
    ∀ ⦃i j⦄, i ∈ S → j ∈ S → t i → t j

theorem travel {t : V → Prop}
    (h : ∀ ⦃i j⦄, G.Adj i j → t i → t j)
    (r : G.Reachable x y) : t x → t y := by
  refine r.elim ?_
  intro w
  clear r
  induction w with
  | nil => exact id
  | cons e _ ih => exact fun a => ih (h e a)

theorem solid_iff : Solid G S ↔ (G.induce S).Preconnected := by
  constructor
  · intro h i j
    let t : V → Prop := fun v => ∃ a : v ∈ S, (G.induce S).Reachable i ⟨v,a⟩
    have e : ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y → t x → t y := by
      rintro x y u v a ⟨_,r⟩
      exact ⟨v,r.trans (Adj.reachable (G := G.induce S) a)⟩
    obtain ⟨_,r⟩ := h t e i.property j.property ⟨_,Reachable.rfl⟩
    exact r
  · intro h t ht i j a b
    exact travel (t := fun x : S => t x)
      (fun x y => ht x.property y.property) (h ⟨i,a⟩ ⟨j,b⟩)

theorem Solid.connected (h : Solid G S) (n : S.Nonempty) :
    (G.induce S).Connected := by
  have : Nonempty S := Set.nonempty_coe_sort.mpr n
  exact ⟨solid_iff.mp h⟩

theorem Solid.edge (h : Solid G S) (a : x ∈ S) (b : y ∈ S) (ne : x ≠ y) :
    ∃ z ∈ S, G.Adj x z := by
  by_contra bad
  exact ne (h (x = ·) (fun _ z _ k e r => False.elim (bad ⟨z,k,r.symm ▸ e⟩)) a b rfl)

theorem singleton_solid (G : SimpleGraph V) (x : V) : Solid G {x} := by
  rintro t _ _ _ rfl rfl
  exact id

theorem Solid.union (s : Solid G S) (t : Solid G T)
    (a : x ∈ S) (b : y ∈ T) (e : G.Adj x y) : Solid G (S ∪ T) := by
  intro p h i j u v
  have l := s p (fun _ _ g k => h (Or.inl g) (Or.inl k))
  have r := t p (fun _ _ g k => h (Or.inr g) (Or.inr k))
  rcases u with u | u <;> rcases v with v | v
  · exact l u v
  · exact fun pi => r b v (h (Or.inl a) (Or.inr b) e (l u a pi))
  · exact fun pi => l a v (h (Or.inr b) (Or.inl a) e.symm (r u b pi))
  · exact r u v

/-- No condition on the complement of an individual piece. -/
def Pieces (G : SimpleGraph V) (q : V → U) : Prop :=
  ∀ a, Solid G (RegionOf q a)

def Apart (G : SimpleGraph V) (q : V → U) (a : U) (t : V → Prop) : Prop :=
  ∀ ⦃i j⦄, q i ≠ a → q j ≠ a → G.Adj i j → t i → t j

variable {a : U} {t : V → Prop}

theorem Apart.other (h : Apart G q a t) : Apart G q a (fun i => ¬ t i) :=
  fun _ _ i j e n p => n (h j i e.symm p)

theorem Apart.fibre (h : Apart G q a t) (u : Pieces G q)
    (k : q x ≠ a) (e : q x = q y) : t x → t y := by
  refine u (q x) t ?_ (i := x) (j := y) rfl e.symm
  exact fun _ _ i j => h (fun f => k (Eq.trans (Eq.symm i) f))
    (fun f => k (Eq.trans (Eq.symm j) f))

end
end FourColor.Augment.Local.Port.Region
