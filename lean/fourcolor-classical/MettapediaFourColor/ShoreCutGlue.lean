import MettapediaFourColor.ShoreCollapse

/-!
# One permutation joins both sides of a cut vertex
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

/-- Equality is prescribed exactly on the collapsed edges. -/
def OnPieces (G : SimpleGraph V) (q : V → U) (p : V → Ink) : Prop :=
  ∀ ⦃i j⦄, G.Adj i j → (p i = p j ↔ q i = q j)

variable {a : U} {t : V → Prop} {r : V} {p s : V → Ink}

theorem OnPieces.same (h : OnPieces G q p) (u : Pieces G q)
    (e : q x = q y) : p x = p y :=
  u (q x) (fun z => p x = p z)
    (fun _ _ i j z b => b.trans ((h z).mpr (Eq.trans i (Eq.symm j))))
    (i := x) (j := y) rfl e.symm rfl

theorem OnPieces.on_side (hp : OnPieces G (absorb q a t) p) (e : G.Adj x y)
    (l : q x = a ∨ ¬ t x) (k : q y = a ∨ ¬ t y) : p x = p y ↔ q x = q y := by
  have fix {z} (h : q z = a ∨ ¬ t z) : absorb q a t z = q z := by
    rcases h with k | k
    · exact (absorbed.mpr (Or.inl k)).trans k.symm
    · exact ite_eq_right k
  rw [hp e,fix l,fix k]

theorem Apart.join (h : Apart G q a t) (u : Pieces G q)
    (conn : G.Connected) (hr : q r = a)
    (hp : OnPieces G (absorb q a t) p)
    (hs : OnPieces G (absorb q a (fun i => ¬ t i)) s) :
    ∃ c, OnPieces G q c := by
  let σ := Equiv.swap (s r) (p r)
  let c i := if t i then σ (s i) else p i
  have agree {i} (b : q i = a) : σ (s i) = p i := by
    have e := b.trans hr.symm
    rw [hs.same (h.other.pieces u conn hr) (h.other.respects u e),
      hp.same (h.pieces u conn hr) (h.respects u e)]
    exact Equiv.swap_apply_left _ _
  have l {i} (k : q i = a ∨ ¬ t i) : c i = p i := by
    by_cases v : t i
    · exact (ite_eq_left v).trans (agree (k.resolve_right (not_not.mpr v)))
    · exact ite_eq_right v
  have g {i} (k : q i = a ∨ ¬ ¬ t i) : c i = σ (s i) := by
    by_cases v : t i
    · exact ite_eq_left v
    · exact (ite_eq_right v).trans (agree (k.resolve_right (fun k => k v))).symm
  refine ⟨c,?_⟩
  intro i j e
  by_cases b : (q i = a ∨ ¬ t i) ∧ (q j = a ∨ ¬ t j)
  · rw [l b.1,l b.2]
    exact hp.on_side e b.1 b.2
  have k : (q i = a ∨ ¬ ¬ t i) ∧ (q j = a ∨ ¬ ¬ t j) := by
    constructor
    · refine or_iff_not_imp_left.mpr fun n f => b ⟨Or.inr f,?_⟩
      exact or_iff_not_imp_left.mpr fun n' => h.other n n' e f
    · refine or_iff_not_imp_left.mpr fun n f => b ⟨?_,Or.inr f⟩
      exact or_iff_not_imp_left.mpr fun n' => h.other n n' e.symm f
  rw [g k.1,g k.2,σ.injective.eq_iff]
  exact hs.on_side e k.1 k.2

end
end FourColor.Augment.Local.Port.Region
