import MettapediaFourColor.ShorePartition

/-!
# Collapsing a side of a separating piece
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

variable {a : U} {t : V → Prop} {r : V}

/-- Absorb the selected components of the complement into the separator. -/
def absorb (q : V → U) (a : U) (t : V → Prop) (i : V) : U :=
  if t i then a else q i

theorem absorbed : absorb q a t x = a ↔ q x = a ∨ t x := by
  by_cases h : t x <;> simp [absorb,h]

theorem Apart.respects (h : Apart G q a t) (u : Pieces G q)
    (e : q x = q y) : absorb q a t x = absorb q a t y := by
  by_cases k : q x = a
  · exact (absorbed.mpr (Or.inl k)).trans (absorbed.mpr (Or.inl (e.symm.trans k))).symm
  have eq := Iff.intro (h.fibre u k e) (h.fibre u (e ▸ k) e.symm)
  simp only [absorb,e,eq]

theorem Apart.separator (h : Apart G q a t) (u : Pieces G q)
    (conn : G.Connected) (hr : q r = a) : Solid G (RegionOf (absorb q a t) a) := by
  intro p hp i j hi hj
  let f (z : V) := if absorb q a t z = a then z else r
  have fix {z : V} (e : absorb q a t z = a) : f z = z := ite_eq_left e
  have off {z : V} (e : absorb q a t z ≠ a) : f z = r := ite_eq_right e
  have inside {z : V} (e : q z = a) : absorb q a t z = a :=
    absorbed.mpr (Or.inl e)
  have on := u a p (fun _ _ g k => hp (inside g) (inside k))
  have anchor {v w : V} (e : G.Adj v w)
      (b : absorb q a t v = a) (c : absorb q a t w ≠ a) : q v = a := by
    by_contra n
    exact c (absorbed.mpr (Or.inr (h n (fun z => c (inside z)) e
      ((absorbed.mp b).resolve_left n))))
  have prop : ∀ ⦃v w⦄, G.Adj v w → p (f v) → p (f w) := by
    intro v w e
    by_cases b : absorb q a t v = a
    · rw [fix b]
      by_cases c : absorb q a t w = a
      · rw [fix c]
        exact hp b c e
      · rw [off c]
        exact on (anchor e b c) hr
    · rw [off b]
      by_cases c : absorb q a t w = a
      · rw [fix c]
        exact on hr (anchor e.symm c b)
      · rw [off c]
        exact id
  have out := travel (t := fun z => p (f z)) prop (conn i j)
  change p (f i) → p (f j) at out
  rwa [fix hi,fix hj] at out

theorem Apart.pieces (h : Apart G q a t) (u : Pieces G q)
    (conn : G.Connected) (hr : q r = a) : Pieces G (absorb q a t) := by
  intro b
  by_cases k : b = a
  · subst b
    exact h.separator u conn hr
  intro p hp i j g l
  have raw {z : V} (e : absorb q a t z = b) : q z = b := by
    unfold absorb at e
    split at e
    · exact (k e.symm).elim
    · exact e
  have orig {z : V} (e : q z = b) : absorb q a t z = b :=
    (h.respects u (e.trans (raw g).symm)).trans g
  exact u b p (fun _ _ v w => hp (orig v) (orig w)) (raw g) (raw l)

variable [Fintype V]

/-- Count ordered pairs still distinguished by the partition. -/
def splitPairs (q : V → U) : Finset (V × V) :=
  Finset.univ.filter fun p => q p.1 ≠ q p.2

theorem Apart.decrease (h : Apart G q a t) (u : Pieces G q)
    (hr : q r = a) (n : q x ≠ a) (tx : t x) :
    (splitPairs (absorb q a t)).card < (splitPairs q).card := by
  apply Finset.card_lt_card
  have key (f : V → U) (i j : V) : (i,j) ∈ splitPairs f ↔ f i ≠ f j := by
    simp [splitPairs]
  refine ⟨?_,fun sub => ?_⟩
  · rintro ⟨i,j⟩ m
    exact (key _ i j).mpr fun e => (key _ i j).mp m (h.respects u e)
  · exact (key _ x r).mp (sub ((key _ x r).mpr (hr.symm ▸ n)))
      ((absorbed.mpr (Or.inr tx)).trans (absorbed.mpr (Or.inl hr)).symm)

end
end FourColor.Augment.Local.Port.Region
