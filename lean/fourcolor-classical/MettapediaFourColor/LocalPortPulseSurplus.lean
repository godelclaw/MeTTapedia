import MettapediaFourColor.LocalPortPulsePartition

/-!
# An odd turn needs at most one extra component
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Pulse
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e f : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}
  {X : W → Prop} {C : Set W} {E : Finset G.Dart}

variable [Fintype W]

def oddPiece (E : Finset G.Dart) (C : Set W) :=
  (size C + sides E C) % 2 = 1

variable [G.LocallyFinite] {R : Data G}

theorem visible_bound (l : Law G R x z S) (o : Orient G (· ≠ x) E)
    (ok : Vertex.Proper (holeAt G x) p) (ne : e ≠ f)
    (absent : ∀ C ∈ away G x (sites x p e f), ¬ oddPiece E C) :
    width x p e + width x p f ≤ edges G x p e f + exposed G x p e f ∧
    (∀ C ∈ pieces G (sites x p e f), near G x C → ¬ oddPiece E C →
      width x p e + width x p f < edges G x p e f + exposed G x p e f) := by
  let X := sites x p e f
  have off : ¬ X x := fun v => v.1 rfl
  let k := fun C => if near G x C then 1 else 0
  have counts : exposed G x p e f = ∑ C ∈ pieces G X, k C := by
    simp [exposed,k,X,Finset.sum_boole]
  have edges' : edges G x p e f = (inside E X).card :=
    equal_size (orientation ok ne) (part o off)
  have prices (C) (h : C ∈ pieces G X) :
      size C ≤ sides E C + 1 ∧ (¬oddPiece E C → size C ≤ sides E C) := by
    have hc := per_component l o off (sparse ok _ _) h
    refine ⟨hc,?_⟩
    unfold oddPiece
    omega
  have le (C) (h : C ∈ pieces G X) : size C ≤ sides E C + k C := by
    by_cases v : near G x C
    · simpa only [k,ite_eq_left v] using (prices C h).1
    have no := absent C (Finset.mem_filter.mpr ⟨h,v⟩)
    simpa only [k,ite_eq_right v,add_zero] using (prices C h).2 no
  rw [← widths x p ne,edges',counts,← partition_sides o off,← partition_size G X,
    ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum le,?_⟩
  intro C h v b
  exact Finset.sum_lt_sum le ⟨C,h,by
    simp only [k,ite_eq_left v]
    exact Nat.lt_succ_of_le ((prices C h).2 b)⟩

/-- Among one specified visible component and all the hidden
components of the complementary pairs, one has odd Euler parity. -/
theorem supply (l : Law G R x z S) (o : Orient G (· ≠ x) E)
    (hp : p ∈ S) (m : Readout p z a b c d) :
    oddPiece E (piece G (sites x p a c) (z 0)) ∨
    (∃ C ∈ away G x (sites x p a c), oddPiece E C) ∨
    (∃ C ∈ away G x (sites x p b d), oddPiece E C) := by
  by_contra! h
  have ok := l.closed.good _ hp
  have hi : sites x p a c (z 0) := ⟨(l.ring.center _).ne.symm,.inl m.first⟩
  have u := (visible_bound l o ok m.ac h.2.1).2 _ (present G hi)
    ⟨_,self G hi,l.ring.center _⟩ h.1
  have v := (visible_bound l o ok m.bd h.2.2).1
  have e := tight l hp m
  have k := e.ac
  have j := e.bd
  have w := (eight l.toLocked hp m).2.2.2.2.1
  unfold Exact at k j
  rw [e.ac2] at u
  omega


end
end FourColor.Augment.Local.Port.Vertex.Tally.Pulse
