import MettapediaFourColor.ShoreQuotient

/-!
# Extending disjoint connected branches to a partition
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

/-- The nonempty, connected, pairwise disjoint sets of a minor model. -/
structure Branches (G : SimpleGraph V) (B : U → Set V) : Prop where
  occupied : ∀ i, (B i).Nonempty
  solid : ∀ i, Solid G (B i)
  separate : ∀ ⦃i j x⦄, x ∈ B i → x ∈ B j → i = j

variable {B : U → Set V}

theorem Branches.add (b : Branches G B) {i} (h : x ∈ B i) (e : G.Adj x y)
    (fresh : ¬ ∃ j, y ∈ B j) :
    ∃ C : U → Set V, Branches G C ∧ (∀ j, B j ⊆ C j) ∧ y ∈ C i ∧
      ∀ ⦃j v⦄, v ∈ C j → v ∈ B j ∨ v = y := by
  let C := fun j => if i = j then B i ∪ {y} else B j
  have yes : C i = B i ∪ {y} := ite_eq_left rfl
  have no {j} (d : i ≠ j) : C j = B j := ite_eq_right d
  have mem {j v} (m : v ∈ C j) : v ∈ B j ∨ v = y ∧ i = j := by
    by_cases k : i = j
    · subst j
      rw [yes] at m
      exact m.imp_right (fun g => ⟨g,rfl⟩)
    · rw [no k] at m
      exact Or.inl m
  have inc (j) : B j ⊆ C j := by
    by_cases k : i = j
    · subst j
      rw [yes]
      exact Set.subset_union_left
    · rw [no k]
  refine ⟨C,⟨fun j => (b.occupied j).mono (inc j),?_,?_⟩,inc,by
    rw [yes]
    exact Or.inr rfl,fun _ _ m => (mem m).imp_right And.left⟩
  · intro j
    by_cases k : i = j
    · subst j
      rw [yes]
      exact (b.solid _).union (singleton_solid G y) h rfl e
    · rw [no k]
      exact b.solid _
  · intro j k v mj mk
    rcases mem mj with g | ⟨g,d⟩ <;> rcases mem mk with l | ⟨l,f⟩
    · exact b.separate g l
    · exact (fresh ⟨j,l ▸ g⟩).elim
    · exact (fresh ⟨k,g ▸ l⟩).elim
    · exact d.symm.trans f

theorem Branches.cover [Finite V] [Nonempty U] (b : Branches G B) (conn : G.Connected) :
    ∃ q : V → U, Pieces G q ∧ ∀ ⦃i v⦄, v ∈ B i → q v = i := by
  let : Fintype V := Fintype.ofFinite _
  let holes (C : U → Set V) := Finset.univ.filter fun v => ¬ ∃ i, v ∈ C i
  suffices ∀ n, ∀ {C : U → Set V}, (holes C).card = n → Branches G C →
      ∃ q : V → U, Pieces G q ∧ ∀ ⦃i v⦄, v ∈ C i → q v = i from this _ rfl b
  intro n
  induction n using Nat.strong_induction_on with
  | ind _ ih =>
    rintro C rfl c
    by_cases done : ∀ v, ∃ i, v ∈ C i
    · choose q hq using done
      have fix : ∀ ⦃i v⦄, v ∈ C i → q v = i := fun _ v hv => c.separate (hq v) hv
      refine ⟨q,?_,fix⟩
      intro i
      have eq : RegionOf q i = C i := by
        ext v
        exact ⟨fun h => (show q v = i from h) ▸ hq v,fun h => fix h⟩
      rw [eq]
      exact c.solid _
    let A : Set V := {v | ∃ i, v ∈ C i}
    obtain ⟨i⟩ := ‹Nonempty U›
    obtain ⟨v,hv⟩ := c.occupied i
    obtain ⟨x,⟨j,hx⟩,y,hy,e⟩ :=
      Wheel.crossing_edge (A := A) conn (x := v) ⟨i,hv⟩ (Classical.not_forall.mp done)
    obtain ⟨D,d,sub,yj,_⟩ := c.add hx e hy
    have decrease : (holes D).card < (holes C).card := by
      have key (E : U → Set V) (w) : w ∈ holes E ↔ ¬ ∃ j, w ∈ E j := by simp [holes]
      refine Finset.card_lt_card ⟨?_,fun inc => ?_⟩
      · intro w hw
        exact (key _ _).mpr fun ⟨l,g⟩ => (key _ _).mp hw ⟨l,sub l g⟩
      · exact (key _ y).mp (inc ((key _ y).mpr hy)) ⟨j,yj⟩
    obtain ⟨q,p,fix⟩ := ih _ decrease rfl d
    exact ⟨q,p,fun k _ hk => fix (sub k hk)⟩

end
end FourColor.Augment.Local.Port.Region
