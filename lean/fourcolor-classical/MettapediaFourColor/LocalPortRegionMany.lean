import MettapediaFourColor.LocalPortRegionIdentify

/-!
# An unbounded simultaneous selection theorem

Choose any set of openings with more edges than unordered pairs
of demands. At some opening a single partner meets every demand.
In particular the number of demands grows with the graph, and
the conclusion retains the actual partner and the opening.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
variable {ι : Type} {P : ι → Face D → Ink}

/-- Success at an allowed opening, with both matchings retained. -/
def Selected (K : SimpleGraph V) {D : Data K} (P : ι → Face D → Ink) (e : Sym2 V) :=
  ∃ d : K.Dart, ∃ F H, d.edge = e ∧ Partner K F H d.fst d.snd ∧ ∀ r, Hits D F (P r)

include sphere g in
theorem alternative (tests : ∀ r, Demand D (P r))
    (d : K.Dart) (t : Partner K F H d.fst d.snd) :
    (∀ r, Hits D F (P r)) ∨ (∀ r, Hits D H (P r)) ∨
      ∃ S : Finset ι, S.card = 2 ∧ Identifies P S d.edge := by
  classical
  by_cases a : ∀ r, Hits D F (P r)
  · exact .inl a
  by_cases b : ∀ r, Hits D H (P r)
  · exact .inr (.inl b)
  simp only [hits_iff] at a b
  push Not at a b
  obtain ⟨r,u⟩ := a
  obtain ⟨s,v⟩ := b
  obtain ⟨ne,z⟩ := identify sphere g (d := d) tests t u v
  exact .inr (.inr ⟨{r,s},Finset.card_pair ne,z⟩)

theorem bound_pairs [Fintype ι] (P : ι → Face D → Ink) (E : Finset (Sym2 V))
    (label : ∀ e ∈ E, ∃ S : Finset ι, S.card = 2 ∧ Identifies P S e) :
    E.card ≤ (Fintype.card ι).choose 2 := by
  classical
  choose! f card unique using label
  have sub : E.image f ⊆ Finset.univ.powersetCard 2 := by
    intro S h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,card e he⟩
  have inj : Set.InjOn f E := by
    intro e he b hb eq
    exact (unique e he).unique (eq.symm ▸ unique b hb)
  simpa only [Finset.card_image_of_injOn inj,Finset.card_powersetCard,Finset.card_univ]
    using Finset.card_le_card sub

include sphere g in
theorem choose_opening [Fintype ι] (P : ι → Face D → Ink) (tests : ∀ r, Demand D (P r))
    (E : Finset (Sym2 V))
    (openings : ∀ e ∈ E, ∃ d : K.Dart, ∃ F H, d.edge = e ∧ Partner K F H d.fst d.snd)
    (many : (Fintype.card ι).choose 2 < E.card) :
    ∃ e ∈ E, Selected K P e := by
  by_contra fail
  apply many.not_ge
  apply bound_pairs P
  intro e he
  obtain ⟨d,F,H,rfl,t⟩ := openings e he
  rcases alternative sphere g tests d t with u|u|u
  · exact (fail ⟨_,he,d,F,H,rfl,t,u⟩).elim
  · exact (fail ⟨_,he,d,H,F,rfl,t.symm,u⟩).elim
  exact u

include sphere g in
theorem many [Fintype ι] (P : ι → Face D → Ink) (tests : ∀ r, Demand D (P r))
    (all : ∀ i j, K.Adj i j → ∃ F H, Partner K F H i j)
    (room : (Fintype.card ι).choose 2 < K.edgeFinset.card) :
    ∃ e ∈ K.edgeFinset, Selected K P e := by
  apply choose_opening sphere g P tests _ _ room
  rintro ⟨i,j⟩ he
  have e : K.Adj i j := by simpa using he
  obtain ⟨F,H,t⟩ := all i j e
  exact ⟨⟨(i,j),e⟩,F,H,rfl,t⟩

include sphere g in
theorem eight (P : Fin 8 → Face D → Ink) (tests : ∀ r, Demand D (P r))
    (all : ∀ i j, K.Adj i j → ∃ F H, Partner K F H i j)
    (size : 20 ≤ Fintype.card V) :
    ∃ e ∈ K.edgeFinset, Selected K P e := by
  apply many sphere g P tests all
  have eq := K.sum_degrees_eq_twice_card_edges
  simp only [g.cubic,Finset.sum_const,Finset.card_univ,smul_eq_mul] at eq
  rw [show (Fintype.card (Fin 8)).choose 2 = 28 by decide +kernel]
  omega


end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
