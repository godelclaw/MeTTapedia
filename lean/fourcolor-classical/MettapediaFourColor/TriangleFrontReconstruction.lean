import MettapediaFourColor.TriangleFront

/-!
# Simultaneous changes across a triangle front

Every retained three-colouring works for all the additional contacts
between differently forced vertices at once. Conversely a contact
between equally forced vertices rules out the prescribed support in
every graph preserving the old retained edges. The support is fixed
throughout this equivalence.
-/
namespace FourColor.TriangleFront
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} (T : Seed G S)

abbrev Outside (G : SimpleGraph V) (S : Finset V) := G.induce (↑S : Set V)ᶜ

def Independent (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

def Compatible (H : SimpleGraph V) : Prop :=
  Independent H S ∧ ∀ x y, x ∉ S → y ∉ S → H.Adj x y →
    G.Adj x y ∨ ∃ i j, Signal T x i ∧ Signal T y j ∧ i ≠ j

/-- Naming the seed triangle in an arbitrary retained field is injective. -/
theorem read (C : (Outside G S).Coloring (Fin 3))
    {x : V} (hx : x ∉ S) {i : Fin 3} (s : Signal T x i) :
    C ⟨x,hx⟩ = C ⟨T.vertex i,T.kept i⟩ := by
  classical
  let c (v : V) : Fin 3 := if h : v ∈ S then 0 else C ⟨v,h⟩
  have proper (a b) (ha : a ∉ S) (hb : b ∉ S) (e : G.Adj a b) : c a ≠ c b := by
    simp only [c,dite_eq_right ha,dite_eq_right hb]
    exact C.valid (show (Outside G S).Adj ⟨a,ha⟩ ⟨b,hb⟩ from e)
  simpa only [c,dite_eq_right hx,dite_eq_right (T.kept i)] using forced T c proper s

theorem simultaneously (C : (Outside G S).Coloring (Fin 3)) :
    ∃ c : V → Fin 4,
      (∀ v : ↥(↑S : Set V)ᶜ, c v.val = (C v).castSucc) ∧ (∀ v ∈ S, c v = 3) ∧
      ∀ H : SimpleGraph V, Compatible T H → ∀ x y, H.Adj x y → c x ≠ c y := by
  let c := IndependentThreeColourExtension.value G ↑S C
  have keep := IndependentThreeColourExtension.value_kept G ↑S C
  have restore (v) (hv : v ∈ S) : c v = 3 :=
    IndependentThreeColourExtension.value_removed G ↑S C hv
  have diff (x) (hx : x ∉ S) : c x ≠ 3 := by
    rw [show c x = (C ⟨x,hx⟩).castSucc from keep ⟨x,hx⟩]
    intro eq
    have le := (C ⟨x,hx⟩).isLt
    exact (Nat.ne_of_lt le) (congrArg Fin.val eq)
  refine ⟨c,keep,restore,?_⟩
  intro H compatible x y edge
  by_cases hx : x ∈ S
  · have hy : y ∉ S := fun h => compatible.1 x hx y h edge
    rw [restore x hx]
    exact (diff y hy).symm
  by_cases hy : y ∈ S
  · rw [restore y hy]
    exact diff x hx
  have split : C ⟨x,hx⟩ ≠ C ⟨y,hy⟩ := by
    rcases compatible.2 x y hx hy edge with old | ⟨i,j,a,b,ne⟩
    · exact C.valid (show (Outside G S).Adj ⟨x,hx⟩ ⟨y,hy⟩ from old)
    rw [read T C hx a,read T C hy b]
    exact C.valid (show (Outside G S).Adj ⟨T.vertex i,T.kept i⟩ ⟨T.vertex j,T.kept j⟩
      from T.triangle i j ne)
  change IndependentThreeColourExtension.value G ↑S C x ≠
    IndependentThreeColourExtension.value G ↑S C y
  rw [keep ⟨x,hx⟩,keep ⟨y,hy⟩]
  exact fun eq => split (Fin.ext (congrArg (fun z : Fin 4 => z.val) eq))

/-- If all changed contacts are reached and the old retained edges survive,
pairwise separation is also necessary. All pairs refer to one common field. -/
theorem contacts_iff (H : SimpleGraph V) (independent : Independent H S)
    (preserved : ∀ x y, x ∉ S → y ∉ S → G.Adj x y → H.Adj x y)
    (lit : ∀ x y, x ∉ S → y ∉ S → H.Adj x y → ¬ G.Adj x y → Lit T x ∧ Lit T y)
    (source : (Outside G S).Colorable 3) :
    (Outside H S).Colorable 3 ↔ Compatible T H := by
  constructor
  · rintro ⟨D⟩
    let C : (Outside G S).Coloring (Fin 3) := .mk (fun v => D v) (by
      intro a b edge
      exact D.valid (show (Outside H S).Adj a b from preserved a b a.property b.property edge))
    refine ⟨independent,?_⟩
    intro x y hx hy edge
    by_cases old : G.Adj x y
    · exact Or.inl old
    obtain ⟨⟨i,a⟩,⟨j,b⟩⟩ := lit x y hx hy edge old
    refine Or.inr ⟨i,j,a,b,?_⟩
    rintro rfl
    exact D.valid (show (Outside H S).Adj ⟨x,hx⟩ ⟨y,hy⟩ from edge)
      ((read T C hx a).trans (read T C hy b).symm)
  · intro compatible
    obtain ⟨C⟩ := source
    obtain ⟨c,keep,_,all⟩ := simultaneously T C
    refine ⟨.mk (fun v => C v) ?_⟩
    intro a b e eq
    apply all H compatible a b e
    rw [keep a,keep b,eq]

/-- Every departure from a reduction must show a clash or a residual
subgraph with two internal neighbours per vertex, for every eligible seed. -/
def Stalled (G : SimpleGraph V) : Prop := ∀ S : Finset V, Independent G S →
  (∃ d : G.Dart, d.fst ∈ S) → ∀ T : Seed G S, Clash T ∨ Residue T

variable [Finite V]

theorem strict_darts (G : SimpleGraph V) (S : Finset V) (lost : ∃ d : G.Dart, d.fst ∈ S) :
    Nat.card (Outside G S).Dart < Nat.card G.Dart := by
  let lift (d : (Outside G S).Dart) : G.Dart := ⟨(d.fst.val,d.snd.val),d.adj⟩
  classical
  let := Fintype.ofFinite V
  simp only [Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective lift
  · intro a b same
    exact SimpleGraph.Dart.ext a b
      (Prod.ext (Subtype.ext (congrArg (fun d : G.Dart => d.fst) same))
        (Subtype.ext (congrArg (fun d : G.Dart => d.snd) same)))
  · intro all
    obtain ⟨d,lost⟩ := lost
    obtain ⟨e,eq⟩ := all d
    have same : e.fst.val = d.fst := congrArg (fun d : G.Dart => d.fst) eq
    exact e.fst.property (by rwa [same])

theorem reduction (step : ¬ Stalled G) :
    ∃ (S : Finset V) (T : Seed G S), Independent G S ∧
      Nat.card (Outside G S).Dart < Nat.card G.Dart ∧
      ∃ (C : (Outside G S).Coloring (Fin 3)) (c : G.Coloring (Fin 4)),
        (∀ v : ↥(↑S : Set V)ᶜ, c v.val = (C v).castSucc) ∧
        (∀ v ∈ S, c v = 3) ∧
        ∀ H : SimpleGraph V, Compatible T H → ∀ x y, H.Adj x y → c x ≠ c y := by
  unfold Stalled at step
  push Not at step
  obtain ⟨S,independent,lost,T,safe,thin⟩ := step
  obtain ⟨C⟩ := retained T safe thin
  obtain ⟨c,keep,restore,all⟩ := simultaneously T C
  have good : Compatible T G := ⟨independent,fun _ _ _ _ e => Or.inl e⟩
  exact ⟨S,T,independent,strict_darts G S lost,C,.mk c (fun e => all G good _ _ e),
    keep,restore,all⟩

theorem colourable (step : ¬ Stalled G) : G.Colorable 4 := by
  obtain ⟨_,_,_,_,_,c,_⟩ := reduction step
  exact ⟨c⟩

end FourColor.TriangleFront
