import MettapediaFourColor.NativeEarBatchSupply
import MettapediaFourColor.NativeSimpleRealization
import MettapediaFourColor.SourceConnectedFibres

/-!
# Joint native ear deletion is one exact original-source quotient

All selected three-valent vertices are adjacent to a retained core.
They are mapped into that core together. Every other vertex uses its
actual retained label. The rim triangle of each ear preserves every
projected edge, and the core fibre is a connected star. These facts
compose with connected original source fibres and singleton exteriors.
The existing batch construction supplies the spherical map, complete
shared reconstruction and exact six-dart drop per ear.
-/
namespace FourColor.SourceJointEarAbsorption
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (selected : Finset V)
  (F : NativeEarBatch.Form R selected) (core : V) (kept : core ∉ selected)

def marker : F.Vertex := (F.covers core kept).choose

theorem marker_value : F.vertexMap (marker R selected F core kept) = core :=
  (F.covers core kept).choose_spec

local notation "c" => marker R selected F core kept

def project (v : V) : F.Vertex :=
  if h : v ∈ selected then c else (F.covers v h).choose

local notation "P" => project R selected F core kept

theorem removed (v : V) (inside : v ∈ selected) : P v = c := by
  simp only [project,dite_eq_left inside]

theorem value (v : V) (outside : v ∉ selected) : F.vertexMap (P v) = v := by
  simp only [project,dite_eq_right outside]
  exact (F.covers v outside).choose_spec

theorem retained (v : F.Vertex) : P (F.vertexMap v) = v :=
  F.vertexInjective (value R selected F core kept _ (F.survives v))

theorem core_image : P core = c := by
  unfold project marker
  rw [dite_eq_right kept]

theorem onto : Function.Surjective P := fun v =>
  ⟨F.vertexMap v,retained R selected F core kept v⟩

theorem core_fibre (v : V) : P v = c ↔ v = core ∨ v ∈ selected := by
  constructor
  · intro same
    by_cases inside : v ∈ selected
    · exact Or.inr inside
    · exact Or.inl ((value R selected F core kept v inside).symm.trans
        ((congrArg F.vertexMap same).trans (marker_value R selected F core kept)))
  · rintro (same | inside)
    · rw [same]
      exact core_image R selected F core kept
    · exact removed R selected F core kept v inside

theorem single_core : SourceConnectedFibres.SingleCore P c := by
  intro u v same
  by_cases first : u ∈ selected
  · exact Or.inr (removed R selected F core kept u first)
  · by_cases second : v ∈ selected
    · exact Or.inr (same.trans (removed R selected F core kept v second))
    · exact Or.inl ((value R selected F core kept u first).symm.trans
        ((congrArg F.vertexMap same).trans (value R selected F core kept v second)))

variable (geometry : Geometry R)
  (three : ∀ v ∈ selected, degree R v = 3)
  (near : ∀ v ∈ selected, (rotationPrimalGraph R).Adj core v)

include geometry three near in
theorem bridge (u : V) (inside : u ∈ selected) (v : V) (away : v ≠ core)
    (edge : (rotationPrimalGraph R).Adj u v) : (rotationPrimalGraph R).Adj core v := by
  obtain ⟨d,atEar,atCore⟩ := (near u inside).symm
  have nativeThree : degree R (R.vertOf d) = 3 := by rw [atEar]; exact three u inside
  have first : NativeThreeStar.neighbour R d 0 = core := atCore
  obtain ⟨e,source,target⟩ := edge
  obtain ⟨i,same⟩ := NativeThreeStar.hub_dart R d geometry nativeThree e
    (source.trans atEar.symm)
  have last : NativeThreeStar.neighbour R d i = v :=
    (congrArg (fun x => R.vertOf (R.alpha x)) same).trans target
  have notZero : i ≠ 0 := by
    intro zero
    rw [zero,first] at last
    exact away last.symm
  rw [← first,← last]
  exact NativeThreeStar.neighbour_adj R d geometry nativeThree 0 i (Ne.symm notZero)

include geometry three near in
theorem projected_edge {u v : V} (edge : (rotationPrimalGraph R).Adj u v)
    (different : P u ≠ P v) : (rotationPrimalGraph F.map).Adj (P u) (P v) := by
  have from_removed (u v : V) (inside : u ∈ selected) (outside : v ∉ selected)
      (edge : (rotationPrimalGraph R).Adj u v) (different : P u ≠ P v) :
      (rotationPrimalGraph F.map).Adj (P u) (P v) := by
    have away : v ≠ core := by
      intro same
      apply different
      rw [removed R selected F core kept u inside,same,core_image]
    apply (F.adjacency _ _).mpr
    rw [removed R selected F core kept u inside,marker_value,
      value R selected F core kept v outside]
    exact bridge R selected core geometry three near u inside v away edge
  by_cases first : u ∈ selected
  · by_cases second : v ∈ selected
    · exact (different ((removed R selected F core kept u first).trans
        (removed R selected F core kept v second).symm)).elim
    · exact from_removed u v first second edge different
  · by_cases second : v ∈ selected
    · exact (from_removed v u second first edge.symm different.symm).symm
    · apply (F.adjacency _ _).mpr
      rwa [value R selected F core kept u first,value R selected F core kept v second]

include geometry three near in
theorem graph : (rotationPrimalGraph R).map P = rotationPrimalGraph F.map := by
  ext a b
  constructor
  · rintro ⟨different,u,v,edge,left,right⟩
    have result := projected_edge R selected F core kept geometry three near edge
      (by rwa [left,right])
    rwa [left,right] at result
  · intro edge
    have old := (F.adjacency a b).mp edge
    have mapped := SimpleGraph.map_adj_apply' (f := P) old
      (by simpa only [retained] using edge.ne)
    simpa only [retained] using mapped

include near in
theorem core_connected : ((rotationPrimalGraph R).induce {v | P v = c}).Connected := by
  let root : {v | P v = c} := ⟨core,core_image R selected F core kept⟩
  let : Nonempty {v | P v = c} := ⟨root⟩
  have reaches (v : {v | P v = c}) :
      ((rotationPrimalGraph R).induce {v | P v = c}).Reachable v root := by
    rcases (core_fibre R selected F core kept v.val).mp v.property with same | inside
    · have equal : v = root := Subtype.ext same
      rw [equal]
    · exact (show ((rotationPrimalGraph R).induce {v | P v = c}).Adj v root
        from (near v.val inside).symm).reachable
  exact ⟨fun u v => (reaches u).trans (reaches v).symm⟩

include near in
theorem connected_fibres : SourceConnectedFibres.Connected (rotationPrimalGraph R) P :=
  SourceConnectedFibres.of_single_core (rotationPrimalGraph R) P c
    (single_core R selected F core kept) (core_connected R selected F core kept near).preconnected

theorem simple (old : NativeSimpleCore.Simple R) : NativeSimpleCore.Simple F.map := by
  intro a b source target
  apply F.injective
  apply old
  · exact (F.source_preserved a).symm.trans
      ((congrArg F.vertexMap source).trans (F.source_preserved b))
  · rw [← F.edge_preserved a,← F.edge_preserved b]
    exact (F.source_preserved (F.map.alpha a)).symm.trans
      ((congrArg F.vertexMap target).trans (F.source_preserved (F.map.alpha b)))

include near in
theorem core_degree (old : degree R core = 2 * selected.card + 6) :
    degree F.map c = selected.card + 6 := by
  have balance := F.degree_balance c
  rw [marker_value] at balance
  have all : selected.filter (fun u => (rotationPrimalGraph R).Adj u core) = selected := by
    apply Finset.filter_eq_self.mpr
    intro u member
    exact (near u member).symm
  rw [all,old] at balance
  omega

variable {X : Type} (G : SimpleGraph X) (q : X → V)

include geometry three near in
theorem source_graph (observed : G.map q = rotationPrimalGraph R) :
    G.map (P ∘ q) = rotationPrimalGraph F.map := by
  rw [← SimpleGraph.map_map,observed,graph R selected F core kept geometry three near]

include near in
theorem source_fibres (observed : G.map q = rotationPrimalGraph R)
    (old : SourceConnectedFibres.Connected G q) :
    SourceConnectedFibres.Connected G (P ∘ q) := by
  apply SourceConnectedFibres.comp G q old P
  rw [observed]
  exact connected_fibres R selected F core kept near

theorem source_single (old : SourceConnectedFibres.SingleCore q core) :
    SourceConnectedFibres.SingleCore (P ∘ q) c :=
  SourceConnectedFibres.single_comp q core old P c
    (single_core R selected F core kept) (core_image R selected F core kept)

end
end FourColor.SourceJointEarAbsorption
