import MettapediaFourColor.NativeEightOddColouring
import MettapediaFourColor.NativeEarBatchSupply

/-!
# Joint paid ears enter a closed native colouring domain

Choose any finite independent family of three-valent vertices adjacent to
one retained core. Their noncore neighbour sets are disjoint. One odd
neighbour pays for each ear; the other can become newly odd. Joint deletion
therefore lowers the odd count by at least the number of selected ears.
The actual smaller sphere retains complete shared colouring witnesses.
-/
namespace FourColor.NativePaidEarBatch
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

structure Data {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (R : RotationSystem.{0, 0, 0} V E) (core : V) where
  selected : Finset V
  core_kept : core ∉ selected
  three : ∀ v ∈ selected, degree R v = 3
  independent : ∀ u ∈ selected, ∀ v ∈ selected, ¬ (rotationPrimalGraph R).Adj u v
  near : ∀ u ∈ selected, (rotationPrimalGraph R).Adj core u
  payment : selected → V
  other : selected → V
  payment_away : ∀ u, payment u ≠ core
  payment_edge : ∀ u, (rotationPrimalGraph R).Adj u.val (payment u)
  paid : ∀ u, Odd (degree R (payment u))
  cover : ∀ u : selected, ∀ v, (rotationPrimalGraph R).Adj u.val v →
    v = core ∨ v = payment u ∨ v = other u
  separated : ∀ u v : selected, ∀ x, x ≠ core →
    (rotationPrimalGraph R).Adj u.val x → (rotationPrimalGraph R).Adj v.val x → u = v

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (P : Data R core)

def payments : Finset V := Finset.univ.image P.payment
def others : Finset V := Finset.univ.image P.other

theorem payment_survives (u : P.selected) : P.payment u ∉ P.selected := by
  intro member
  exact P.independent u.val u.property (P.payment u) member (P.payment_edge u)

theorem payment_injective : Function.Injective P.payment := by
  intro u v same
  apply P.separated u v (P.payment u) (P.payment_away u) (P.payment_edge u)
  rw [same]
  exact P.payment_edge v

theorem payments_card : (payments R core P).card = P.selected.card := by
  rw [payments,Finset.card_image_of_injective _ (payment_injective R core P)]
  simp only [Finset.card_univ,Fintype.card_coe]

theorem payments_disjoint : Disjoint P.selected (payments R core P) := by
  apply Finset.disjoint_left.mpr
  intro x selected paid
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp paid
  exact payment_survives R core P u selected

theorem erased_odd : P.selected ∪ payments R core P ⊆ NativeCoreParity.oddOutside R core := by
  intro v member
  rcases Finset.mem_union.mp member with selected | paid
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · exact fun same => P.core_kept (same ▸ selected)
    · rw [P.three v selected]
      decide
  · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp paid
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.payment_away u,P.paid u⟩

variable (F : NativeEarBatch.Form R P.selected)

def marker : F.Vertex := (F.covers core P.core_kept).choose

theorem marker_value : F.vertexMap (marker R core P F) = core :=
  (F.covers core P.core_kept).choose_spec

theorem vertex_count : Nat.card F.Vertex + P.selected.card = Fintype.card V := by
  let map : F.Vertex → (P.selectedᶜ : Finset V) :=
    fun v => ⟨F.vertexMap v,Finset.mem_compl.mpr (F.survives v)⟩
  have injective : Function.Injective map := by
    intro u v same
    exact F.vertexInjective (congrArg Subtype.val same)
  have onto : Function.Surjective map := by
    intro v
    obtain ⟨u,same⟩ := F.covers v.val (Finset.mem_compl.mp v.property)
    exact ⟨u,Subtype.ext same⟩
  have count := Nat.card_congr (Equiv.ofBijective map ⟨injective,onto⟩)
  have count' : Fintype.card F.Vertex = P.selectedᶜ.card := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using count
  rw [Nat.card_eq_fintype_card,count']
  exact Finset.card_compl_add_card P.selected

theorem dart_count : Nat.card F.map.D + 6*P.selected.card = Nat.card R.D := by
  simpa only [Nat.card_eq_fintype_card] using F.dart_count

theorem strict_darts (positive : P.selected.Nonempty) : Nat.card F.map.D < Nat.card R.D :=
  NativeEarBatch.strict R P.selected F positive

theorem original_away (v : F.Vertex) (away : v ≠ marker R core P F) :
    F.vertexMap v ≠ core := by
  intro same
  exact away (F.vertexInjective (same.trans (marker_value R core P F).symm))

theorem payment_loss (u : P.selected) (v : F.Vertex)
    (atPayment : F.vertexMap v = P.payment u) : degree F.map v + 1 = degree R (P.payment u) := by
  have sole : P.selected.filter (fun x => (rotationPrimalGraph R).Adj x (P.payment u)) =
      {u.val} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨selected,edge⟩
      exact congrArg Subtype.val
        (P.separated ⟨x,selected⟩ u (P.payment u) (P.payment_away u) edge (P.payment_edge u))
    · rintro rfl
      exact ⟨u.property,P.payment_edge u⟩
  have balance := F.degree_balance v
  rw [atPayment,sole,Finset.card_singleton] at balance
  exact balance

theorem payment_not_odd (u : P.selected) (v : F.Vertex)
    (atPayment : F.vertexMap v = P.payment u) : ¬ Odd (degree F.map v) := by
  have balance := payment_loss R core P F u v atPayment
  have odd := Nat.odd_iff.mp (P.paid u)
  intro next
  have parity := Nat.odd_iff.mp next
  omega

/-- Every selected ear pays one odd slot in one actual joint quotient. -/
theorem joint_budget : (NativeCoreParity.oddOutside F.map (marker R core P F)).card +
    P.selected.card ≤ (NativeCoreParity.oddOutside R core).card := by
  let old := NativeCoreParity.oddOutside R core
  let next := NativeCoreParity.oddOutside F.map (marker R core P F)
  let erased := P.selected ∪ payments R core P
  have cover : next.image F.vertexMap ⊆ (old \ erased) ∪ others R core P := by
    intro x member
    obtain ⟨v,selected,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨away,newOdd⟩ := (Finset.mem_filter.mp selected).2
    have oldAway := original_away R core P F v away
    have notPaid : F.vertexMap v ∉ payments R core P := by
      intro paid
      obtain ⟨u,_,same⟩ := Finset.mem_image.mp paid
      exact payment_not_odd R core P F u v same.symm newOdd
    by_cases odd : Odd (degree R (F.vertexMap v))
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,oldAway,odd⟩,
          fun inside => (Finset.mem_union.mp inside).elim (F.survives v) notPaid⟩
    · have positive : 0 < (P.selected.filter
          (fun u => (rotationPrimalGraph R).Adj u (F.vertexMap v))).card := by
        have balance := F.degree_balance v
        by_contra absent
        have zero : (P.selected.filter
            (fun u => (rotationPrimalGraph R).Adj u (F.vertexMap v))).card = 0 := by omega
        rw [zero,Nat.add_zero] at balance
        exact odd (balance ▸ newOdd)
      obtain ⟨u,inside⟩ := Finset.card_pos.mp positive
      obtain ⟨inFamily,edge⟩ := Finset.mem_filter.mp inside
      let ear : P.selected := ⟨u,inFamily⟩
      rcases P.cover ear (F.vertexMap v) edge with atCore | atPaid | atOther
      · exact (oldAway atCore).elim
      · exact (notPaid (Finset.mem_image.mpr ⟨ear,Finset.mem_univ _,atPaid.symm⟩)).elim
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨ear,Finset.mem_univ _,atOther.symm⟩)
  have bound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ F.vertexInjective] at bound
  have otherBound : (others R core P).card ≤ P.selected.card := by
    simpa only [others,Finset.card_univ,Fintype.card_coe] using
      (Finset.card_image_le (s := Finset.univ) (f := P.other))
  have erasedCard : erased.card = 2*P.selected.card := by
    rw [Finset.card_union_of_disjoint (payments_disjoint R core P),payments_card]
    omega
  have partition := Finset.card_sdiff_add_card_eq_card (erased_odd R core P)
  change (old \ erased).card + erased.card = old.card at partition
  change next.card + P.selected.card ≤ old.card
  omega

variable (geometry : Geometry R)

include geometry in
theorem neighbour_near_core (u : P.selected) (x : V) (away : x ≠ core)
    (edge : (rotationPrimalGraph R).Adj u.val x) : (rotationPrimalGraph R).Adj core x := by
  obtain ⟨e,source,target⟩ := P.near u.val u.property
  let d := R.alpha e
  have atEar : R.vertOf d = u.val := target
  have three : degree R (R.vertOf d) = 3 := by rw [atEar]; exact P.three _ u.property
  have atCore : neighbour R d 0 = core := by
    change R.vertOf (R.alpha (R.alpha e)) = core
    simpa only [R.alpha_involutive] using source
  obtain ⟨a,atSource,atTarget⟩ := edge
  obtain ⟨i,same⟩ := hub_dart R d geometry three a (atSource.trans atEar.symm)
  have atX : neighbour R d i = x :=
    (congrArg (fun y => R.vertOf (R.alpha y)) same).trans atTarget
  have different : (0 : Fin 3) ≠ i := by
    intro equal
    exact away (atX.symm.trans (equal ▸ atCore))
  simpa only [atCore,atX] using neighbour_adj R d geometry three 0 i different

include geometry in
theorem frame
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v) :
    (∀ v, v ≠ marker R core P F → degree F.map v ≤ 6) ∧
    (∀ v, v ≠ marker R core P F →
      ¬ (rotationPrimalGraph F.map).Adj (marker R core P F) v → 5 ≤ degree F.map v) := by
  constructor
  · intro v away
    have old := upper (F.vertexMap v) (original_away R core P F v away)
    have balance := F.degree_balance v
    omega
  · intro v away far
    have oldAway := original_away R core P F v away
    have oldFar : ¬ (rotationPrimalGraph R).Adj core (F.vertexMap v) := by
      intro edge
      apply far
      apply (F.adjacency _ _).mpr
      rwa [marker_value]
    have empty : P.selected.filter
        (fun u => (rotationPrimalGraph R).Adj u (F.vertexMap v)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u member
      obtain ⟨selected,edge⟩ := Finset.mem_filter.mp member
      exact oldFar (neighbour_near_core R core P geometry ⟨u,selected⟩ _ oldAway edge)
    have balance := F.degree_balance v
    rw [empty,Finset.card_empty,Nat.add_zero] at balance
    rw [balance]
    exact remote _ oldAway oldFar

include geometry in
theorem supplied
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 8 + P.selected.card) :
    ∃ F : NativeEarBatch.Form R P.selected,
      (∀ colour : (rotationPrimalGraph F.map).Coloring (Fin 4),
        ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
          ∀ v, full (F.vertexMap v) = colour v) ∧
      (rotationPrimalGraph F.map).Colorable 4 := by
  obtain ⟨F⟩ := NativeEarBatch.supplied R P.selected geometry P.three P.independent
  have bounds := frame R core P F geometry upper remote
  have count := joint_budget R core P F
  exact ⟨F,F.reconstruct,NativeEightOdd.colourable F.map (marker R core P F)
    F.geometry bounds.1 bounds.2 (by omega)⟩

include geometry in
theorem colourable
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 8 + P.selected.card) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨_,restore,colour⟩ := supplied R core P geometry upper remote odd
  obtain ⟨whole,_⟩ := restore colour.some
  exact ⟨whole⟩

end
end FourColor.NativePaidEarBatch
