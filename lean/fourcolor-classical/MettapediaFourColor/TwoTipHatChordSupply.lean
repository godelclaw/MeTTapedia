import MettapediaFourColor.SmallCycleEmbeddings

/-!
# An actual outer attachment edge supplies a hub pentagon

In the complete recognized source, every ordinary outer value is joined
to its two consecutive rim vertices. If no induced hub quadrilateral is
available, these are its only rim contacts. Any edge between distinct
outer values consequently supplies an induced hub pentagon, with the
actual closing edge retained. No colouring, cap admission or independent
attachment hypothesis is assumed.
-/
namespace FourColor.TwoTipHatChordSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

abbrev rim := PuncturedStarReturns.rim N.rotation N.d (n := 5)
abbrev boundary := MixedRimStars.boundary N.rotation N.d N.sphere.cyclic N.arity
  (TwoTipFourRecognition.triangular N)

def NoFour : Prop := ¬ ∃ C : cycleGraph 4 ↪g G, C 0 = N.d.fst

theorem rim_injective : Function.Injective (rim N) :=
  WheelNeighborhood.neighbor_injective N.rotation N.d N.sphere.cyclic N.arity (by decide)

theorem boundary_ne_rim (i j : Fin 10) : boundary N i ≠ rim N j :=
  MixedRimStars.boundary_ne_rim N.rotation N.d N.sphere.cyclic N.arity
    (TwoTipFourRecognition.triangular N) (TwoTipFourRecognition.lower N) N.chordless i j

theorem boundary_ne_hub (i : Fin 10) : boundary N i ≠ N.d.fst :=
  MixedRimStars.boundary_ne_hub N.rotation N.d N.sphere.cyclic N.arity
    (TwoTipFourRecognition.triangular N) (TwoTipFourRecognition.lower N) i

theorem boundary_not_adjacent_hub (i : Fin 10) : ¬ G.Adj N.d.fst (boundary N i) := by
  intro edge
  obtain ⟨j,same⟩ := WheelNeighborhood.covers N.rotation N.d N.sphere.cyclic N.arity edge
  exact boundary_ne_rim N i j same.symm

theorem contact_pair (i : Fin 10) : G.Adj (boundary N i) (rim N i) ∧
    G.Adj (boundary N i) (rim N (i+1)) := by
  have c := MixedRimStars.last_corner N.rotation N.d N.sphere.cyclic N.arity
    (TwoTipFourRecognition.triangular N) (TwoTipFourRecognition.lower N) i
  exact ⟨c.1.symm,(Corner.rotate N.rotation (TwoTipFourRecognition.triangular N) c).1⟩

theorem common_contact (noFour : NoFour N) (v : V) (away : v ≠ N.d.fst)
    (outside : ¬ G.Adj N.d.fst v) (i j : Fin 10)
    (first : G.Adj v (rim N i)) (second : G.Adj v (rim N j)) :
    j = i ∨ j = i-1 ∨ j = i+1 := by
  by_cases same : j = i
  · exact Or.inl same
  right
  by_contra! notAdjacent
  have distinct : rim N i ≠ rim N j := fun equal => same ((rim_injective N equal).symm)
  have missing : ¬ G.Adj (rim N i) (rim N j) := by
    intro edge
    rcases N.chordless i j edge with before | after
    · exact notAdjacent.1 before
    · exact notAdjacent.2 after
  let C := SmallCycleEmbeddings.four N.d.fst (rim N i) v (rim N j)
    (WheelNeighborhood.adjacent N.rotation N.d i) first.symm second
    (WheelNeighborhood.adjacent N.rotation N.d j).symm away.symm distinct outside missing
  exact noFour ⟨C,rfl⟩

private theorem pair_clique : ∀ i j : Fin 10,
    (j = i ∨ j = i-1 ∨ j = i+1) →
    (j = i+1 ∨ j = (i+1)-1 ∨ j = (i+1)+1) → j = i ∨ j = i+1 := by
  decide +kernel

theorem exact_contacts (noFour : NoFour N) (i j : Fin 10)
    (edge : G.Adj (boundary N i) (rim N j)) : j = i ∨ j = i+1 := by
  have two := contact_pair N i
  exact pair_clique i j
    (common_contact N noFour _ (boundary_ne_hub N i)
      (boundary_not_adjacent_hub N i) i j two.1 edge)
    (common_contact N noFour _ (boundary_ne_hub N i)
      (boundary_not_adjacent_hub N i) (i+1) j two.2 edge)

private theorem select_contacts : ∀ i j : Fin 10, i ≠ j →
    ∃ p q : Fin 10,
      (p = i ∨ p = i+1) ∧ (q = j ∨ q = j+1) ∧
      p ≠ j ∧ p ≠ j+1 ∧ q ≠ i ∧ q ≠ i+1 ∧
      p ≠ q ∧ q ≠ p-1 ∧ q ≠ p+1 := by
  decide +kernel

theorem specified (noFour : NoFour N) (i j p q : Fin 10)
    (closing : G.Adj (boundary N i) (boundary N j))
    (pi : p = i ∨ p = i + 1) (qj : q = j ∨ q = j + 1)
    (pj : p ≠ j) (pjNext : p ≠ j + 1) (qi : q ≠ i) (qiNext : q ≠ i + 1)
    (pq : p ≠ q) (qBefore : q ≠ p - 1) (qAfter : q ≠ p + 1) :
    ∃ C : cycleGraph 5 ↪g G, C 0 = N.d.fst ∧ C 1 = rim N p ∧
      C 2 = boundary N i ∧ C 3 = boundary N j ∧ C 4 = rim N q := by
  have pa : G.Adj (rim N p) (boundary N i) := by
    rcases pi with same | same
    · rw [same]; exact (contact_pair N i).1.symm
    · rw [same]; exact (contact_pair N i).2.symm
  have bq : G.Adj (boundary N j) (rim N q) := by
    rcases qj with same | same
    · rw [same]; exact (contact_pair N j).1
    · rw [same]; exact (contact_pair N j).2
  have notPB : ¬ G.Adj (rim N p) (boundary N j) := by
    intro edge
    exact (exact_contacts N noFour j p edge.symm).elim pj pjNext
  have notAQ : ¬ G.Adj (boundary N i) (rim N q) := by
    intro edge
    exact (exact_contacts N noFour i q edge).elim qi qiNext
  have notPQ : ¬ G.Adj (rim N p) (rim N q) := by
    intro edge
    exact (N.chordless p q edge).elim qBefore qAfter
  have hP : N.d.fst ≠ rim N p := (WheelNeighborhood.adjacent N.rotation N.d p).ne
  have hQ : N.d.fst ≠ rim N q := (WheelNeighborhood.adjacent N.rotation N.d q).ne
  have hA := (boundary_ne_hub N i).symm
  have hB := (boundary_ne_hub N j).symm
  have pA := (boundary_ne_rim N i p).symm
  have pB := (boundary_ne_rim N j p).symm
  have pQ := fun same => pq (rim_injective N same)
  have aB := closing.ne
  have aQ := boundary_ne_rim N i q
  have bQ := boundary_ne_rim N j q
  have injective : Function.Injective
      (![N.d.fst, rim N p, boundary N i, boundary N j, rim N q]) := by
    intro a b same
    fin_cases a <;> fin_cases b <;> simp_all
  let C := SmallCycleEmbeddings.five N.d.fst (rim N p) (boundary N i)
    (boundary N j) (rim N q) injective
    (WheelNeighborhood.adjacent N.rotation N.d p) pa closing bq
    (WheelNeighborhood.adjacent N.rotation N.d q).symm
    (boundary_not_adjacent_hub N i) (boundary_not_adjacent_hub N j) notPB notPQ notAQ
  exact ⟨C,rfl,rfl,rfl,rfl,rfl⟩

theorem supplied (noFour : NoFour N) (i j : Fin 10)
    (closing : G.Adj (boundary N i) (boundary N j)) :
    ∃ C : cycleGraph 5 ↪g G, C 0 = N.d.fst ∧
      C 2 = boundary N i ∧ C 3 = boundary N j := by
  have different : i ≠ j := by
    intro same
    exact closing.ne (congrArg (boundary N) same)
  obtain ⟨p,q,pi,qj,pj,pjNext,qi,qiNext,pq,qBefore,qAfter⟩ := select_contacts i j different
  obtain ⟨C,atHub,_,atFirst,atSecond,_⟩ := specified N noFour i j p q closing pi qj
    pj pjNext qi qiNext pq qBefore qAfter
  exact ⟨C,atHub,atFirst,atSecond⟩

/-- Positions of the actual rigid hats on the two nonempty even paths. -/
def Rigid (k : ℕ) (i : Fin 10) : Prop :=
  (i.val ≤ 2*k ∧ i.val % 2 = 0) ∨ (2*k+1 ≤ i.val ∧ i.val % 2 = 1)

private theorem shared_contact : ∀ k : Fin 5, ∀ i j t : Fin 10,
    Rigid k.val i → Rigid k.val j → i ≠ j →
    (t = i ∨ t = i+1) → (t = j ∨ t = j+1) →
    t = 0 ∨ t.val = 2*k.val+1 := by
  unfold Rigid
  decide +kernel

theorem unfilled_of_rigid (noFour : NoFour N)
    (i j : Fin 10) (rigidI : Rigid N.k i) (rigidJ : Rigid N.k j) (different : i ≠ j)
    (C : cycleGraph 5 ↪g G) (atHub : C 0 = N.d.fst)
    (atFirst : C 2 = boundary N i) (atSecond : C 3 = boundary N j) :
    ¬ ∃ v : V, G.degree v = 5 ∧ ∀ a, G.Adj v (C a) := by
  rintro ⟨v,five,all⟩
  have hubEdge : G.Adj N.d.fst v := atHub ▸ (all 0).symm
  obtain ⟨t,atRim⟩ := WheelNeighborhood.covers N.rotation N.d N.sphere.cyclic N.arity hubEdge
  have rimEq : rim N t = v := atRim
  have ti : t = i ∨ t = i+1 := exact_contacts N noFour i t
    (by rw [rimEq,← atFirst]; exact (all 2).symm)
  have tj : t = j ∨ t = j+1 := exact_contacts N noFour j t
    (by rw [rimEq,← atSecond]; exact (all 3).symm)
  let k : Fin 5 := ⟨N.k,by have := N.bound; omega⟩
  have contact := shared_contact k i j t rigidI rigidJ different ti tj
  have degreeFive : G.degree (rim N t) = 5 := by rw [rimEq]; exact five
  rcases contact with first | second
  · rw [first] at degreeFive
    have degreeSix := N.first_six
    change G.degree (rim N 0) = 6 at degreeSix
    omega
  · have atTip : t = TwoTipFourIndices.tip N.k N.bound :=
      Fin.ext (by simpa only [k,TwoTipFourIndices.tip] using second)
    rw [atTip] at degreeFive
    have degreeSix := N.second_six
    change G.degree (rim N (TwoTipFourIndices.tip N.k N.bound)) = 6 at degreeSix
    omega

theorem unfilled (noFour : NoFour N) (_positive : 1 ≤ N.k) (_proper : N.k ≤ 3)
    (i j : Fin 10) (rigidI : Rigid N.k i) (rigidJ : Rigid N.k j) (different : i ≠ j)
    (C : cycleGraph 5 ↪g G) (atHub : C 0 = N.d.fst)
    (atFirst : C 2 = boundary N i) (atSecond : C 3 = boundary N j) :
    ¬ ∃ v : V, G.degree v = 5 ∧ ∀ a, G.Adj v (C a) :=
  unfilled_of_rigid N noFour i j rigidI rigidJ different C atHub atFirst atSecond

theorem alternative (i j : Fin 10)
    (closing : G.Adj (boundary N i) (boundary N j)) :
    (∃ C : cycleGraph 4 ↪g G, C 0 = N.d.fst) ∨
    (∃ C : cycleGraph 5 ↪g G, C 0 = N.d.fst ∧
      C 2 = boundary N i ∧ C 3 = boundary N j) := by
  by_cases noFour : NoFour N
  · exact Or.inr (supplied N noFour i j closing)
  · exact Or.inl (Classical.not_not.mp noFour)

end
end FourColor.TwoTipHatChordSupply
