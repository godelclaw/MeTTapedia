import MettapediaFourColor.LocalPortBarrierWidth

/-!
# A cut inside each component of a barrier

A part with at most five exits has at most five vertices when at
least six vertices remain outside. For a five-vertex part take one
exit vertex and two non-neighbours. The resulting three vertices
have at most one edge between them and at least seven exits.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)
variable (internal : CubicDualInternallySixConnected K)

include g internal in
theorem three (ne : S.Nonempty) (out : 6 ≤ (Sᶜ).card) : 3 ≤ cost K S := by
  have := lower g internal ne out
  have := Finset.card_pos.mpr ne
  omega

include g internal in
theorem select (ne : S.Nonempty) (out : 6 ≤ (Sᶜ).card) (low : cost K S ≤ 5) :
    ∃ B ⊆ S, 3 * S.card + 9 ≤ 2 * cost K B + 2 * cost K S := by
  have bound := lower g internal ne out
  have atMost : S.card ≤ 5 := by
    by_contra! h
    have := large g internal h out
    omega
  have pos := Finset.card_pos.mpr ne
  by_cases small : S.card ≤ 3
  · exact ⟨S,Finset.Subset.refl _,by omega⟩
  have p := three g internal ne out
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (exits K S).card from by
    change 0 < cost K S
    omega)
  obtain ⟨i,j⟩ := mem_exits.mp he
  let T := insert e.fst ((K.neighborFinset e.fst).erase e.snd)
  have size : T.card ≤ 3 := by
    have t := Finset.card_insert_le e.fst ((K.neighborFinset e.fst).erase e.snd)
    rw [Finset.card_erase_of_mem ((K.mem_neighborFinset _ _).mpr e.adj),degree g] at t
    exact t
  obtain ⟨U,sub,card⟩ := Finset.exists_subset_card_eq
    (show S.card - 3 ≤ (S \ T).card by
      have := Finset.card_le_card_sdiff_add_card (s := S) (t := T)
      omega)
  have apart : Apart K {e.fst} U := by
    constructor
    · rw [Finset.disjoint_singleton_left]
      exact fun h => (Finset.mem_sdiff.mp (sub h)).2 (Finset.mem_insert_self _ _)
    intro a b ha hb ab
    rw [Finset.mem_singleton] at ha
    subst a
    obtain ⟨bS,bT⟩ := Finset.mem_sdiff.mp (sub hb)
    exact bT (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun h => j (h ▸ bS),(K.mem_neighborFinset _ _).mpr ab⟩))
  have inS : U ⊆ S := sub.trans Finset.sdiff_subset
  have left : ({e.fst} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr i
  have room {A : Finset V} (t : A ⊆ S) : 6 ≤ (Aᶜ).card :=
    out.trans (Finset.card_le_card (compl_le_compl t))
  have a := three g internal (Finset.singleton_nonempty _) (room left)
  have b := lower g internal (Finset.card_pos.mp (by omega)) (room inS)
  refine ⟨_,Finset.union_subset left inS,?_⟩
  rw [apart_add apart]
  omega

variable {I : Type} {s : Finset I} {f : I → Finset V}

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
theorem Apart.shrink (h : Apart K A B) (a : C ⊆ A) (b : S ⊆ B) : Apart K C S :=
  ⟨h.1.mono a b,fun _ _ i j => h.2 (a i) (b j)⟩

theorem union_cost (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Apart K (f i) (f j)) :
    cost K (s.biUnion f) = ∑ i ∈ s, cost K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cost,exits]
  | @insert a s e ih =>
    have apart (u) (h : u ∈ s) := sep a (Finset.mem_insert_self _ _) u
      (Finset.mem_insert_of_mem h) (by rintro rfl; contradiction)
    have all : Apart K (f a) (s.biUnion f) := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro x hx t
        obtain ⟨j,h,m⟩ := Finset.mem_biUnion.mp t
        exact Finset.disjoint_left.mp (apart j h).1 hx m
      intro i j hi hj
      obtain ⟨k,h,m⟩ := Finset.mem_biUnion.mp hj
      exact (apart k h).2 hi m
    rw [Finset.biUnion_insert,apart_add all,Finset.sum_insert e,
      ih (fun i a j b => sep i (Finset.mem_insert_of_mem a) j (Finset.mem_insert_of_mem b))]

variable [Fintype I]

include g internal in
theorem pack (nonempty : ∀ i, (f i).Nonempty)
    (out : ∀ i, 6 ≤ ((f i)ᶜ).card)
    (sep : ∀ i j, i ≠ j → Apart K (f i) (f j))
    (small : cost K (Finset.univ.biUnion f) ≤ 3 * Fintype.card I + 2) :
    ∃ B ⊆ Finset.univ.biUnion f,
      3 * (Finset.univ.biUnion f).card + 9 * Fintype.card I ≤
        2 * cost K B + 2 * cost K (Finset.univ.biUnion f) := by
  classical
  have off : ∀ i ∈ (Finset.univ : Finset I), ∀ j ∈ Finset.univ,
      i ≠ j → Apart K (f i) (f j) := fun i _ j _ => sep i j
  rw [union_cost off] at small
  have cap (i : I) : cost K (f i) ≤ 5 := by
    have t := Finset.sum_le_sum (s := Finset.univ.erase i)
      (fun j _ => three g internal (nonempty j) (out j))
    rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,smul_eq_mul] at t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at small
    omega
  choose b h score using fun i => select g internal (nonempty i) (out i) (cap i)
  refine ⟨Finset.univ.biUnion b,?_,?_⟩
  · intro v m
    obtain ⟨i,e,p⟩ := Finset.mem_biUnion.mp m
    exact Finset.mem_biUnion.mpr ⟨i,e,h i p⟩
  have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ => score i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    Nat.mul_comm _ 9] at t
  rw [union_cost off,union_cost (K := K) (f := b)
      (fun i _ j _ n => (sep i j n).shrink (h i) (h j)),
    Finset.card_biUnion (fun i _ j _ n => (sep i j n).1)]
  exact t

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
