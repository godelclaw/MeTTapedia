import Mettapedia.Combinatorics.WitnessRigidity.PairGroundDensity

/-!
# One common region contains almost all of its possible rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}

def error (t : ℕ) := 2 * norm t * cost t * factor t

structure Dense (G : Finset (Finset I)) (C : Finset I → Finset I) (t b D : ℕ)
    (R : Finset I) : Prop where
  low : t+2*b ≤ R.card
  high : R.card ≤ D
  gaps : (absent G C t R).card ≤ error t * b

theorem Near.dominant (h : Near G C t D) (hs : Large t b D) :
    ∃ R, Dense G C t b D R := by
  obtain ⟨R,hr,hu,hc⟩ := h.select hs.dp (h.density hs)
  refine ⟨R,hr,hu,hc.trans ?_⟩
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h.few hs.toScale))).trans
  unfold error
  exact le_of_eq (by ring)

theorem Rows.outside (h : Rows G C t D) (ha : A ∈ G) (hx : x ∈ A) (hn : x ∉ R)
    (ht : T ⊆ R) (hc : T.card = t) (hs : A ∩ R ⊆ T) :
    T ∈ absent G C t R := by
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨ht,hc⟩,?_⟩
  intro hh
  obtain ⟨hg,_,he⟩ := mem_cluster.mp hh
  have hne : A ≠ T := by intro h; exact hn (ht (h ▸ hx))
  obtain ⟨z,hz,hz'⟩ := h.meets A ha T hg hne
  have hu : z ∈ R := he ▸ (show z ∈ region C T from mem_union_right _ hz')
  exact disjoint_left.mp (h.disj T hg) (hs (mem_inter.mpr ⟨hz,hu⟩)) hz'

/-- Count a family of t-sets with two free coordinates. -/
theorem fill_two (ht : 2 ≤ t) (hr : t+2*b ≤ R.card)
    (hx : X ⊆ R) (hc : X.card ≤ t-2)
    (hy : Y ⊆ R) (hd : Disjoint X Y) (hb : b ≤ Y.card)
    (hh : ∀ i ∈ Y, ∀ T ∈ R.powersetCard t, X ⊆ T → i ∈ T → T ∈ H) :
    b.choose 2 ≤ H.card := by
  obtain ⟨W,hw,he⟩ := exists_subset_card_eq hb
  have hw' : X ⊆ R \ W := fun i hi => mem_sdiff.mpr ⟨hx hi,
    fun h => disjoint_left.mp hd hi (hw h)⟩
  have hl : t-2 ≤ (R \ W).card := by
    rw [card_sdiff_of_subset (hw.trans hy)]
    omega
  obtain ⟨U,hu,hv,he'⟩ := exists_subsuperset_card_eq hw' hc hl
  have hp (A) (ha : A ∈ W.powersetCard 2) : (U ∪ A) ∩ W = A := by
    have hs := (mem_powersetCard.mp ha).1
    have hd (i) (hi : i ∈ U) := (mem_sdiff.mp (hv hi)).2
    ext i
    simp only [mem_union,mem_inter]
    grind
  rw [← he,← card_powersetCard]
  refine card_le_card_of_injOn (fun A => U ∪ A) ?_ ?_
  · intro A ha
    obtain ⟨ha,hk⟩ := mem_powersetCard.mp ha
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
    have hd : Disjoint U A := disjoint_left.mpr fun _ hj h =>
      (mem_sdiff.mp (hv hj)).2 (ha h)
    refine hh i (hw (ha hi)) _ (mem_powersetCard.mpr ⟨union_subset
      (hv.trans sdiff_subset) (ha.trans (hw.trans hy)),?_⟩) (hu.trans subset_union_left)
      (mem_union_right _ hi)
    rw [card_union_of_disjoint hd]
    omega
  intro A ha B hb h
  exact (hp A ha).symm.trans ((congrArg (· ∩ W) h).trans (hp B hb))

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
