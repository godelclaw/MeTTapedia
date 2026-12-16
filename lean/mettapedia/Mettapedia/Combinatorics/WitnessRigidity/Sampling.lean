import Mettapedia.Combinatorics.WitnessRigidity.LocalKernel

/-!
# Selecting at most one additional derivative row

Inspect the pivot and all its single exchanges. If two exchanges with
the same external coordinate pass the product test, any such pair may
be used. Otherwise the pivot rows already suffice.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {f g h : Finset ι → K} {Y y x z : Finset ι} {i j : ι}
variable {S : Finset ι} {m d : ℕ}
variable {a b : ι} {r : Option (ι × Finset ι)}

/-- Complements of the top monomials used in the first round. -/
def neighbourhood (Y : Finset ι) : Finset (Finset ι) :=
  insert Y ((Y ×ˢ Yᶜ).image fun t => insert t.2 (Y.erase t.1))

def nextLayer (Y : Finset ι) : Finset (Finset ι) :=
  Yᶜ.image fun i => insert i Y

def extraLayer (Y : Finset ι) (r : Option (ι × Finset ι)) : Finset (Finset ι) :=
  match r with
  | none => ∅
  | some (i,T) => (Yᶜ.erase i).image fun j => insert j T

def selectedRows (Y : Finset ι) (r : Option (ι × Finset ι)) : Finset (Finset ι) :=
  match r with
  | none => basicRows Y
  | some (_,T) => insert T (basicRows Y)

/-- Two nonzero slopes in one coordinate, in characteristic different from two. -/
def Crosses (f : Finset ι → K) (Y : Finset ι) (i a b : ι) : Prop :=
  i ∉ Y ∧ a ∈ Y ∧ b ∈ Y ∧ a ≠ b ∧
    2 * entry f (Y.erase a) i * entry f (Y.erase b) i ≠ 0

def Selects (f : Finset ι → K) (Y : Finset ι) : Option (ι × Finset ι) → Prop
  | none => ∀ i a b, ¬ Crosses f Y i a b
  | some (i,T) => ∃ a b, Crosses f Y i a b ∧ T = probe Y i a b

def selectedAxis (f : Finset ι → K) (Y : Finset ι) : Option (ι × Finset ι) → Axis ι K
  | none => none
  | some (i,T) => some (i,fun j => response f Y T j / response f Y T i)

omit [DecidableEq K] in
theorem exists_selection (f : Finset ι → K) (Y : Finset ι) : ∃ r, Selects f Y r := by
  by_cases h : ∃ i a b, Crosses f Y i a b
  · obtain ⟨i,a,b,h⟩ := h
    exact ⟨some (i,_),a,b,h,rfl⟩
  · exact ⟨none,fun i a b hi => h ⟨i,a,b,hi⟩⟩

omit [DecidableEq K] in
theorem Crosses.size (h : Crosses f Y i a b) :
    (probe Y i a b).card + 1 = Y.card := by
  obtain ⟨hi,ha,hb,hne,_⟩ := h
  have hn : i ∉ (Y.erase a).erase b := notMem_mono
    ((erase_subset b _).trans (erase_subset a _)) hi
  rw [probe,card_insert_of_notMem hn,card_erase_add_one (mem_erase.mpr ⟨Ne.symm hne,hb⟩),
    card_erase_add_one ha]

omit [DecidableEq K] in
theorem Crosses.detects (h : Crosses f Y i a b) (p : Pivot f Y) :
    response f Y (probe Y i a b) i ≠ 0 := by
  obtain ⟨_,ha,hb,hne,ht⟩ := h
  rw [p.pair_response ha hb hne]
  exact div_ne_zero ht p.detects

theorem Selects.none_inactive (h : Selects f Y none) (p : SmallPivot f Y) :
    ∀ i, ¬ 0 < weight (residual f Y i) := by
  intro i hi
  obtain ⟨a,ha,b,hb,hne,hc⟩ := (p.active_iff i).mp hi
  exact h i a b ⟨p.active_outside hi,ha,hb,hne,hc⟩

omit [Fintype ι] in
theorem basic_size (hs : S ∈ basicRows Y) : S.card + 1 = Y.card := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
  exact card_erase_add_one ha

theorem Selects.sufficient (h : Selects f Y r) (p : SmallPivot f Y) :
    Sufficient f Y (selectedRows Y r) := by
  rcases r with _|⟨i,T⟩
  · exact ⟨Subset.rfl,fun _ => basic_size,Or.inl (h.none_inactive p)⟩
  · obtain ⟨a,b,hc,rfl⟩ := h
    refine ⟨subset_insert ..,?_,Or.inr ⟨_,mem_insert_self ..,i,hc.detects p.toPivot⟩⟩
    intro S hs
    rcases mem_insert.mp hs with rfl|hs
    · exact hc.size
    · exact basic_size hs

theorem Selects.reads (h : Selects f Y r) (p : SmallPivot f Y) :
    Reads f Y (selectedAxis f Y r) := by
  rcases r with _|⟨i,T⟩
  · exact read_without_axis (h.none_inactive p)
  · obtain ⟨a,b,hc,rfl⟩ := h
    have := hc.size
    exact p.read_axis (show (probe Y i a b).card < Y.card by omega) (hc.detects p.toPivot)

omit [Fintype ι] in
theorem selectedRows_bound (Y : Finset ι) (r : Option (ι × Finset ι)) :
    (selectedRows Y r).card ≤ Y.card + 1 := by
  have he : (basicRows Y).card ≤ Y.card := card_image_le
  rcases r with _|⟨i,T⟩
  · exact he.trans (Nat.le_succ _)
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right he 1)

theorem neighbourhood_bound (Y : Finset ι) :
    (neighbourhood Y).card ≤ 1 + Y.card * Yᶜ.card := by
  rw [neighbourhood,add_comm]
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right (card_image_le.trans (card_product Y Yᶜ).le) 1

theorem nextLayer_bound (Y : Finset ι) : (nextLayer Y).card ≤ Yᶜ.card := card_image_le

omit [DecidableEq K] in
theorem Selects.extra_bound (h : Selects f Y r) :
    (extraLayer Y r).card ≤ Yᶜ.card - 1 := by
  rcases r with _|⟨i,T⟩
  · exact Nat.zero_le _
  · obtain ⟨a,b,hc,rfl⟩ := h
    exact card_image_le.trans (card_erase_of_mem (mem_compl.mpr hc.1)).le

theorem neighbourhood_size (hs : S ∈ neighbourhood Y) : S.card = Y.card := by
  rcases mem_insert.mp hs with rfl|hs
  · rfl
  · obtain ⟨⟨a,i⟩,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨ha,hi⟩ := mem_product.mp ht
    dsimp only at *
    rw [card_insert_of_notMem (notMem_mono (erase_subset a Y) (mem_compl.mp hi)),
      card_erase_add_one ha]

theorem nextLayer_size (hs : S ∈ nextLayer Y) : S.card = Y.card + 1 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  exact card_insert_of_notMem (mem_compl.mp hi)

omit [DecidableEq K] in
theorem Selects.extra_size (h : Selects f Y r) (hs : S ∈ extraLayer Y r) :
    S.card = Y.card := by
  rcases r with _|⟨i,T⟩
  · exact (notMem_empty _ hs).elim
  · obtain ⟨a,b,hc,rfl⟩ := h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have ho := mem_compl.mp hj
    rw [card_insert_of_notMem (by simp [probe,hne,ho])]
    exact hc.size

end Mettapedia.Combinatorics.WitnessRigidity
