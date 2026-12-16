import Mettapedia.Combinatorics.WitnessRigidity.HiddenExchange

/-!
# One-bit marginals can be hard to find from membership

A reserved coordinate enforces even parity of the hidden set. A query
with the visible control off gives no information. A query with the
control on can expose just one possible hidden set. The marginal of
any ordinary outside bit distinguishes two equally large classes.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y B C S x y : Finset ι}
  {a i j : ι} {k : ℕ}
variable {u : ι} {U T : Finset ι}

namespace Hidden

def balance (u : ι) (S : Finset ι) : Finset ι :=
  if Even S.card then S else insert u S

def possible (Y : Finset ι) (u : ι) := (Yᶜ.erase u).powerset

def family (Y : Finset ι) (a u : ι) (S : Finset ι) := table Y a (balance u S)

def reference (Y : Finset ι) (a : ι) (x : Finset ι) : F :=
  if a ∈ x then 0 else base Y x

def onCount (f : Finset ι → F) (j : ι) :=
  ((models f).filter fun x => j ∈ x).card

omit [Fintype ι] in
theorem balance_even (h : u ∉ S) : Even (balance u S).card := by
  unfold balance
  split
  · assumption
  · rw [card_insert_of_notMem h,Nat.even_add_one]
    assumption

theorem balance_erase (h : S ∈ possible Y u) : (balance u S).erase u = S := by
  have hn := (subset_erase.mp (mem_powerset.mp h)).2
  unfold balance
  split <;> simp [hn]

theorem balance_disjoint (hu : u ∉ Y) (h : S ∈ possible Y u) : Disjoint (balance u S) Y := by
  have hs : Disjoint S Y :=
    subset_compl_iff_disjoint_right.mp (subset_erase.mp (mem_powerset.mp h)).1
  unfold balance
  split
  · exact hs
  · simp [disjoint_insert_left,hu,hs]

theorem family_min (ha : a ∈ Y) (hu : u ∉ Y) (h : S ∈ possible Y u) :
    Minimum Y (family Y a u S) :=
  minimum ha (balance_disjoint hu h) (balance_even (subset_erase.mp (mem_powerset.mp h)).2)

omit [Fintype ι] in
theorem exposes (hn : reference Y a x ≠ family Y a u S x) :
    x \ Y = balance u S := by
  by_cases ha : a ∈ x
  · exact table_ne.mp (by simpa [reference,ha,family,ne_eq,eq_comm] using hn) |>.trans
      (ite_eq_left ha)
  · exfalso
    apply hn
    simp [reference,ha,base,family,table,sdiff_eq_empty_iff_subset]

theorem unique_query (Y : Finset ι) (a u : ι) (x S T : Finset ι)
    (hs : S ∈ possible Y u) (ht : T ∈ possible Y u)
    (h : reference Y a x ≠ family Y a u S x) (h' : reference Y a x ≠ family Y a u T x) :
    S = T := by rw [← balance_erase hs,← balance_erase ht,← exposes h,← exposes h']

omit [Fintype ι] in
theorem half (ha : a ∈ Y) :
    (Y.powerset.filter fun y => a ∈ y).card = 2^(Y.card - 1) := by
  have he : (Y.powerset.filter fun y => a ∈ y) = (Y.erase a).powerset.image (insert a) := by
    ext y
    simp only [mem_filter,mem_powerset,mem_image]
    constructor
    · rintro ⟨hy,h⟩
      exact ⟨y.erase a,erase_subset_erase a hy,insert_erase h⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨insert_subset_iff.mpr ⟨ha,hz.trans (erase_subset ..)⟩,mem_insert_self ..⟩
  rw [he,card_image_of_injOn,card_powerset,card_erase_of_mem ha]
  intro y hy z hz h
  have h₀ := (subset_erase.mp (mem_powerset.mp hy)).2
  have h₁ := (subset_erase.mp (mem_powerset.mp hz)).2
  simpa only [erase_insert h₀,erase_insert h₁] using congrArg (fun s => s.erase a) h

theorem count_bit (ha : a ∈ Y) (hb : Disjoint B Y) (hj : j ∉ Y) :
    onCount (table Y a B) j = if j ∈ B then 2^(Y.card - 1) else 0 := by
  rw [onCount,models_eq ha hb, filter_image,card_image_of_injOn
    ((expand_inj hb a).mono (coe_subset.mpr (filter_subset _ _)))]
  have he : (Y.powerset.filter fun z => j ∈ expand a B z) =
      if j ∈ B then Y.powerset.filter fun z => a ∈ z else ∅ := by
    ext z
    rw [mem_filter]
    by_cases hz : z ⊆ Y
    · have h := notMem_mono hz hj
      by_cases hj' : j ∈ B <;> by_cases he : a ∈ z <;> simp [expand,h,hj',he,hz]
    · by_cases hj' : j ∈ B <;> simp [hz,hj']
  rw [he]
  split <;> simp [half ha]

theorem family_bit (ha : a ∈ Y) (hu : u ∉ Y) (hj : j ∈ Yᶜ.erase u)
    (h : S ∈ possible Y u) :
    onCount (family Y a u S) j = if j ∈ S then 2^(Y.card - 1) else 0 := by
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  rw [family,count_bit ha (balance_disjoint hu h) (mem_compl.mp hj)]
  unfold balance
  split <;> simp [hne]

end Hidden

end Mettapedia.Combinatorics.WitnessRigidity
