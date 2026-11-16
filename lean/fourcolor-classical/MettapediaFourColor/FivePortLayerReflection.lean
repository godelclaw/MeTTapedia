import MettapediaFourColor.FivePortLayerCode

/-!
# Reflection of the small joint layer check into exact type supports

Bits represent subsets of ten types. The checked minimal supports are the
five cap types and all six-element subsets. Monotonicity lifts those checks
to every support satisfying the invariant. This file interprets the numeric
relation; actual cycle colourings and native gluing are separate consumers.
-/
namespace FourColor.FivePortLayerReflection

open FivePortLayerCode

abbrev TypeIndex := Fin 10

def decode (mask : Nat) : Finset TypeIndex := Finset.univ.filter (fun i => mask.testBit i.val)

def encode (support : Finset TypeIndex) : Nat := ∑ i ∈ support, 2^i.val

def Good (support : Finset TypeIndex) : Prop := decode base ⊆ support ∨ 6 ≤ support.card

def reach (mask : Nat) (support : Finset TypeIndex) : Finset TypeIndex :=
  Finset.univ.filter (fun a => ∃ b ∈ support, (a.val,b.val) ∈ relation mask)

@[simp] theorem mem_decode (mask : Nat) (i : TypeIndex) :
    i ∈ decode mask ↔ mask.testBit i.val = true := by simp [decode]

@[simp] theorem mem_reach (mask : Nat) (support : Finset TypeIndex) (a : TypeIndex) :
    a ∈ reach mask support ↔ ∃ b ∈ support, (a.val,b.val) ∈ relation mask := by
  simp [reach]

theorem encode_codec : ∀ support : Finset TypeIndex,
    encode support < 1024 ∧ decode (encode support) = support ∧
      count (encode support) = support.card := by decide +kernel

theorem low_codec : ∀ mask : Fin 1024,
    good mask.val = true ↔ Good (decode mask.val) := by
  unfold Good
  decide +kernel

theorem decode_mod (mask : Nat) : decode (mask % 2^10) = decode mask := by
  ext i
  rw [mem_decode,mem_decode,Nat.testBit_mod_two_pow]
  simp [i.isLt]

theorem count_mod (mask : Nat) : count (mask % 2^10) = count mask := by
  unfold count
  congr 1
  apply List.filter_congr
  intro i member
  have small : i < 10 := List.mem_range.mp member
  rw [Nat.testBit_mod_two_pow mask 10 i]
  simp [small]

theorem base_mod (mask : Nat) : Nat.land (mask % 2^10) base = Nat.land mask base := by
  have small : base < 2^10 := by decide +kernel
  calc
    _ = Nat.land (mask % 2^10) (base % 2^10) := by rw [Nat.mod_eq_of_lt small]
    _ = (Nat.land mask base) % 2^10 := Nat.and_mod_two_pow.symm
    _ = Nat.land mask base := Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_right small)

theorem good_sound (mask : Nat) (checked : good mask = true) : Good (decode mask) := by
  have low : good (mask % 2^10) = good mask := by
    simp only [good,count_mod,base_mod]
  have result := (low_codec ⟨mask % 2^10,Nat.mod_lt _ (by decide)⟩).mp
    (low.trans checked)
  simpa only [decode_mod] using result

theorem good_mono {small large : Finset TypeIndex} (subset : small ⊆ large)
    (good : Good small) : Good large := by
  rcases good with basePresent | many
  · exact Or.inl (basePresent.trans subset)
  · exact Or.inr (many.trans (Finset.card_le_card subset))

private theorem power_bit (a x : Nat) : (2^a).testBit x = true ↔ a = x := by
  by_cases same : a = x
  · subst a
    simp
  · simp [Nat.testBit_two_pow_of_ne same,same]

private theorem lor_bit (a b x : Nat) :
    (Nat.lor a b).testBit x = (a.testBit x || b.testBit x) :=
  Nat.testBit_or a b x

private theorem row_fold_bit (pairs : List (Nat × Nat)) (b x acc : Nat) :
    ((pairs.foldl (fun result (a,c) =>
      if b == c then Nat.lor result (2^a) else result) acc).testBit x = true) ↔
      acc.testBit x = true ∨ (x,b) ∈ pairs := by
  induction pairs generalizing acc with
  | nil => simp
  | cons pair pairs induction =>
    rcases pair with ⟨a,c⟩
    rw [List.foldl_cons,induction]
    dsimp only
    by_cases equal : b = c
    · subst c
      rw [if_pos (beq_self_eq_true b),lor_bit,Bool.or_eq_true,power_bit]
      simp only [List.mem_cons,Prod.mk.injEq,and_true]
      have symmetric : (x = a) ↔ a = x := eq_comm
      tauto
    · simp [equal,Prod.mk.injEq]

theorem row_bit (mask : Nat) (b x : TypeIndex) :
    ((rows mask)[b.val]!).testBit x.val = true ↔ (x.val,b.val) ∈ relation mask := by
  have row : (rows mask)[b.val]! = (relation mask).foldl
      (fun result (a,c) => if b.val == c then Nat.lor result (2^a) else result) 0 := by
    simp [rows,b.isLt]
  rw [row,row_fold_bit]
  simp

private theorem image_fold_bit (choices : List Nat) (values : List Nat) (x acc : Nat) :
    ((choices.foldl (fun result b => Nat.lor result values[b]!) acc).testBit x = true) ↔
      acc.testBit x = true ∨ ∃ b ∈ choices, values[b]!.testBit x = true := by
  induction choices generalizing acc with
  | nil => simp
  | cons b choices induction =>
    rw [List.foldl_cons,induction,lor_bit]
    simp [or_assoc]

theorem image_decode (mask support : Nat) :
    decode (image (rows mask) support) = reach mask (decode support) := by
  ext x
  rw [mem_decode,mem_reach]
  unfold image
  rw [image_fold_bit]
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,List.mem_filter,
    List.mem_range]
  constructor
  · rintro ⟨b,⟨small,selected⟩,member⟩
    exact ⟨⟨b,small⟩,(mem_decode support ⟨b,small⟩).mpr selected,
      (row_bit mask ⟨b,small⟩ x).mp member⟩
  · rintro ⟨b,selected,member⟩
    exact ⟨b.val,⟨b.isLt,(mem_decode support b).mp selected⟩,
      (row_bit mask b x).mpr member⟩

theorem reach_mono (mask : Nat) {small large : Finset TypeIndex}
    (subset : small ⊆ large) : reach mask small ⊆ reach mask large := by
  intro a member
  obtain ⟨b,onSmall,joint⟩ := (mem_reach mask small a).mp member
  exact (mem_reach mask large a).mpr ⟨b,subset onSmall,joint⟩

theorem check_sound (mask : Nat) (checked : check mask = true)
    (support : Finset TypeIndex) (supported : Good support) : Good (reach mask support) := by
  have each := List.all_eq_true.mp checked
  rcases supported with containsBase | many
  · have baseCase : good (image (rows mask) base) = true := each base (by simp)
    have result := good_sound _ baseCase
    rw [image_decode] at result
    exact good_mono (reach_mono mask containsBase) result
  · obtain ⟨small,subset,size⟩ := Finset.exists_subset_card_eq many
    obtain ⟨bound,decoded,counted⟩ := encode_codec small
    have codeMember : encode small ∈ supports := by
      simp only [supports,List.mem_filter,List.mem_range,beq_iff_eq]
      exact ⟨bound,counted.trans size⟩
    have smallCase : good (image (rows mask) (encode small)) = true :=
      each (encode small) (by simp only [List.mem_cons]; exact Or.inr codeMember)
    have result := good_sound _ smallCase
    rw [image_decode,decoded] at result
    exact good_mono (reach_mono mask subset) result

end FourColor.FivePortLayerReflection
