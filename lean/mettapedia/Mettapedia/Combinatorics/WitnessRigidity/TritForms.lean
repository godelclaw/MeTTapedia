import Mettapedia.Combinatorics.WitnessRigidity.TritBlank

/-!
# Verifying orbit representatives

Each byte gives two three-bit slot numbers and a sign. A square
can encode a constant. A candidate may omit slots, repeat variables
or propose a singular relabeling. Exact evaluation and the number
of active physical signs suffice to rule out all invalid matches.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

namespace Packed

variable {ι : Type*} [DecidableEq ι] {i j : ι} {x : Finset ι}
variable {a b k n r t : ℕ} {u v : Frame ι} {f g : Finset ι → F} {p q : Mask} {S T : Finset ι}
variable {A : ι → ι → F} {e : F}

instance : Zero Mask := ⟨blank⟩
instance : Add Mask := ⟨Mask.plus⟩
instance : Mul Mask := ⟨Mask.times⟩
instance : Neg Mask := ⟨Mask.opposite⟩

def signedTerm {α : Type} [Neg α] (c : ℕ) (u : α) : α := if c % 2 = 0 then u else -u

def poly {α : Type} [Zero α] [Add α] [Neg α] [Mul α] (z : ℕ → α) : ℕ → ℕ → α
  | 0, _ => 0
  | t+1, c =>
    if c = 0 then 0 else
      signedTerm (c >>> 6) (z (c % 8) * z ((c >>> 3) % 8)) + poly z t (c >>> 8)

def eval {α : Type} [Zero α] [Add α] [Neg α] [Mul α]
    (n code : ℕ) (z : ℕ → α) : α :=
  poly (fun j => if j < n then z j else 0) 29 code

theorem eval_congr {α : Type} [Zero α] [Add α] [Neg α] [Mul α]
    {z y : ℕ → α} (e : ∀ i, i < n → z i = y i) : eval n t z = eval n t y := by
  unfold eval
  congr 1
  funext i
  split
  · exact e i ‹_›
  rfl

theorem At.signedTerm (h : At p k e) (c : ℕ) :
    At (signedTerm c p) k (signedTerm c e) := by
  unfold Packed.signedTerm
  split
  · exact h
  exact h.opposite

theorem poly_at {z : ℕ → Mask} {y : ℕ → F} (h : ∀ i, At (z i) k (y i)) (r c : ℕ) :
    At (poly z r c) k (poly y r c) := by
  induction r generalizing c with
  | zero => exact blank_at _
  | succ r ih =>
    rw [poly,poly]
    split
    · exact blank_at _
    exact (((h _).times (h _)).signedTerm _).plus (ih _)

theorem eval_at {z : ℕ → Mask} {y : ℕ → F} (h : ∀ i, i < n → At (z i) k (y i)) :
    At (eval n t z) k (eval n t y) := by
  apply poly_at
  intro i
  split
  · exact h i ‹_›
  exact blank_at _

theorem eval_axis (v : Frame ι) (hn : r ≤ n) (le : n ≤ 8) (t : ℕ) :
    Reads v n (eval r t axis) (fun x => eval r t (v.val x)) := by
  intro x k hk hx
  apply eval_at
  intro i hi
  rw [← hx _ (hi.trans_le hn)]
  exact axis_at ((hi.trans_le hn).trans_le le) hk

/-- A representative modulo independent sign switches, relabeling and scale. -/
def Represents (v : Frame ι) (n t : ℕ) (e : F) (f : Finset ι → F) : Prop :=
  e ≠ 0 ∧ ∀ x, eval n t (v.val x) = e * f x

def Listed (n : ℕ) (book : List ℕ) (f : Finset ι → F) : Prop :=
  ∃ t ∈ book, ∃ v : Frame ι, ∃ e, Represents v n t e f

theorem Represents.reads (h : Represents v r t e f) (hn : r ≤ n) (le : n ≤ 8) :
    Reads v n (eval r t axis) (fun x => e * f x) := by
  intro x k hk hx
  change At _ _ (e * f x)
  rw [← h.2]
  exact eval_axis v hn le t x k hk hx

theorem Represents.extend (h : Represents v r t e f) (he : ∀ i, i < r → ∀ x, u.val x i = v.val x i) :
    Represents u r t e f :=
  ⟨h.1,fun x => (eval_congr (fun i hi => he i hi x)).trans (h.2 _)⟩

def Frame.set (v : Frame ι) (a : ℕ) (j : ι) (z : F) (hz : z ≠ 0) : Frame ι where
  col i := if i = a then j else v.col i
  sgn i := if i = a then z else v.sgn i
  nz i := by split; exact hz; exact v.nz i

theorem Frame.set_prev {hz : e ≠ 0} (ha : b < a) :
    (v.set a i e hz).val x b = v.val x b := by simp [Frame.val,Frame.set,ha.ne]

theorem Frame.slots_set {hz : e ≠ 0} :
    slots (v.set a i e hz) (a+1) = insert i (slots v a) := by
  rw [slots,range_add_one,image_insert,show (v.set a i e hz).col a = i by simp [Frame.set]]
  congr 1
  apply image_congr
  intro j hj
  simp [Frame.set,(mem_range.mp hj).ne]

theorem Represents.pad (h : Represents v r t e f) (sub : slots v r ⊆ S) (cr : (slots v r).card = r)
    (sz : S.card = n) (le : r ≤ n) :
    ∃ u : Frame ι, Represents u r t e f ∧ slots u n = S := by
  suffices aux : ∀ a, r ≤ a → a ≤ n → ∃ u : Frame ι, Represents u r t e f ∧
      slots u a ⊆ S ∧ (slots u a).card = a by
    obtain ⟨u,hu,hs,hc⟩ := aux n le le_rfl
    exact ⟨u,hu,eq_of_subset_of_card_le hs (by omega)⟩
  intro a ha
  induction a,ha using Nat.le_induction with
  | base => exact fun _ => ⟨v,h,sub,cr⟩
  | succ a ha ih =>
    intro hle
    obtain ⟨u,hu,hs,hc⟩ := ih (by omega)
    have ss : slots u a ⊂ S := ⟨hs,fun sup => by have := card_le_card sup; omega⟩
    obtain ⟨i,hi,hn⟩ := (ssubset_iff_of_subset hs).mp ss
    refine ⟨u.set a i 1 one_ne_zero,hu.extend (fun _ hl _ =>
      Frame.set_prev (hl.trans_le ha)),?_⟩
    rw [Frame.slots_set,card_insert_of_notMem hn,hc]
    exact ⟨insert_subset hi hs,rfl⟩

variable [Fintype ι]

theorem Represents.covers (h : Represents v n t e f) (q : Quadratic f A)
    (sz : (vertices A).card = n) : slots v n = vertices A ∧ Distinct v n := by
  apply exact_slots _ sz
  intro i hi
  by_contra hn
  apply active_changes q hi
  intro x
  apply mul_left_cancel₀ h.1
  rw [← h.2,← h.2]
  apply eval_congr
  intro a ha
  exact (Frame.val_other (fun he => hn (mem_slots.mpr ⟨a,ha,he⟩)) x).symm

end Packed

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
