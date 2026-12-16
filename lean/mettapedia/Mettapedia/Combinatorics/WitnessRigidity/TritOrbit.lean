import Mettapedia.Combinatorics.WitnessRigidity.TritForms

/-!
# Checking one light extension

A four-bit tag either names an unused slot or selects a polynomial.
For the second alternative the next 33 bits encode eight signed
slot choices and a global sign. Every claimed equality is checked on
the full mask. The certificate is merely a source of suggestions.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Spin
open scoped symmDiff

namespace Packed

variable {ι : Type*} [DecidableEq ι] {i j : ι} {x : Finset ι}
variable {a b k n r t : ℕ} {u v : Frame ι} {f g : Finset ι → F} {p q : Mask} {S T : Finset ι}
variable {A : ι → ι → F} {e : F}
variable {c m : ℕ} {book : List ℕ}

def index (n c i : ℕ) : ℕ := ((c >>> (4*i)) % 8) % n

def rename {α : Type} [Neg α] (n c : ℕ) (z : ℕ → α) (i : ℕ) :=
  signedTerm (c >>> (4*i+3)) (z (index n c i))

def Frame.renamed (v : Frame ι) (n c : ℕ) : Frame ι where
  col i := v.col (index n c i)
  sgn := rename n c v.sgn
  nz i := by
    unfold rename signedTerm
    split
    · exact v.nz _
    exact neg_ne_zero.mpr (v.nz _)

theorem signedTerm_mul (c : ℕ) (a b : F) :
    signedTerm c (a*b) = a * signedTerm c b := by
  unfold signedTerm
  split <;> simp

theorem Frame.renamed_val (v : Frame ι) (x : Finset ι) (i : ℕ) :
    (v.renamed n c).val x i = rename n c (v.val x) i := by
  simp only [Frame.val,renamed,rename,signedTerm_mul]

def orbitTest (n c t : ℕ) (p : Mask) : Bool :=
  (eval n t (rename n c axis)).same (signedTerm (c >>> 32) p)

def test (n : ℕ) (book : List ℕ) (p : Mask) (c : ℕ) : Bool :=
  let tag := c % 16
  if tag < 8 then decide (tag < n) && p.ignores tag
  else match book[tag-8]? with
    | none => false
    | some t => orbitTest n (c >>> 4) t p

theorem orbitTest_sound (eq : orbitTest n c t p = true)
    (rd : Reads v n p (fun x => e * f x)) (le : n ≤ 8) (he : e ≠ 0) :
    Represents (v.renamed n c) n t (signedTerm (c >>> 32) e) f := by
  constructor
  · unfold signedTerm
    split
    · exact he
    exact neg_ne_zero.mpr he
  intro x
  obtain ⟨k,hk,h⟩ := realize v x 8
  have ha : At (eval n t (rename n c axis)) k (eval n t ((v.renamed n c).val x)) := by
    apply eval_at
    intro i hi
    have j : index n c i < n := Nat.mod_lt _ (by omega)
    rw [Frame.renamed_val]
    unfold rename
    rw [← h _ (j.trans_le le)]
    exact (axis_at (j.trans_le le) hk).signedTerm _
  rw [Mask.eq_of_same eq] at ha
  have b := (rd x k hk (h.mono le)).signedTerm (c >>> 32)
  change At _ _ (signedTerm _ (e * f x)) at b
  rw [mul_comm e,signedTerm_mul,mul_comm (f x)] at b
  exact ha.unique b

variable [Fintype ι]

theorem test_sound (ht : test n book p c = true)
    (rd : Reads v n p (fun x => e * f x)) (le : n ≤ 8) (he : e ≠ 0)
    (q : Quadratic f A) (d : Distinct v n) (hs : slots v n = vertices A) :
    Listed n book f := by
  unfold test at ht
  dsimp only at ht
  split at ht
  · obtain ⟨lt,ign⟩ := Bool.and_eq_true_iff.mp ht
    have lt := of_decide_eq_true lt
    have act := col_mem v lt
    rw [hs] at act
    exact (active_changes q act (fun x => mul_left_cancel₀ he (rd.unused le d lt ign x))).elim
  split at ht
  · contradiction
  next t h =>
    obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨t,eq ▸ List.getElem_mem hi,_,_,orbitTest_sound ht rd le he⟩

end Packed

end Spin
end Mettapedia.Combinatorics.WitnessRigidity
