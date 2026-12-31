import MettapediaFourColor.StraightIsolatedRing

/-!
# One cut per oriented degree word
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary


namespace Transfer

variable {n : ℕ}

def spin (d a j : ℕ) := (a >>> (j % d)) ||| ((a <<< (d - j % d)) % (2^d))

theorem bit (y : Pattern n) (i : ℕ) (hi : i < n + 5) :
    (BitVec.ofNat (n + 5) (encode y))[i] = y ⟨i,hi⟩ := by
  rw [← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (limit y)]
  exact congrFun (decode y) ⟨i,hi⟩

theorem reading (y : Pattern n) (k : Index n) :
    spin (n + 5) (encode y) k.val = encode (move y k) := by
  have eq : (BitVec.ofNat (n + 5) (encode y)).rotateRight k.val =
      BitVec.ofNat (n + 5) (encode (move y k)) := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [BitVec.getElem_rotateRight,bit _ i hi]
    have km := Nat.mod_eq_of_lt k.isLt
    split
    · rw [bit]
      apply congrArg y
      apply Fin.ext
      rw [Fin.val_add]
      change k.val % _ + i = (k.val + i) % (n + 5)
      rw [km,Nat.mod_eq_of_lt (a := k.val + i) (by omega)]
    · rw [bit]
      apply congrArg y
      apply Fin.ext
      rw [Fin.val_add]
      change i - (n + 5 - k.val % (n + 5)) = (k.val + i) % (n + 5)
      rw [km, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have z := congrArg BitVec.toNat eq
  rw [BitVec.toNat_rotateRight,BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (limit y),Nat.mod_eq_of_lt (limit _)] at z
  exact z

def first (n a : ℕ) :=
  (List.range (n + 5)).all fun j => decide (a ≤ spin (n + 5) a j)

theorem pick (y : Pattern n) :
    ∃ k : Index n, first n (encode (move y k)) = true := by
  obtain ⟨k,_,least⟩ := Finset.exists_min_image Finset.univ
    (fun k => encode (move y k)) Finset.univ_nonempty
  refine ⟨k,List.all_eq_true.mpr ?_⟩
  intro j hj
  let i : Index n := ⟨j,List.mem_range.mp hj⟩
  apply decide_eq_true
  rw [show j = i.val by rfl,reading]
  rw [show move (move y k) i = move y (k+i) by funext l; simp [move,add_assoc]]
  exact least (k+i) (Finset.mem_univ _)

def audit (ban : Pattern n → Bool) (test : ℕ → Bool) (a : ℕ) : Bool :=
  !first n a || ban (see n a) || test a

def survey (ban : Pattern n → Bool) (test : ℕ → Bool) :=
  (List.range (2^(n + 5))).all (audit ban test)

def offset (u : Index n → View) (j : Index n) := fun i => u (j+i)

theorem surveyed {ban : Pattern n → Bool} {test : ℕ → Bool}
    (pass : survey ban test)
    (bound : ∀ v : Index n → View, (∀ i, v i ∈ View.states) →
      (∀ i, View.Link (v i) (v (i + 1))) →
      test (encode (ring v)) → (∑ i, View.bill (v i) (v (i + 1))) + 216 ≤ 36 * ((n:ℤ)+5))
    (u : Index n → View) (mem : ∀ i, u i ∈ View.states)
    (travel : ∀ i, View.Link (u i) (u (i + 1)))
    (reject : ∀ j, ban (ring (offset u j)) = false) :
    (∑ i, View.bill (u i) (u (i + 1))) + 216 ≤ 36 * ((n:ℤ)+5) := by
  obtain ⟨j,t⟩ := pick (ring u)
  have f := List.all_eq_true.mp pass _ (List.mem_range.mpr (limit (ring (offset u j))))
  change first n (encode (ring (offset u j))) = true at t
  simp only [audit,t,decode,reject,Bool.not_true,Bool.false_or] at f
  have b := bound (offset u j) (fun _ => mem _)
    (fun i => by simpa [offset,add_assoc] using travel (j+i)) f
  have r := Equiv.sum_comp (Equiv.addLeft j) (fun i => View.bill (u i) (u (i + 1)))
  simp only [Equiv.coe_addLeft,add_assoc] at r
  rwa [← r]

end Transfer


end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
