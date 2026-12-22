import MettapediaFourColor.LocalLadderRail

/-! The cap occupies one meridian per post with one extra at each occupied end. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

def posts (S : Finset (V k)) (b q : Bool) : Finset (X k) :=
  Finset.univ.filter fun x => post b q x ∈ S

def ties (S : Finset (V k)) (b q : Bool) : Finset (Y k) :=
  Finset.univ.filter fun y => tie b q y ∈ S

def track (k : ℕ) : X k ⊕ Bool → J k
  | .inl x => mid x
  | .inr q => if q then first k else last k

def alongRail (k : ℕ) : (X k ⊕ Bool) ≃ J k := by
  apply Equiv.ofBijective (track k)
  have := wide k
  constructor
  · rintro (x|q) (y|p) <;> simp only [track,Fin.ext_iff,mid,first,last]
    · simp only [Sum.inl.injEq, Fin.ext_iff, Nat.add_right_cancel_iff]; exact id
    · cases p <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;>
        intro e <;> exfalso <;> omega
    · cases q <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;>
        intro e <;> exfalso <;> omega
    cases q <;> cases p <;> simp <;> omega
  intro i
  by_cases z : i.val = 0
  · exact ⟨.inr true,Fin.ext z.symm⟩
  by_cases e : i.val+1=m k
  · exact ⟨.inr false,Fin.ext (by change m k - 1 = i.val; omega)⟩
  exact ⟨.inl (socket i),Fin.ext (by change (socket i).val+1 = i.val; simp only [socket]; omega)⟩

theorem socket_end (q : Bool) : socket (track k (.inr q)) = tipX k q := by
  have := wide k
  cases q <;> apply Fin.ext <;>
    simp only [socket,tipX,track,first,last,Bool.false_eq_true,ite_true,ite_false] <;> omega

def allRails (k : ℕ) (b : Bool) : (Bool × J k) ≃ I k where
  toFun p := col b p.1 p.2
  invFun j := (splitAt (localAt b j),foldAt (localAt b j))
  left_inv p := by simp
  right_inv j := by simp [col]

theorem half_count (P : Finset (X k)) :
    ∑ i : J k, (if socket i ∈ P then 1 else 0) = P.card + tips P := by
  let f (i : J k) := if socket i ∈ P then 1 else 0
  change ∑ i : J k, f i = _
  rw [← Equiv.sum_comp (alongRail k) f,Fintype.sum_sum_type,Fintype.sum_bool]
  have z : ∑ x : X k, f (track k (.inl x)) = P.card := by
    simp [f,track]
  change ∑ x : X k, f (track k (.inl x)) +
    (f (track k (.inr true)) + f (track k (.inr false))) = _
  rw [z]
  simp only [f,socket_end,tips,tipCount]
  omega

theorem count_sockets (S : Finset (V k)) (b : Bool) :
    (incoming S b 0).card =
      (posts S b false).card + (posts S b true).card +
      tips (posts S b false) + tips (posts S b true) := by
  let f (j : I k) := if cap b j ∈ S then 1 else 0
  have s (q : Bool) : ∑ i : J k, f (col b q i) = (posts S b q).card + tips (posts S b q) := by
    simpa [f,posts] using half_count (posts S b q)
  rw [incoming,Finset.card_filter]
  change ∑ j : I k, f j = _
  rw [← Equiv.sum_comp (allRails k b) f,Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ i : J k, f (col b true i)) + (∑ i : J k, f (col b false i)) = _
  rw [s,s]
  omega

end
end FourColor.Augment.Local.Ladder
