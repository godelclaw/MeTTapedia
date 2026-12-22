import MettapediaFourColor.LocalLadderPartner
import MettapediaFourColor.LocalGrow

/-! The same spherical ladders admitting a trapped legal start also admit
a maximum cut from which strict single-edge additions suffice. -/
namespace FourColor.Augment.Local.Ladder.Best
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

theorem firstPair (b q : Bool) {i : J k} (a : 1 < i.val) {p : Bool} {j : J k}
    (e : col b p j = mate 1 (col b q i)) : 1 < j.val := by
  have u := congrArg (mate 1) e
  rw [mate_mate] at u
  by_contra! h
  have w := wide k
  let f : J k := ⟨1,by omega⟩
  have z : mate 1 (col b p (first k)) = col b p f := adjacent_slots b p rfl rfl
  rcases Nat.eq_zero_or_pos j.val with l | l
  · rw [show j = first k from Fin.ext l,z] at u
    have d : f = i := by simpa using congrArg (fun x => foldAt (localAt b x)) u
    have t : i.val = 1 := congrArg Fin.val d.symm
    omega
  rw [show j = f from Fin.ext (by simp only [f]; omega),← z,mate_mate] at u
  have d : first k = i := by simpa using congrArg (fun x => foldAt (localAt b x)) u
  have t : i.val = 0 := congrArg Fin.val d.symm
  omega

theorem one_return (b q : Bool) (i : J k) :
    partner (partner (line b (one k) (col b q i))) = line b (one k) (col b q i) := by
  rw [at_one]
  split
  · rw [at_foot,ite_eq_left (by assumption)]
  next a =>
    split
    · rw [at_two,ite_eq_left (by assumption)]
    next l =>
      obtain ⟨p,j,e⟩ := every b (mate 1 (col b q i))
      have d := firstPair b q (i := i) (by omega) e
      rw [← e,at_one,ite_eq_right (by omega),ite_eq_right (by omega),e,mate_mate]

theorem two_return (b q : Bool) (i : J k) :
    partner (partner (line b (two k) (col b q i))) = line b (two k) (col b q i) := by
  rw [at_two]
  split
  next a => rw [at_one,ite_eq_right (by omega),ite_eq_left a]
  next a =>
    obtain ⟨p,j,e⟩ := every b (mate 2 (col b q i))
    have d : j.val ≠ 0 := by
      intro z
      have u := congrArg (mate 2) e
      rw [mate_mate,fold_first b p j z] at u
      have h : j = i := by simpa using congrArg (fun x => foldAt (localAt b x)) u
      exact a (h ▸ z)
    rw [← e,at_two,ite_eq_right d,e,mate_mate]

theorem next_level (b : Bool) (j : I k) :
    (graph k).Adj (line b (one k) j) (line b (two k) j) :=
  edge_line b rfl j

theorem bar_pair (t : Row k) (j : I k) :
    (graph k).Adj (bar t j) (partner (bar t j)) ∧ partner (partner (bar t j)) = bar t j := by
  let b := northOrSouth t
  let u := index b t
  by_cases a : 2 < u.val
  · have row (x : I k) : partner (bar t x) = bar t (mate t x) := by
      have h : 2 < (index (northOrSouth t) t).val := a
      simp only [bar,partner,ite_eq_right (show (index (northOrSouth t) t).val ≠ 0 by omega),
        ite_eq_right (show (index (northOrSouth t) t).val ≠ 1 by omega),
        ite_eq_right (show ¬((index (northOrSouth t) t).val = 2 ∧
          (foldAt (localAt (northOrSouth t) x)).val = 0) by omega)]
    rw [row,row,mate_mate]
    exact ⟨rung _ _,rfl⟩
  obtain ⟨q,i,h⟩ := every b j
  have ht : bar t j = line b u (col b q i) := by rw [h]; simp only [line,u,index_index]
  rw [ht]
  have cases' : u = endAt k false ∨ u = one k ∨ u = two k := by
    simp only [Fin.ext_iff,endAt,one,two,Bool.false_eq_true,ite_false]
    omega
  rcases cases' with d|d|d <;> rw [d]
  · have z : line b (endAt k false) (col b q i) = foot b q i := by
      rw [line,index_end]; rfl
    rw [z]
    refine ⟨?_,foot_return b q i⟩
    rw [at_foot]
    split
    · exact inner_edge _ _ _
    split
    · have r := rung_line b (endAt k false) (col b q i)
      rw [line,line,index_end] at r
      exact r
    exact Adj.symm (G := graph k) ⟨_,attach b q i⟩
  · refine ⟨?_,one_return b q i⟩
    rw [at_one]
    split
    · exact (inner_edge _ _ _).symm
    split
    · exact next_level _ _
    exact rung_line _ _ _
  refine ⟨?_,two_return b q i⟩
  rw [at_two]
  split
  · exact (next_level _ _).symm
  exact rung_line _ _ _

theorem valid (v : V k) :
    (graph k).Adj v (partner v) ∧ partner (partner v) = v := by
  rcases v with ⟨t,j⟩|⟨b,q,x⟩|⟨b,q,y⟩
  · exact bar_pair _ _
  · exact post_pair _ _ _
  exact ⟨crossbar _ _ _,by simp [partner,tie]⟩

def matching (k : ℕ) : SimpleGraph (V k) where
  Adj u v := partner u = v
  symm := by constructor; rintro v _ rfl; exact (valid v).2
  loopless := ⟨fun v => (valid v).1.ne.symm⟩

theorem state (k : ℕ) : State (graph k) (matching k) signs := by
  refine ⟨?_,?_,?_⟩
  · rintro u v (h : partner u = v)
    exact h ▸ (valid u).1
  · intro i j l e f
    exact (show partner i = j from e).symm.trans f
  intro i j e n h
  obtain ⟨b,q,w,a,d⟩ := mandatory (show (req (graph k) signs).Adj i j from ⟨e,h⟩)
  have f : (matching k).Adj (foot b q w) (post b q (socket w)) := by
    change partner _ = _
    have := even k
    rw [at_foot,ite_eq_right (by omega),ite_eq_right (by omega)]
  rcases Sym2.eq_iff.mp d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact n f
  exact n f.symm

theorem finish (k : ℕ) :
    Peak (graph k) signs ∧ value (now (state k)) = 0 ∧
      StrictPath (Both (graph k) 1 1)
        (now (base ((peak k).stable (geometry k)))) (now (state k)) := by
  refine ⟨peak k,?_,grow _ _ (forced (state k))⟩
  change (Finset.univ.filter (Free (matching k))).card = 0
  exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ a => a (partner v) rfl)

end
end FourColor.Augment.Local.Ladder.Best
