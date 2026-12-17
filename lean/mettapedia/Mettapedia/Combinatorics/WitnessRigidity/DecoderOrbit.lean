import Mettapedia.Combinatorics.WitnessRigidity.DecoderActive

/-!
# The exceptional orbit of the one-bit saving

If the reference is active, it uses one slot and carries no information.
The exceptional six-sign packet in that situation can use any spare
coordinate of the projection. Only a section with exactly five physical
coordinates lacks such a coordinate.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity.Observation

open Spin Spin.Packed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → F}
  {S : Finset ι} {v : Frame (Option ι)} {n t j m : ℕ} {e : F}

def physicalSlots (v : Frame (Option ι)) (n : ℕ) :=
  univ.filter fun i => some i ∈ slots v n

theorem physical_mem (i : ι) :
    i ∈ physicalSlots v n ↔ some i ∈ slots v n := by simp [physicalSlots]

theorem physical_size (sz : (slots v n).card = n)
    (pin : none ∈ slots v n ↔ j < n) :
    (physicalSlots v n).card + (if j < n then 1 else 0) = n := by
  have eq : (physicalSlots v n).map Function.Embedding.some = (slots v n).erase none := by
    ext (_|i) <;> simp [physical_mem]
  rw [← card_map (f := Function.Embedding.some),eq]
  split
  · exact (card_erase_add_one (pin.mpr ‹_›)).trans sz
  rw [erase_eq_of_notMem (mt pin.mp ‹_›),add_zero,sz]

theorem orbit_packet (a : AffineProjection (twist f) S) (size : S.card = m+2)
    (rep : Represents v n t e (lift (projected (twist f) S)))
    (sz : (slots v n).card = n) (sub : physicalSlots v n ⊆ S)
    (pin : none ∈ slots v n ↔ j < n) (ref : j < n → v.col j = none)
    (index : j ≤ n) (le : n ≤ 6) (key : t ∈ catalogue n)
    (score : (eval n t Spin.Packed.axis).score = 96)
    (room : j < n → t = conference → m ≠ 3) :
    CanDecode (readings f) 2 (m+1) := by
  obtain ⟨lo,shape,ok⟩ := verified le key score index
  have c := physical_size sz pin
  by_cases plus : j < n ∧ t = conference
  · have ne := room plus.1 plus.2
    have six := shape plus.2
    rw [ite_eq_left plus.1] at c
    have ss : physicalSlots v n ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by rw [eq] at c;omega⟩
    obtain ⟨i,hi,miss⟩ := (ssubset_iff_of_subset sub).mp ss
    let u := v.set n (some i) 1 one_ne_zero
    have eq (k) (hk : k < n) (x) : u.val x k = v.val x k := Frame.set_prev hk
    refine use_packet a size ok (by simp [arity]) (by simp [arity,extra,plus];omega)
      (rep.extend eq) ?_ (T := insert i (physicalSlots v n)) (insert_subset hi sub) ?_ ?_
    · intro h
      simp [u,Frame.set,h.ne,ref h]
    · intro k hk
      unfold u
      rw [arity,extra,ite_eq_left plus,Frame.slots_set]
      rcases mem_insert.mp hk with rfl|b
      · exact mem_insert_self ..
      exact mem_insert_of_mem (physical_mem k |>.mp b)
    rw [card_insert_of_notMem miss,budget,arity,extra,ite_eq_left plus,ite_eq_left plus.1]
    omega
  refine use_packet a size ok (by simp [arity]) (by simp [arity,extra,plus];omega)
    rep ref sub ?_ ?_
  · intro i hi
    rw [arity,extra,ite_eq_right plus,add_zero]
    exact (physical_mem i).mp hi
  rw [budget,arity,extra,ite_eq_right plus]
  split <;> split_ifs at c <;> omega

theorem slot_location (A : Option ι → Option ι → F)
    (q : Quadratic (lift (projected (twist f) S)) A)
    (slots_eq : slots v n = vertices A) : physicalSlots v n ⊆ S := by
  intro i hi
  have a := (physical_mem i).mp hi
  rw [slots_eq] at a
  by_contra miss
  apply active_changes q a
  intro x
  have eq : decode x ∩ S = decode (Spin.turn (some i) x) ∩ S := by
    ext k
    by_cases h : k = i
    · simp [h,miss]
    · simp [decode,spin_other (show some k ≠ some i by simpa),spin_other (show none ≠ some i by simp)]
  simp [lift,projected,eq]

end Mettapedia.Combinatorics.WitnessRigidity.Observation
