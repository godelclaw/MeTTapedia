import ZeroStructure

/-!
# Comparing opposite singletons

An edge through a full corner cannot connect two full corners if a
free pair of untouched sites is available. The jump of the low sum
on this edge determines the difference of the two coefficients.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

variable {S : Row} {a : Z → ℚ} {i j k : I} {x y : X} {z w : Z}

theorem bit_flip {b c : Bool} (n : b ≠ c) : (!b) = c := by cases b <;> cases c <;> simp_all

theorem pair_bits (i j : I) (x : X) : ask i j (corner x) = (x i,x j) := by
  simp [ask,read_corner]

theorem low_diff (S : Row) (a : Z → ℚ) (x y : X) :
    low S a x - low S a y = ∑ z ∈ lower S, a z * (value z x - value z y) := by
  simp only [low,eval,id_eq,← sum_sub_distrib,mul_sub]

variable (h : Zero S a)
include h

omit h in
theorem pair_cancel (m : z ∈ Live S i) (p : w ∈ Live S i) (d : z ≠ w)
    (r : ∀ t ∈ lower S, t ≠ z → t ≠ w → value t x = value t y) :
    low S a x - low S a y =
      a z * (value z x - value z y) + a w * (value w x - value w y) := by
  rw [low_diff,← sum_pair d (f := fun t => a t * (value t x - value t y))]
  symm
  apply sum_subset (insert_subset (mem_live.mp m).1 (singleton_subset_iff.mpr (mem_live.mp p).1))
  intro t mt n
  simp only [mem_insert,mem_singleton,not_or] at n
  rw [r t mt n.1 n.2,sub_self,mul_zero]

theorem Zero.absent {y' : Z} (m : z ∈ Live S i) (p : w ∈ Live S i) (d : z ≠ w)
    (mt : y' ∈ lower S) (nz : y' ≠ z) (nw : y' ≠ w) : y' i = 1 := by
  by_contra v
  have t := mem_live.mpr ⟨mt,v⟩
  rw [Live,pair_closed (h.limit i).2 m p d,mem_insert,mem_singleton] at t
  exact t.elim nz nw

theorem Zero.free_other (m : z ∈ Live S i) (p : w ∈ Live S i) (d : z ≠ w)
    (e : supp z = {i}) (r : supp w = {i}) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Free S {j,k} := by
  by_contra v
  obtain ⟨t,mt,q⟩ := blocked h.thin jk v
  have l : supp t ≠ {i} := by
    intro b
    have := congrArg Finset.card (b.symm.trans q)
    rw [card_singleton,card_compl,card_pair jk] at this
    exact (by decide : ¬ 1 = Fintype.card I - 2) this
  have u := h.absent m p d mt (fun b => l (b.symm ▸ e)) (fun b => l (b.symm ▸ r))
  exact (mem_supp _ _).mp (show i ∈ supp t by simp [q,ij,ik]) u

theorem Zero.difference (mz : z ∈ singles S) (mw : w ∈ singles S) (d : w ≠ z)
    (e : supp w = supp z) : a z - a w = 1 ∨ a z - a w = -1 := by
  obtain ⟨i,r⟩ := card_eq_one.mp (show (supp z).card = 1 from (mem_filter.mp mz).2)
  have f := e.trans r
  have m := low_live (i := i) (one_low mz) (by simp [r])
  have p := low_live (i := i) (one_low mw) (by simp [f])
  obtain ⟨j,v⟩ := exists_ne i
  obtain ⟨k,u,t⟩ := third i j (by decide)
  have free := h.free_other m p d.symm r f v.symm u.symm t.symm
  have inj := ask_size (h.ask_all t.symm free) h.four.le
  obtain ⟨b,hb⟩ := card_pos.mp (lt_of_lt_of_eq (by decide : 0 < 2)
    (h.split h.moderate (free_one h.thin i) (z i) (mem_live.mp m).2).symm)
  obtain ⟨mb,eb⟩ := mem_filter.mp hb
  let X := readAt b
  have bx : corner X ∈ top S := by rw [corner_read (mem_filter.mp mb).2]; exact mb
  have g : X i = readAt z i := by simp [X,readAt,eb]
  have no : corner (flip X i) ∉ top S := by
    intro q
    have eq := inj q bx (by rw [pair_bits,pair_bits,flip_off _ v,flip_off _ u])
    have l := congrArg (fun z => readAt z i) eq
    simp [read_corner,flip_at] at l
  have change := pair_cancel (a := a) (x := X) (y := flip X i) m p d.symm (by
    intro a ma nz nw
    apply same_on_support
    intro l ml
    exact (flip_off X (show l ≠ i from fun q =>
      (mem_supp _ _).mp ml (q.symm ▸ h.absent m p d.symm ma nz nw))).symm)
  have n := h.opposite_bit m p d.symm
  rw [h.compute,h.compute,ite_eq_left bx,ite_eq_right no,flip_sign,
    single_x m r,single_x m r,single_x p f,single_x p f,flip_at,g,bit_flip n] at change
  simp [n,n.symm] at change
  rcases parity_cases X with a|a <;> rw [a] at change
  · right; linarith
  left; linarith

end SignedFaces.Cube
