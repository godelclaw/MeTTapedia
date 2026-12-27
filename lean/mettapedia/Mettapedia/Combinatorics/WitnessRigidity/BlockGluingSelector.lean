import Mettapedia.Combinatorics.WitnessRigidity.BlockGluingPairs

/-!
# One legal point of the two-answer test forces a common order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
open Finset TournamentOrder Quantile
open scoped Classical

variable {A I K M : Type*} {R : A → A → Prop}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable {E : K → A → A → Prop} {d : M}

def Accepts (E : K → A → A → Prop) (q : Node A → A) :=
  (∀ s, q s ∈ s.val) ∧ Agrees E (Link E) q

def choosePair (q : Node A → A) (a b : A) :=
  if h : a ≠ b then q (node a b h) else a

theorem Accepts.picks {q : Node A → A} (h : Accepts E q) (a b : A) :
    choosePair q a b = a ∨ choosePair q a b = b := by
  unfold choosePair
  split
  · exact node_mem.mp (h.1 _)
  · exact .inl rfl

theorem choosePair_comm (q : Node A → A) (a b : A) :
    choosePair q a b = choosePair q b a := by
  by_cases h : a = b
  · rw [h]
  · simp only [choosePair,dite_eq_left h,
      dite_eq_left (Ne.symm h),node_swap a b h]

theorem Accepts.transfer {q : Node A → A} (h : Accepts E q)
    (he : ∀ k, Equivalence (E k)) {k : K} {a x y z : A}
    (nx : ¬ E k a x) (hy : E k a y) (hz : E k a z)
    (hp : choosePair q x y = x) : choosePair q x z = x := by
  have nxy : x ≠ y := fun e => nx (e.symm ▸ hy)
  have nxz : x ≠ z := fun e => nx (e.symm ▸ hz)
  have ht : E k (choosePair q x y) (choosePair q x z) := by
    simp only [choosePair,dite_eq_left nxy,dite_eq_left nxz]
    exact h.2 _ _ k ⟨x,y,z,nxy,nxz,rfl,rfl,(he k).trans ((he k).symm hy) hz⟩
  rw [hp] at ht
  apply (h.picks x z).resolve_right
  intro eq
  rw [eq] at ht
  exact nx ((he k).trans hz ((he k).symm ht))

theorem Accepts.selector {q : Node A → A} (h : Accepts E q)
    (he : ∀ k, Equivalence (E k)) : Selector (Blocks E) (choosePair q) := by
  refine ⟨h.picks,choosePair_comm q,?_⟩
  rintro _ ⟨k,a,rfl⟩ x nx y hy z hz
  exact ⟨h.transfer he nx hy hz,h.transfer he nx hz hy⟩

theorem accepts_of_law (hd : 0 < d)
    (h : Admits (A := fun _ : Node A => A) (Agrees E (Link E)) (two d) (d+d)) :
    ∃ q, Accepts E q := by
  obtain ⟨s,w,hs,hh⟩ := h
  obtain ⟨q,hq,hn⟩ := exists_ne_zero_of_sum_ne_zero
    (hs.total.trans_ne (add_pos hd hd).ne')
  refine ⟨q,?_,hh q hq⟩
  intro t
  have hp : 0 < two d t (q t) := hs.support hq ((hs.nn q hq).lt_of_ne hn.symm) t
  by_contra he
  simp [two,he] at hp

theorem common_iff_accepts [Fintype A] (he : ∀ k, Equivalence (E k)) :
    Common (Blocks E) ↔ ∃ q, Accepts E q := by
  constructor
  · intro hc
    exact accepts_of_law Int.zero_lt_one (joint_of_equal he hc (two_rows Int.zero_lt_one.le)
      (add_nonneg Int.zero_lt_one.le Int.zero_lt_one.le)
      ((link_coupled he Int.zero_lt_one.le).equal he))
  · rintro ⟨q,hq⟩
    exact (hq.selector he).order

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
