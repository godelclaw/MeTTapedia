import Mettapedia.Combinatorics.WitnessRigidity.ProbeLines

/-!
# Lower-layer coefficients that affect the support

With one unused pivot site a literal moves the reference face.
With exactly two pivot sites a ternary sum works instead.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}
variable {A : Finset ι} {j l : ι}

variable {B : ℕ}

def FloorBound (m B r : ℕ) := 2^r * (2 * 2^m) ≤ 2^r * B + 2 * 2^m

def Capped (D : Finset ι) (B : ℕ) (f : Finset ι → F) :=
  DegreeLE f D.card ∧ coefficient f D = 1 ∧ weight f ≤ B

def Separates (D T : Finset ι) (B : ℕ) :=
  ∃ f g : Finset ι → F, Capped D B f ∧ Capped D B g ∧ models f ≠ models g ∧
    ∀ S, T ≠ S → coefficient f S = coefficient g S

theorem FloorBound.covers (e : FloorBound m B r) (le : k ≤ r)
    (w : 2^k * n + 2 * 2^m ≤ 2^k * (2 * 2^m)) : n ≤ B := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) le
  have a := Nat.mul_le_mul_right (2 * 2^m - n) p
  rw [Nat.mul_sub,Nat.mul_sub] at a
  have := Nat.two_pow_pos m
  unfold FloorBound at e
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
  omega

theorem line_bound (na : i ∉ A) (sz : T.card = A.card)
    (le : (T \ A).card + 1 ≤ r) (floor : FloorBound (insert i A)ᶜ.card B r)
    (h : 2 * n + 2^(A ∪ T)ᶜ.card = 2^Aᶜ.card + 2^Tᶜ.card) :
    n ≤ B := by
  apply floor.covers (le_refl r)
  have t : Tᶜ.card = Aᶜ.card := by rw [card_compl,card_compl,sz]
  rw [t] at h
  have a := twice_compl na
  have b := volume A T
  have d := Nat.mul_le_mul_right (2^(A ∪ T)ᶜ.card)
    (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  rw [pow_succ] at d
  have pos : 0 < 2^(insert i A)ᶜ.card := by positivity
  linarith [congrArg (2^r * ·) h,congrArg (2^r * ·) a]

theorem oriented_pair (na : i ∉ A) (nt : i ∉ T) (sz : T.card ≤ A.card)
    (large : 1 ≤ (T \ A).card)
    (bound : ∀ n : ℕ, 2 * n + 2^(A ∪ T)ᶜ.card = 2^Aᶜ.card + 2^Tᶜ.card → n ≤ B)
    (room : (A ∪ T)ᶜ.card ≥ 2 ∨ (T \ A).card ≤ 2) :
    Separates (insert i A) T B := by
  have miss : ¬ A ⊆ T := by
    intro sub
    have := eq_of_subset_of_card_le sub sz
    subst T
    simp at large
  have ntD : T ≠ insert i A := fun u => nt (u.symm ▸ mem_insert_self ..)
  have no : A ≠ insert i A := fun u => na (u.symm ▸ mem_insert_self ..)
  have off : insert i T ≠ insert i A := by
    intro e
    apply miss
    apply (insert_sub na).mp
    rw [e]
    exact subset_insert ..
  have side (j : ι) (n : j ≠ i) : insert j A ≠ insert i A := by
    intro eq
    have v : i ∈ insert j A := eq.symm ▸ mem_insert_self ..
    simp [n.symm,na] at v
  have term {S : Finset ι} (h : S.card ≤ A.card + 1) :
      Cost (monomial F S) (insert i A).card :=
    (monomial_cost F S).mono (by rwa [card_insert_of_notMem na])
  have finish (f g : Finset ι → F) (c : Cost f (insert i A).card) (d : Cost g (insert i A).card)
      (lead : coefficient f (insert i A) = 1)
      (zero : f T = 0) (live : g T ≠ 0)
      (p : 2 * weight f + 2^(A ∪ T)ᶜ.card = 2^Aᶜ.card + 2^Tᶜ.card ∧
        2 * weight g + 2^(A ∪ T)ᶜ.card = 2^Aᶜ.card + 2^Tᶜ.card)
      (e : ∀ S, T ≠ S → coefficient f S = coefficient g S) :
      Separates (insert i A) T B := by
    have lead' := (e _ ntD).symm.trans lead
    refine ⟨f,g,⟨c.degree,lead,bound _ p.1⟩,
      ⟨d.degree,lead',bound _ p.2⟩,?_,e⟩
    intro eq
    have m : T ∈ models g := mem_filter.mpr ⟨mem_univ _,live⟩
    rw [← eq] at m
    exact (mem_filter.mp m).2 zero
  have ca := term (S := A) (by omega)
  have ct := term (S := T) (by omega)
  have ci := term (S := insert i T) (by rw [card_insert_of_notMem nt]; omega)
  have cj (j : ι) := term (card_insert_le j A)
  rcases room with big|two
  · have extra := Finset.exists_mem_ne (s := (A ∪ T)ᶜ) (by omega : 1 < (A ∪ T)ᶜ.card) i
    obtain ⟨j,hj,nj⟩ := extra
    have c := (((cj i).add (cj j)).sub ca).sub ci
    have z : move A T i j T = 0 := by simp [move,monomial,insert_subset_iff,miss,nt]
    refine finish (move A T i j) (move A T i j + monomial F T) c (c.add ct) ?_ z (by simp [z,monomial])
      (move_volume na nt nj (mem_compl.mp hj)) ?_
    · simp [move,coefficient_sub,coefficient_add,coefficient_monomial,side j nj,no,off]
    intro S ne
    simp [coefficient_add,coefficient_monomial,ne]
  obtain ⟨j,l,e⟩ : ∃ j l, T \ A = {j,l} := by
    rcases (show (T \ A).card = 1 ∨ (T \ A).card = 2 by omega) with a|a
    · obtain ⟨j,e⟩ := card_eq_one.mp a
      exact ⟨j,j,by simpa using e⟩
    obtain ⟨j,l,_,e⟩ := card_eq_two.mp a
    exact ⟨j,l,e⟩
  have nj : j ≠ i := fun t => nt (t ▸ (mem_sdiff.mp (show j ∈ T \ A by rw [e]; simp)).1)
  have nl : l ≠ i := fun t => nt (t ▸ (mem_sdiff.mp (show l ∈ T \ A by rw [e]; simp)).1)
  have c := ((((cj i).add (cj j)).add (cj l)).sub ca).add ci
  have z : tilt A T i j l T = 0 := by simp [tilt,monomial,insert_subset_iff,miss,nt]
  refine finish (tilt A T i j l) (tilt A T i j l - monomial F T) c (c.sub ct) ?_ z (by simp [z,monomial]) (tilt_volume na nt nj nl e) ?_
  · simp [tilt,coefficient_sub,coefficient_add,coefficient_monomial,side j nj,side l nl,no,off]
  intro S ne
  simp [coefficient_sub,coefficient_monomial,ne]

theorem line_pair (na : i ∉ A) (nt : i ∉ T) (sz : T.card = A.card)
    (large : 2 ≤ (T \ A).card) (le : (T \ A).card + 1 ≤ r)
    (floor : FloorBound (insert i A)ᶜ.card B r)
    (room : (A ∪ T)ᶜ.card ≥ 2 ∨ (T \ A).card = 2) :
    Separates (insert i A) T B :=
  oriented_pair na nt sz.le (by omega) (fun _ h => line_bound na sz le floor h) (by omega)

theorem late_pair (sz : D.card = T.card + 1) (big : 3 ≤ (D \ T).card)
    (le : (D \ T).card ≤ r) (floor : FloorBound Dᶜ.card B r)
    (room : (D \ T).card ≤ max 3 Dᶜ.card) : Separates D T B := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (D \ T).card by omega)
  obtain ⟨hd,nt⟩ := mem_sdiff.mp hi
  have cap := sizes D T
  have same : T \ D.erase i = T \ D := by
    ext x
    by_cases hj : x = i
    · simp [hj,nt]
    simp [hj]
  have u := overlap (D.erase i) T
  have c := card_erase_of_mem hd
  have d : (D.erase i)ᶜ.card = Dᶜ.card + 1 := by
    rw [card_compl,card_compl]
    have := card_le_univ D
    omega
  rw [← insert_erase hd] at floor ⊢
  rw [same,d] at u
  apply line_pair (notMem_erase i D) nt (by omega) _ _ floor <;> rw [same] <;> omega

theorem affine_pair (h : T ∈ affine_probes D r) (pos : 2 ≤ r)
    (floor : FloorBound Dᶜ.card B r) : Separates D T B := by
  by_cases z : T ∈ requested D
  · have a (f : Finset ι → F) (e : Restricted D f) : Capped D B f :=
      ⟨e.1,e.2.1,floor.covers pos (by have := e.2.2; omega)⟩
    obtain ⟨f,g,p,q,n,e⟩ := indispensable z
    exact ⟨f,g,a f p,a g q,n,e⟩
  have t : T ∈ layers D r 0 := (mem_union.mp h).resolve_right z
  obtain ⟨k,pk,le,tt⟩ := top_iff.mp t
  obtain ⟨d,c,_⟩ := exchange_lead tt pk
  have n := missing (grid_mem.mp tt).1 pk
  have s : weight (swapped D T) ≤ B := floor.covers le (exchange_weight tt).le
  have w : 2^Dᶜ.card ≤ B := floor.covers pos (by omega)
  refine ⟨monomial F D,swapped D T,
    ⟨(minimum_instance D).degree,(minimum_restricted D).2.1,by rwa [monomial_weight]⟩,
    ⟨d,c,s⟩,?_,fun _ l => (invisible D l).symm⟩
  intro eq
  have mt : T ∈ models (swapped D T) :=
    mem_filter.mpr ⟨mem_univ _,by simp [swapped,monomial,n]⟩
  rw [← eq] at mt
  exact (mem_filter.mp mt).2 (by simp [monomial,n])

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
