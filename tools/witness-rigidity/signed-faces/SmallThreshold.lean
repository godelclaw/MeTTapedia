import SignedCube

/-!
# Sharp small strict separators

On two signs a nonconstant face can contribute with the correct sign
at at most one corner. Consequently an extremum has a constant, and
its other two faces must have full width. Three-variable strict
separation with a free threshold needs four nonconstant faces. At that
price every face is a singleton of the sign cube.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

variable {α : Type*} {T : Finset α} {a : α → ℚ}

theorem unique_good {z : Words 2} {x y : Point 2} {b : ℚ} (nu : ¬unit z)
    (p : 0 < parity x * (b * value z x)) (q : 0 < parity y * (b * value z y)) : x = y := by
  have sign_eq : parity x = parity y := by
    rw [← mul_assoc] at p q
    have r := pos_of_mul_pos_left p (val_nonneg z x)
    have t := pos_of_mul_pos_left q (val_nonneg z y)
    rcases parity_cases x with f|f <;> rcases parity_cases y with g|g <;> rw [f] at r <;> rw [g] at t <;> linarith
  have match_at (w : Point 2) (e : 0 < parity w * (b * value z w)) (j : Fin 2) (d : z j ≠ 1) :
      z j = corner w j := by
    by_contra v
    rw [clash_zero z w j d v] at e
    simp at e
  have eq (j : Fin 2) (d : z j ≠ 1) : x j = y j := by
    have r := (match_at x p j d).symm.trans (match_at y q j d)
    unfold corner at r
    cases t : x j <;> cases u : y j <;> simp [t,u] at r ⊢
  obtain ⟨j,d⟩ : ∃ j, z j ≠ 1 := by
    by_contra f
    exact nu fun j => by by_contra w; exact f ⟨j,w⟩
  have m := eq j d
  rw [parity,parity,Fin.prod_univ_two,Fin.prod_univ_two] at sign_eq
  have h : x 0 = y 0 ∧ x 1 = y 1 := by
    fin_cases j
    · change x 0 = y 0 at m
      rw [m] at sign_eq
      exact ⟨m,by cases v : x 1 <;> cases w : y 1 <;> cases s : y 0 <;>
        (norm_num [v,w,s,sign] at sign_eq) <;> rfl⟩
    change x 1 = y 1 at m
    rw [m] at sign_eq
    exact ⟨by cases v : x 0 <;> cases w : y 0 <;> cases s : y 1 <;>
      (norm_num [v,w,s,sign] at sign_eq) <;> rfl,m⟩
  funext k
  fin_cases k
  · exact h.1
  exact h.2

theorem strict.one {w : α → Words 1} (h : strict T w a) : 2 ≤ T.card := by
  have p := h fun _ => true
  have q := h fun _ => false
  norm_num [parity,Fin.prod_univ_one,sign] at p q
  by_contra l
  rcases show T.card = 0 ∨ T.card = 1 by omega with m|m
  · simp [eval,card_eq_zero.mp m] at p
  obtain ⟨t,rfl⟩ := card_eq_one.mp m
  rw [eval,sum_singleton] at p q
  have u := pos_of_mul_pos_left p (val_nonneg _ _)
  have f := mul_nonneg u.le (val_nonneg (w t) (fun _ => false))
  linarith

theorem strict.unit_of_three {w : α → Words 2} (h : strict T w a) (l : T.card ≤ 3) :
    ∃ t ∈ T, unit (w t) := by
  by_contra no
  have g (x : Point 2) : ∃ t ∈ T, 0 < parity x * (a t * value (w t) x) := by
    have p := h x
    rw [eval,mul_sum] at p
    by_contra v
    exact p.not_ge (sum_nonpos (fun t m => le_of_not_gt fun q => v ⟨t,m,q⟩))
  choose f mf hf using g
  have inj : Function.Injective f := by
    intro x y e
    have q := hf x
    rw [e] at q
    exact unique_good (fun u => no ⟨f y,mf y,u⟩) q (hf y)
  have le := card_le_card_of_injOn f (s := univ) (t := T)
    (fun x _ => mf x) inj.injOn
  simp [Point] at le
  omega

theorem strict.two {w : α → Words 2} (h : strict T w a) : 3 ≤ T.card := by
  by_contra e
  obtain ⟨t,m,u⟩ := h.unit_of_three (by omega)
  have q : (active T w 0).card < T.card :=
    card_lt_card ⟨filter_subset _ _,fun f => (mem_filter.mp (f m)).2 (u 0)⟩
  have := (h.rise.step 0).one
  omega

theorem strict.shape {w : α → Words 2} (h : strict T w a) (l : T.card ≤ 3)
    {t : α} (m : t ∈ T) (n : ¬unit (w t)) : dense (w t) := by
  classical
  obtain ⟨x,mx,r⟩ := h.unit_of_three l
  intro i
  have k := (h.rise.step i).one
  have eq : active T w i = T.erase x := by
    apply eq_of_subset_of_card_le
    · intro v mv
      obtain ⟨mv,d⟩ := mem_filter.mp mv
      exact mem_erase.mpr ⟨by rintro rfl; exact d (r i),mv⟩
    have := card_erase_add_one mx
    omega
  have v : t ∈ active T w i := by
    rw [eq]
    exact mem_erase.mpr ⟨by rintro rfl; exact n r,m⟩
  exact (mem_filter.mp v).2

theorem rising.three {w : α → Words 3} (h : rising T w a) : 4 ≤ T.card := by
  by_contra e
  obtain ⟨t,mt,low⟩ := (h.step 0).unit_of_three ((card_filter_le _ _).trans (by omega))
  have v : w t (Fin.succAbove (0 : Fin 3) 0) = 1 := low 0
  have l := (h.step (Fin.succAbove (0 : Fin 3) 0)).two
  have q : (active T w (Fin.succAbove (0 : Fin 3) 0)).card < T.card :=
    card_lt_card ⟨filter_subset _ _,fun f => (mem_filter.mp (f (mem_filter.mp mt).1)).2 v⟩
  omega

theorem rising.singleton {w : α → Words 3} (h : rising T w a) (l : T.card ≤ 4)
    {t : α} (mt : t ∈ T) {i : Fin 3} (x : w t i = 1) :
    ∃ r ∈ T, w r i ≠ 1 ∧ ∀ j, j ≠ i → w r j = 1 := by
  have q : (active T w i).card < T.card :=
    card_lt_card ⟨filter_subset _ _,fun f => (mem_filter.mp (f mt)).2 x⟩
  obtain ⟨r,m,u⟩ := (h.step i).unit_of_three (by omega)
  refine ⟨r,(mem_filter.mp m).1,(mem_filter.mp m).2,fun j ne => ?_⟩
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
  exact u k

theorem rising.full {w : α → Words 3} (h : rising T w a) (l : T.card ≤ 4)
    {t : α} (mt : t ∈ T) : dense (w t) := by
  classical
  intro i x
  obtain ⟨r,mr,rn,p⟩ := h.singleton l mt x
  obtain ⟨j,ne⟩ := exists_ne i
  obtain ⟨s,ms,_,q⟩ := h.singleton l mr (p j ne)
  have diff : r ≠ s := by rintro rfl; exact rn (q i ne.symm)
  obtain ⟨k,_,v⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert i {j} : Finset (Fin 3)).card < univ.card from
      (card_insert_le _ _).trans_lt (by simp))
  obtain ⟨ki,kj⟩ : k ≠ i ∧ k ≠ j := by simpa using v
  have sub : active T w k ⊆ (T.erase r).erase s := by
    intro u m
    obtain ⟨n,d⟩ := mem_filter.mp m
    exact mem_erase.mpr ⟨by rintro rfl; exact d (q k kj),
      mem_erase.mpr ⟨by rintro rfl; exact d (p k ki),n⟩⟩
  have := (h.step k).two.trans (card_le_card sub)
  have := card_erase_add_one mr
  have := card_erase_add_one (mem_erase.mpr ⟨diff.symm,ms⟩ : s ∈ T.erase r)
  omega

end SignedFaces.Cube
