import FourAnswers

/-!
# Counting the available pairs
-/

namespace SignedFaces.Cube

open Finset Incidence Five

abbrev Thin (S : Row) := ∀ z ∈ lower S, wt z ≤ 2

variable {S : Row} {a : Z → ℚ} {c : ℚ} {i j : I} {x y z : Z} {A : Sites}

theorem free_iff (S : Row) (A : Sites) :
    Free S A ↔ ∀ z ∈ lower S, ¬Aᶜ ⊆ supp z := by
  constructor
  · intro f z m sub
    obtain ⟨i,p,q⟩ := f z m
    exact (mem_supp z i).mp (sub (mem_compl.mpr p)) q
  intro g z m
  obtain ⟨i,p,q⟩ := not_subset.mp (g _ m)
  exact ⟨i,mem_compl.mp p,by simpa using q⟩

theorem free_one (d : Thin S) (i : I) : Free S {i} := by
  rw [free_iff]
  intro z hz r
  have l := (card_le_card r).trans (d _ hz)
  rw [card_compl,card_singleton] at l
  exact (by decide : ¬ Fintype.card I - 1 ≤ 2) l

theorem blocked (d : Thin S) (n : i ≠ j) (v : ¬Free S {i,j}) :
    ∃ z ∈ lower S, supp z = ({i,j} : Sites)ᶜ := by
  rw [free_iff] at v
  push Not at v
  obtain ⟨z,m,w⟩ := v
  refine ⟨z,m,(eq_of_subset_of_card_le w ?_).symm⟩
  rw [card_compl,card_insert_of_notMem (by simpa using n),card_singleton]
  exact d _ m

theorem one_free (d : Thin S) (l : (lower S).card ≤ 5) : ∃ i j, i ≠ j ∧ Free S {i,j} := by
  let T := (lower S).image fun z => (supp z)ᶜ
  have p := card_image_le (s := lower S) (f := fun z => (supp z)ᶜ)
  obtain ⟨A,m,v⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (powersetCard 2 (univ : Sites)).card from
      (p.trans l).trans_lt (by rw [card_powersetCard]; decide))
  obtain ⟨i,j,n,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp m).2
  refine ⟨i,j,n,?_⟩
  by_contra q
  obtain ⟨z,hz,e⟩ := blocked d n q
  exact v (mem_image.mpr ⟨z,hz,by simp [e]⟩)

theorem free_through (d : Thin S) (l : ∀ i, (keep (lower S) i 1).card ≤ 1) (i : I) :
    ∃ j, i ≠ j ∧ Free S {i,j} := by
  obtain ⟨j,n⟩ := exists_ne i
  obtain ⟨k,r,t⟩ := third i j (by decide)
  by_cases f : Free S {i,j}
  · exact ⟨j,n.symm,f⟩
  refine ⟨k,r.symm,?_⟩
  by_contra p
  obtain ⟨x,mx,sx⟩ := blocked d n.symm f
  obtain ⟨y,my,sy⟩ := blocked d r.symm p
  obtain ⟨b,_,e⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j,k} : Sites).card < (univ : Sites).card from
       (card_insert_le _ _).trans_lt (by rw [card_insert_of_notMem (by simpa using t.symm),card_singleton]; decide))
  obtain ⟨bi,bj,bk⟩ : b ≠ i ∧ b ≠ j ∧ b ≠ k := by simpa using e
  have h := card_le_one.mp (l b) x (mem_filter.mpr ⟨mx,(mem_supp x b).mp
    (by simp [sx,bi,bj])⟩) y (mem_filter.mpr ⟨my,(mem_supp y b).mp (by simp [sy,bi,bk])⟩)
  have w : k ∈ supp x := by simp [sx,r,t]
  rw [h,sy] at w
  simp at w

theorem active_count (S : Row) (i : I) :
    (top S).card + (keep (lower S) i 1).card = (keep S i 1).card := by
  have e : top S = (keep S i 1).filter dense := by
    ext z
    rw [top,keep,mem_filter,mem_filter,mem_filter]
    exact ⟨fun ⟨m,f⟩ => ⟨⟨m,f i⟩,f⟩,fun ⟨m,f⟩ => ⟨m.1,f⟩⟩
  have r : keep (lower S) i 1 = (keep S i 1).filter fun z => ¬dense z := by
    ext z
    simp [keep,lower,and_right_comm]
  rw [e,r]
  exact card_filter_add_card_filter_not dense

theorem mass (T : Row) : ∑ i, (keep T i 1).card = ∑ z ∈ T, wt z := by
  let f (z : Z) (i : I) := if z i ≠ 1 then 1 else 0
  have e : ∑ i, ∑ z ∈ T, f z i = ∑ z ∈ T, ∑ i, f z i := sum_comm
  simpa only [f, sum_boole, Nat.cast_id, keep, wt] using e

theorem no_constant_pair (T : Row) (f : ∀ t ∈ T, ∀ i, t i = 1) : T.card ≤ 1 :=
  card_le_one.mpr fun x mx y my => funext fun i => (f x mx i).trans (f y my i).symm

variable (h : Nine S a c)
include h

theorem Nine.not_three (d : Thin S) (l : (top S).card = 3) : False := by
  have hit (x y z : Z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (e : top S = {x,y,z}) : score a x * 2 = 1 ∨ score a y * 2 = 1 := by
    have m : x ∈ top S := by simp [e]
    obtain ⟨i,t⟩ := Function.ne_iff.mp xy
    have q := h.marginal (free_one d i) (by
      intro q; have := congrArg Finset.card q; simp [I] at this) (mem_filter.mp m).2
    have p := h.total
    rw [cell,e,filter_insert,filter_insert,filter_singleton] at q
    rw [e,sum_insert (by simp [xy,xz]),sum_insert (by simp [yz]),sum_singleton] at p
    by_cases v : z i = x i
    · right
      simp [v,t.symm,xz] at q
      linarith
    exact .inl (by simpa [v,t.symm] using q)
  obtain ⟨x,y,z,xy,xz,yz,e⟩ := card_eq_three.mp l
  have r := hit x y z xy xz yz e
  have u := hit x z y xz xy yz.symm (e.trans (by ext; simp; tauto))
  have v := hit y z x yz xy.symm xz.symm (e.trans (by ext; simp; tauto))
  have p := h.total
  rw [e,sum_insert (by simp [xy,xz]),sum_insert (by simp [yz]),sum_singleton] at p
  have x' := h.score_ne (z := x) (by simp [e])
  have y' := h.score_ne (z := y) (by simp [e])
  have z' := h.score_ne (z := z) (by simp [e])
  rcases r with r|r <;> rcases u with u|u <;> rcases v with v|v <;> first
    | exact x' (by linarith)
    | exact y' (by linarith)
    | exact z' (by linarith)

end SignedFaces.Cube
