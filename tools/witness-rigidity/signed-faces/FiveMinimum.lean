import Incidence
import Mathlib.Tactic.Linarith

/-!
# The five-site minimum without enumeration

Two-site equality forces the two neutral symbols to coincide. This
already excludes eight words in dimension four by iterated deletion.
-/

namespace SignedFaces.Six

open Finset Incidence

def Bound (n m : ℕ) := ∀ (c : ℚ) (S : Finset (Words n)), allowed c → Span S c → m ≤ S.card

theorem single : Bound 1 2 := by
  intro c S hc hs
  obtain ⟨a,h⟩ := hs
  have eval (t : ℚ) := h fun _ => t
  by_contra e
  rcases show S.card = 0 ∨ S.card = 1 by omega with q|q
  · have f := eval 1
    rw [card_eq_zero.mp q,sum_empty,Fin.prod_univ_one] at f
    exact hc.2.1 (by linarith)
  obtain ⟨z,rfl⟩ := card_eq_one.mp q
  have f := eval 0
  have g := eval 1
  simp only [sum_singleton,face,Fin.prod_univ_one] at f g
  generalize z 0 = v at f g
  obtain ⟨_,l,r,_⟩ := hc
  fin_cases v <;> norm_num [Incidence.slope] at f g <;> first | linarith | exact l (by linarith) | exact r (by linarith)

variable {n m : ℕ} {S : Finset (Words (n+1))} {c : ℚ}

theorem lengths (S : Finset (Words (n+1))) (i : Fin (n+1)) :
    (keep S i 0).card + (keep S i 1).card + (keep S i 2).card = 2 * S.card := by
  have aux (u : Letter) :
      (keep S i u).card = ∑ z ∈ S, if z i ≠ u then 1 else 0 := by
    simp only [keep, sum_boole, Nat.cast_id]
  rw [aux, aux, aux, ← sum_add_distrib, ← sum_add_distrib, Nat.mul_comm]
  apply sum_const_nat
  intro w _
  generalize w i = t
  fin_cases t <;> decide

theorem Bound.kept (h : Bound n m) (hc : allowed c) (hs : Span S c)
    (i : Fin (n+1)) (u : Letter) : m ≤ (keep S i u).card :=
  (h _ _ (shift hc u) (contraction hs i u)).trans card_image_le

theorem Bound.next (h : Bound n m) : Bound (n+1) ((3*m+1)/2) := by
  intro c S hc hs
  have l := lengths S 0
  have a := h.kept hc hs 0 0
  have b := h.kept hc hs 0 1
  have d := h.kept hc hs 0 2
  omega

theorem two : Bound 2 3 := single.next
theorem three : Bound 3 5 := two.next

theorem balanced {R : Finset (Words 2)} (hc : allowed c) (hs : Span R c)
    (e : R.card = 3) (i : Fin 2) (u : Letter) :
    (R.filter fun z => z i = u).card = 1 := by
  have l := lengths R i
  have a := single.kept hc hs i 0
  have b := single.kept hc hs i 1
  have d := single.kept hc hs i 2
  have q : (R.filter fun z => z i = u).card + (keep R i u).card = R.card :=
    card_filter_add_card_filter_not (s := R) fun z => z i = u
  have : (keep R i u).card = 2 := by
    fin_cases u
    · change (keep R i 0).card = 2
      omega
    · change (keep R i 1).card = 2
      omega
    · change (keep R i 2).card = 2
      omega
  omega

theorem slopes_pair : ∀ u v : Letter, u ≠ 1 → v ≠ 1 → u ≠ v →
    (Incidence.slope u = 1 ∨ Incidence.slope u = -1) ∧ Incidence.slope v = -Incidence.slope u := by
  intro u v
  fin_cases u <;> fin_cases v <;> norm_num [Incidence.slope]

theorem two_shape {R : Finset (Words 2)} (hc : allowed c) (hs : Span R c)
    (e : R.card = 3) : ∀ z ∈ R, z 0 = 1 ↔ z 1 = 1 := by
  have bij (i : Fin 2) (u : Letter) : ∃ w ∈ R, ∀ z ∈ R, z i = u ↔ z = w := by
    obtain ⟨w,hw⟩ := card_eq_one.mp (balanced hc hs e i u)
    have m : w ∈ R ∧ w i = u := mem_filter.mp (by rw [hw]; simp : w ∈ R.filter fun z => z i = u)
    refine ⟨w,m.1,fun z hz => ?_⟩
    exact ⟨fun h => mem_singleton.mp (hw ▸ (mem_filter.mpr ⟨hz,h⟩ :
      z ∈ R.filter fun z => z i = u)),by rintro rfl; exact m.2⟩
  obtain ⟨x,hx,p⟩ := bij 0 1
  obtain ⟨y,hy,q⟩ := bij 1 1
  have eq : x = y := by
    by_contra ne
    obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x,y} : Finset (Words 2)).card < R.card by rw [card_pair ne,e]; decide)
    have zx : z ≠ x := fun f => nz (by simp [f])
    have zy : z ≠ y := fun f => nz (by simp [f])
    have diff (i : Fin 2) (w : Words 2) (hw : w ∈ R) (n : z ≠ w) : w i ≠ z i := by
      obtain ⟨v,_,r⟩ := bij i (z i)
      intro d
      exact n (((r z hz).mp rfl).trans ((r w hw).mp d).symm)
    have set : R = {x,y,z} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
      simp [ne,zx.symm,zy.symm,e]
    obtain ⟨s,r⟩ := slopes_pair _ _ ((q x hx).not.mpr ne) ((q z hz).not.mpr zy) (diff 1 x hx zx)
    obtain ⟨t,v⟩ := slopes_pair _ _ ((p y hy).not.mpr (Ne.symm ne)) ((p z hz).not.mpr zx) (diff 0 y hy zy)
    obtain ⟨a,ha⟩ := hs
    have eval (u w : ℚ) := ha fun j => if j = 0 then u else w
    have f := eval 1 1
    have g := eval 1 (-1)
    have k := eval (-1) 1
    have l := eval (-1) (-1)
    simp only [set, sum_insert (show x ∉ ({y,z} : Finset (Words 2)) by simp [ne,zx.symm]),
      sum_insert (show y ∉ ({z} : Finset (Words 2)) by simp [zy.symm]), sum_singleton,
      face, Fin.prod_univ_two,(p x hx).mpr rfl,(q y hy).mpr rfl,r,v,
      show Incidence.slope 1 = 0 by norm_num [Incidence.slope]] at f g k l
    obtain ⟨d,_,_,b⟩ := hc
    rcases s with s|s <;> rcases t with t|t <;> norm_num [s,t] at f g k l
    · exact b (by linarith)
    · exact d (by linarith)
    · exact d (by linarith)
    · exact b (by linarith)
  intro z hz
  exact (p z hz).trans (by rw [eq]; exact (q z hz).symm)

/-- Neutrality is independent of the chosen site on every minimum word. -/
def Uniform (n m : ℕ) := ∀ (c : ℚ) (S : Finset (Words n)), allowed c → Span S c →
  S.card = m → ∀ z ∈ S, ∀ j k, z j = 1 ↔ z k = 1

theorem two_uniform : Uniform 2 3 := by
  intro c R hc hs e z hz i j
  have t := two_shape hc hs e z hz
  fin_cases i <;> fin_cases j <;> first | exact Iff.rfl | exact t | exact t.symm

theorem covered (lo : Bound n m) (small : 2 * S.card ≤ 3*m + 1)
    (hc : allowed c) (hs : Span S c) (i : Fin (n+1)) (v : Letter) :
    ∃ u, v ≠ u ∧ (drop S i u).card = m := by
  have mk (u : Letter) (w : v ≠ u) (e : (keep S i u).card = m) :
      ∃ u, v ≠ u ∧ (drop S i u).card = m :=
    ⟨u,w,le_antisymm (card_image_le.trans e.le) (lo _ _ (shift hc u) (contraction hs i u))⟩
  have l := lengths S i
  have a := lo.kept hc hs i 0
  have b := lo.kept hc hs i 1
  have d := lo.kept hc hs i 2
  fin_cases v
  · rcases show (keep S i 1).card = m ∨ (keep S i 2).card = m by omega with p|p
    · exact mk 1 (by decide) p
    exact mk 2 (by decide) p
  · rcases show (keep S i 0).card = m ∨ (keep S i 2).card = m by omega with p|p
    · exact mk 0 (by decide) p
    exact mk 2 (by decide) p
  · rcases show (keep S i 0).card = m ∨ (keep S i 1).card = m by omega with p|p
    · exact mk 0 (by decide) p
    exact mk 1 (by decide) p

theorem Uniform.next (h : Uniform n m) (lo : Bound n m) (many : 2 ≤ n) :
    Uniform (n+1) ((3*m+1)/2) := by
  intro c R hc hs e z hz i j
  obtain ⟨k,_,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Fin (n+1))).card < univ.card from
      (card_insert_le _ _).trans_lt (by simp; omega))
  obtain ⟨x,hx⟩ := Fin.exists_succAbove_eq (show i ≠ k by rintro rfl; simp at ne)
  obtain ⟨y,hy⟩ := Fin.exists_succAbove_eq (show j ≠ k by rintro rfl; simp at ne)
  obtain ⟨u,v,t⟩ := covered lo (by omega) hc hs k (z k)
  have f : eraseSite k z ∈ drop R k u := mem_image_of_mem _ (mem_filter.mpr ⟨hz,v⟩)
  have q := h _ _ (shift hc u) (contraction hs k u) t _ f x y
  simpa only [eraseSite,Function.comp_apply,hx,hy] using q

theorem three_uniform : Uniform 3 5 := two_uniform.next two (by decide)
theorem four_uniform : Uniform 4 8 := three_uniform.next three (by decide)

/-- If every neutral word is constant, at most one word can be neutral
at a fixed site. The two sign deletions then require 2m−1 words. -/
theorem improved (lo : Bound n m) (hc : allowed c) (hs : Span S c)
    (uniform : ∀ z ∈ S, ∀ j k, z j = 1 ↔ z k = 1) : 2*m ≤ S.card+1 := by
  have one : (S.filter fun z => z 0 = 1).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨mx,zx⟩ := mem_filter.mp hx
    obtain ⟨my,zy⟩ := mem_filter.mp hy
    exact funext fun i => ((uniform x mx 0 i).mp zx).trans ((uniform y my 0 i).mp zy).symm
  have e : (S.filter fun z => z 0 = 1).card + (keep S 0 1).card = S.card :=
    card_filter_add_card_filter_not (s := S) fun z => z 0 = 1
  have l := lengths S 0
  have a := lo.kept hc hs 0 0
  have b := lo.kept hc hs 0 2
  omega

theorem four : Bound 4 9 := by
  intro c R hc hs
  have f : 8 ≤ R.card := three.next c R hc hs
  by_contra e
  have := improved three hc hs (four_uniform _ _ hc hs (by omega))
  omega

theorem five : Bound 5 14 := four.next

#print axioms five

end SignedFaces.Six
