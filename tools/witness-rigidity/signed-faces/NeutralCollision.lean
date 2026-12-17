import FullSigns

/-!
# Rigidity at a column with three occurrences of each letter

If a neutral row collides with a signed row after deleting the column,
replace it by the average of its signed versions. Minimality forbids
any loss of support. The resulting signed majority is incompatible
with the number of neutral letters left at that column.
-/

namespace SignedFaces.Cube

open Finset Incidence Five

abbrev EvenAt (S : Row) (i : I) := ∀ u, (hits S i u).card = 3

variable {S : Row} {a : Z → ℚ} {c : ℚ} {z y : Z} {i : I} {u : Letter}

theorem expand_one (h : IdentityAt S a c) (hz : z ∈ S) (hy : y ∈ S) (ne : y ≠ z)
    (x : Z) (eq : ∀ X, face x X + face y X = 2 * face z X) :
    Span (insert x (S.erase z)) c := by
  let T := insert x (S.erase z)
  let f (t : Z) := if t = x then a z / 2 else 0
  let g (t : Z) := if t = y then a z / 2 else 0
  let b (t : Z) := if t ∈ S.erase z then a t else 0
  refine ⟨fun t => b t + f t + g t,fun X => ?_⟩
  have B : ∑ t ∈ T, b t * face t X = ∑ t ∈ S.erase z, a t * face t X := by
    refine (sum_subset (subset_insert x (S.erase z)) (f := fun t => b t * face t X) ?_).symm.trans ?_
    · intro t _ n
      simp only [b,ite_eq_right n,zero_mul]
    exact sum_congr rfl fun t m => by simp only [b,ite_eq_left m]
  have F : ∑ t ∈ T, f t * face t X = a z / 2 * face x X := by
    simp [f,ite_mul,T]
  have G : ∑ t ∈ T, g t * face t X = a z / 2 * face y X := by
    have my : y ∈ T := mem_insert_of_mem (mem_erase.mpr ⟨ne,hy⟩)
    simp [g,ite_mul,my]
  simp_rw [add_mul,sum_add_distrib]
  rw [B,F,G,sum_erase_eq_sub hz,h X]
  linarith only [congrArg (fun r : ℚ => a z * r) (eq X)]

theorem flip_word (e : eraseSite i y = eraseSite i z) (v : z i = 1) (d : y i ≠ 1) :
    ∃ x : Z, x i ≠ 1 ∧ ∀ X, face x X + face y X = 2 * face z X := by
  let x : Z := Function.update y i (Six.opp (y i))
  have p := Six.opp_spec _ d
  have xi : x i = Six.opp (y i) := Function.update_self ..
  have ex : eraseSite i x = eraseSite i y := by
    funext j
    exact Function.update_of_ne (i.succAbove_ne j) _ _
  refine ⟨x,xi ▸ p.1,fun X => ?_⟩
  have fact (t : Z) : face t X =
      (1 + Incidence.slope (t i) * X i) * face (eraseSite i t) (X ∘ i.succAbove) := by
    rw [face,Fin.prod_univ_succAbove _ i]
    rfl
  rw [fact x,fact y,fact z,ex,e,v,xi,two_signs _ d _ p.1 p.2.1,
    show Incidence.slope 1 = 0 by norm_num [Incidence.slope]]
  ring

variable (h : Nine S a c)
include h

theorem Nine.unique (e : EvenAt S i) (hz : z ∈ S) (v : z i = 1) (hy : y ∈ S)
    (eq : eraseSite i y = eraseSite i z) : y = z := by
  by_contra n
  have d : y i ≠ 1 := fun r => n (funext fun j => if q : j = i then by rw [q,r,v]
    else same_away eq j q)
  obtain ⟨x,nx,fx⟩ := flip_word eq v d
  let T := insert x (S.erase z)
  obtain ⟨b,eb⟩ := expand_one h.expr hz hy n x fx
  have size := h.size
  have low : 9 ≤ T.card := Six.four c T h.legal ⟨b,eb⟩
  have le : T.card ≤ (S.erase z).card + 1 := card_insert_le _ _
  have sub := card_erase_add_one hz
  have g : Nine T b c := ⟨by omega,h.legal,eb⟩
  have fresh : x ∉ S.erase z := by
    intro m
    unfold T at low
    rw [insert_eq_of_mem m] at low
    omega
  have tight : Tight T i (x i) := by
    rw [g.tight]
    have w : hits T i (x i) = insert x (hits S i (x i)) := by
      ext t
      simp only [hits,T,mem_filter,mem_insert,mem_erase]
      by_cases q : t = z
      · subst t
        have q : z ≠ x := fun f => nx (f ▸ v)
        simp [q,v,Ne.symm nx]
      by_cases r : t = x
      · subst t; simp
      simp [q,r]
    rw [w,card_insert_of_notMem,e]
    intro m
    exact fresh (mem_erase.mpr ⟨fun f => nx (f.symm ▸ v),(mem_filter.mp m).1⟩)
  have f := (g.eight tight nx).1
  have sub' : top T ⊆ insert x (keep S i 1) := by
    intro t m
    obtain ⟨p,q⟩ := mem_filter.mp m
    rcases mem_insert.mp p with r|r
    · exact mem_insert.mpr (.inl r)
    exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_erase.mp r).2,q i⟩)
  have := (card_le_card sub').trans (card_insert_le _ _)
  have := split_length S i 1
  have := e 1
  omega

end SignedFaces.Cube
