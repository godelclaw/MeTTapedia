import ThreeSigns

/-!
# Nonnegative full scores in small three-site decompositions
-/

namespace SignedFaces.Cube

open Finset Incidence Five

theorem neutral_score {n} (b : Words (n+1) → ℚ) (z : Words (n+1)) (i : Fin (n+1)) :
    weight b i 1 z * parityOf (eraseSite i z) = score b z := by
  rw [score,Fin.prod_univ_succAbove _ i,weight,show Incidence.slope 1 = 0 by norm_num [Incidence.slope],sub_zero,mul_assoc]
  rfl

theorem same_away {n} {z y : Words (n+1)} {i : Fin (n+1)}
    (e : eraseSite i y = eraseSite i z) (j : Fin (n+1)) (v : j ≠ i) : y j = z j := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq v
  exact congrFun e k

theorem lose_negative {α : Type*} [DecidableEq α] {T : Finset α} {n} {w : α → Words n}
    {b : α → ℚ} (e : Exact T w b 0) {z : α} (m : z ∈ T) (f : dense (w z))
    (d : b z * parityOf (w z) < 0) : strict (T.erase z) w b := by
  intro x
  have t := val_score f x (-b z) (by linarith)
  have p := e x
  rw [eval] at p
  rw [eval,sum_erase_eq_sub m,p,add_zero,mul_sub,parity_sq]
  linarith

variable {T : Line} {b : Y → ℚ} {c : ℚ} {z : Y} {i : K} (h : Tiny T b c)
include h

theorem Tiny.short_rule (hz : z ∈ T) (f : dense z) (d : score b z < 0) (e : Short T i) :
    (∃ p ∈ T, Pillar i p) ∧ (∃ r ∈ T, Near z i r) := by
  let B := keep T i 1
  let w := eraseSite i
  let a := weight b i 1
  have fz : dense (w z) := fun _ => f _
  have g : z ∈ B := mem_filter.mpr ⟨hz,f i⟩
  have E : Exact B w a 0 := by
    simpa only [show Incidence.slope 1 = 0 by norm_num [Incidence.slope],neg_zero,zero_mul] using contract h.expr i 1
  have r : a z * parityOf (w z) < 0 := (neutral_score b z i).trans_lt d
  have v := lose_negative E g fz r
  have l : (B.erase z).card ≤ 3 := by
    have := card_erase_add_one g
    change B.card ≤ 4 at e
    omega
  obtain ⟨p,hp,u⟩ := v.unit_of_three l
  have pm := (mem_erase.mp hp).2
  obtain ⟨pt,pn⟩ := mem_filter.mp pm
  refine ⟨⟨p,pt,pn,(blank_away i p).mp u⟩,?_⟩
  by_contra no
  have one (y : Y) (m : y ∈ B) (eq : w y = w z) : y = z := by
    have fy : dense y := fun j => by
      by_cases q : j = i
      · rw [q]; exact (mem_filter.mp m).2
      rw [same_away eq j q]
      exact f j
    have t : y i = z i := by
      by_contra n
      exact no ⟨y,(mem_filter.mp m).1,n,fy,same_away eq⟩
    exact funext fun j => if e : j = i then by rw [e,t] else same_away eq j e
  have small : (B.filter fun s => dense (w s)).card < 2^2 := by
    change B.card ≤ 4 at e
    exact lt_of_lt_of_le (card_lt_card ⟨filter_subset _ _,fun h =>
      (mem_filter.mp (h pm)).2 0 (u 0)⟩) e
  have shape (y : Y) (m : y ∈ B) : dense (w y) ∨ unit (w y) := by
    by_cases q : y = z
    · exact .inl (q.symm ▸ fz)
    exact or_iff_not_imp_right.mpr (v.shape l (mem_erase.mpr ⟨q,m⟩))
  have p := pure_score E shape small one g fz (left_ne_zero_of_mul r.ne)
  linarith

theorem Tiny.nonneg (hz : z ∈ T) (f : dense z) : 0 ≤ score b z := by
  by_contra! d
  by_cases k : ∀ i, ¬Short T i
  · have l : (T.filter fun s => dense (id s)).card < 2^3 :=
      (card_filter_le _ _).trans_lt (h.size.trans_lt (by decide))
    have v := pure_score (IdentityAt.exact h.expr) (h.all_long k) l
      (fun _ _ q => q) hz f (left_ne_zero_of_mul d.ne)
    change score b z * 2^3 = 2 at v
    linarith
  push Not at k
  obtain ⟨j,t⟩ := k
  obtain ⟨p,mp,hp⟩ := (h.short_rule hz f d t).1
  have all (i : K) : Short T i := if e : i = j then by rw [e]; exact t else h.propagate mp hp e
  choose p mp hp using fun i => (h.short_rule hz f d (all i)).1
  choose r mr hr using fun i => (h.short_rule hz f d (all i)).2
  have pi : Function.Injective p := by
    intro i j e
    by_contra n
    exact (hp i).1 (by rw [e]; exact (hp j).2 _ n)
  have ri : Function.Injective r := by
    intro i j e
    by_contra n
    exact (hr i).1 (by rw [e]; exact (hr j).2.2 _ n)
  have pd (i : K) : ¬dense (p i) := by
    obtain ⟨j,e⟩ := exists_ne i
    exact fun q => q j ((hp i).2 j e)
  have dis : Disjoint (univ.image p) (univ.image r) := by
    apply disjoint_left.mpr
    intro y m n
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨j,_,e⟩ := mem_image.mp n
    exact pd i (e ▸ (hr j).2.1)
  have sub : univ.image p ∪ univ.image r ⊆ T.erase z := by
    intro y m
    rcases mem_union.mp m with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_erase.mpr ⟨fun e => pd i (e.symm ▸ f),mp i⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨fun e => (hr i).1 (congrFun e i),mr i⟩
  have l := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ pi,card_image_of_injective _ ri] at l
  simp only [card_univ,K,Fintype.card_fin] at l
  have := card_erase_add_one hz
  have := h.size
  omega

end SignedFaces.Cube
