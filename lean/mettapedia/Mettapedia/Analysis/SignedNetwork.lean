import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Integer elimination for signed networks

An edge of weight w contributes w times the squared distance between
two vectors. A positive total conductance at a vertex allows its star
to be replaced by a mesh on its neighbors. Flooring each new weight
gives a lower bound for every configuration, even for signed weights.

The checker consumes a list of vertices to eliminate. There are no
side conditions about ordering, duplicate edges, or the choice of
pivots. It is faster to supply edges sorted by first endpoint.
-/

set_option autoImplicit false
open scoped InnerProductSpace
namespace Mettapedia.Analysis.SignedNetwork

/-- A signed conductance times a squared distance. -/
structure Edge where
  a : Nat
  b : Nat
  w : Int

abbrev Spoke := Nat × Int

def credit (j : Nat) (w : Int) : List Spoke → List Spoke
  | [] => [(j,w)]
  | (k,r)::l => if j == k then (k,w+r)::l else
    if j < k then (j,w)::(k,r)::l else (k,r)::credit j w l

def partition (i : Nat) : List Edge → List Spoke × List Edge
  | [] => ([],[])
  | e::G => if i == e.a then
      let (l,H) := partition i G
      (credit e.b e.w l,H)
    else ([],e::G)

def combine : Nat → List Edge → List Edge → List Edge
  | _, [], y => y
  | _, x, [] => x
  | 0, x, y => x ++ y
  | n+1, x::xs, y::ys =>
    if x.a ≤ y.a then x :: combine n xs (y::ys)
    else y :: combine n (x::xs) ys

def join (G H : List Edge) := combine (G.length + H.length) G H

def charge (l : List Spoke) := (l.map Prod.snd).sum

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x::xs => xs.map (fun y => (x,y)) ++ pairs xs

def mesh (l : List Spoke) (D : Int) :=
  (pairs l).map (fun (x,y) => Edge.mk x.1 y.1 ((x.2*y.2)/D))

def test : List Nat → List Edge → Bool
  | [], G => G.all (fun e => decide (0 ≤ e.w))
  | i::s, G =>
    let (l,H) := partition i G
    let D := charge l
    decide (0 < D) && test s (join (mesh l D) H)

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def energy (x : ℕ → E) (G : List Edge) :=
  (G.map fun e => (e.w : ℝ) * ‖x e.a - x e.b‖^2).sum

noncomputable def starCost (x : ℕ → E) (c : E) (l : List Spoke) :=
  (l.map fun r => (r.2 : ℝ) * ‖x r.1 - c‖^2).sum

noncomputable def moment (x : ℕ → E) (c : E) (l : List Spoke) :=
  (l.map fun r => (r.2 : ℝ) • (x r.1 - c)).sum

noncomputable def pairCost (x : ℕ → E) (t : Spoke × Spoke) :=
  (t.1.2 : ℝ) * (t.2.2 : ℝ) * ‖x t.1.1 - x t.2.1‖^2

lemma cross (x : ℕ → E) (c : E) (r : Spoke) (l : List Spoke) :
    ((l.map fun s => (r,s)).map (pairCost x)).sum =
      (r.2 : ℝ) * (charge l * ‖x r.1 - c‖^2 + starCost x c l -
        2 * ⟪x r.1 - c, moment x c l⟫_ℝ) := by
  induction l with
  | nil => simp [starCost, moment, charge]
  | cons s l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih]
    have he : ‖x r.1 - x s.1‖^2 =
        ‖x r.1 - c‖^2 - 2*⟪x r.1 - c, x s.1 - c⟫_ℝ + ‖x s.1 - c‖^2 := by
      rw [← norm_sub_sq_real,sub_sub_sub_cancel_right]
    simp only [pairCost, moment, starCost,charge,List.map_cons,List.sum_cons,
      Int.cast_add,inner_add_right,real_inner_smul_right,he]
    ring

/-- A signed version of the pairwise variance identity. -/
theorem pairs_eq (x : ℕ → E) (c : E) (l : List Spoke) :
    ((pairs l).map (pairCost x)).sum = (charge l : ℝ) * starCost x c l - ‖moment x c l‖^2 := by
  induction l with
  | nil => simp [pairs,charge,moment,starCost]
  | cons r l ih =>
    rw [pairs,List.map_append,List.sum_append,ih,cross x c]
    simp only [starCost,moment,charge,List.map_cons,List.sum_cons,Int.cast_add]
    rw [norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring

theorem mesh_le (x : ℕ → E) (c : E) (l : List Spoke) (h : 0 < charge l) :
    energy x (mesh l (charge l)) ≤ starCost x c l := by
  let D := charge l
  have hd : 0 < (D : ℝ) := by exact_mod_cast h
  have hr (m : List (Spoke × Spoke)) :
      energy x (m.map (fun (u,v) => Edge.mk u.1 v.1 ((u.2*v.2)/D))) * (D : ℝ) ≤
        (m.map (pairCost x)).sum := by
    induction m with
    | nil => simp [energy]
    | cons t m ih =>
      obtain ⟨u,v⟩ := t
      have hh : (((u.2*v.2)/D : ℤ) : ℝ)*D ≤ (u.2:ℝ)*v.2 := by
        exact_mod_cast Int.ediv_mul_le (u.2*v.2) h.ne'
      simp only [energy,List.map_cons,List.sum_cons,pairCost,add_mul] at ih ⊢
      rw [mul_right_comm _ (‖x u.1 - x v.1‖^2)]
      exact add_le_add (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) ih
  apply le_of_mul_le_mul_right _ hd
  refine (hr (pairs l)).trans ?_
  rw [pairs_eq x c,mul_comm (starCost x c l)]
  exact sub_le_self _ (sq_nonneg _)

omit [InnerProductSpace ℝ E] in
lemma energy_cons (x : ℕ → E) (e : Edge) (G : List Edge) :
    energy x (e::G) = (e.w : ℝ) * ‖x e.a - x e.b‖^2 + energy x G := by
  simp [energy]

omit [InnerProductSpace ℝ E] in
private lemma combine_cost (x : ℕ → E) (n : ℕ) (G H : List Edge) :
    energy x (combine n G H) = energy x G + energy x H := by
  induction n generalizing G H with
  | zero =>
    cases G <;> cases H <;> simp [combine,energy,add_assoc]
  | succ n ih =>
    cases G with
    | nil => simp [combine,energy]
    | cons e G =>
      cases H with
      | nil => simp [combine,energy]
      | cons f H =>
        rw [combine]
        split <;> rw [energy_cons,ih] <;> simp only [energy_cons] <;> ring

omit [InnerProductSpace ℝ E] in
lemma join_cost (x : ℕ → E) (G H : List Edge) :
    energy x (join G H) = energy x G + energy x H := combine_cost x _ _ _

omit [InnerProductSpace ℝ E] in
private lemma credit_cost (x : ℕ → E) (c : E) (j : ℕ) (w : ℤ) (l : List Spoke) :
    starCost x c (credit j w l) = (w:ℝ) * ‖x j - c‖^2 + starCost x c l := by
  induction l with
  | nil => simp [credit,starCost]
  | cons s l ih =>
    obtain ⟨k,r⟩ := s
    by_cases h : j = k
    · subst k
      simp only [starCost,credit,beq_self_eq_true,ite_true,List.map_cons,List.sum_cons,Int.cast_add]
      ring
    simp only [credit,beq_iff_eq,h,ite_false]
    split
    · simp [starCost]
    · simp only [starCost,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      ring

omit [InnerProductSpace ℝ E] in
lemma partition_cost (x : ℕ → E) (i : ℕ) (G : List Edge) :
    energy x G = starCost x (x i) (partition i G).1 + energy x (partition i G).2 := by
  induction G with
  | nil => simp [partition,energy,starCost]
  | cons e G ih =>
    by_cases h : i = e.a
    · simp only [partition,h,beq_self_eq_true,ite_true,credit_cost]
      rw [energy_cons,ih,h,norm_sub_rev (x e.a)]
      ring
    · simp [partition,h,starCost]

/-- Every accepting trace proves nonnegative energy for arbitrary
labels in any real inner product space. -/
theorem test_sound (x : ℕ → E) (pivots : List ℕ) (G : List Edge) (h : test pivots G = true) :
    0 ≤ energy x G := by
  induction pivots generalizing G with
  | nil =>
    simp only [test,List.all_eq_true,decide_eq_true_eq] at h
    apply List.sum_nonneg
    intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    exact mul_nonneg (by exact_mod_cast h e he) (sq_nonneg _)
  | cons i pivots ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    have hh := ih _ h.2
    rw [join_cost] at hh
    rw [partition_cost x i G]
    exact hh.trans (add_le_add (mesh_le x (x i) _ h.1) le_rfl)

end

def scale (k : ℕ) (G : List Edge) :=
  G.map fun e => Edge.mk e.a e.b (e.w * k)

def clique (m : ℕ) (l : List Spoke) :=
  (pairs l).filterMap fun (u,v) =>
    if u.1 == v.1 then none else some (Edge.mk u.1 v.1 (-m : ℤ))

def terminals (ids : List ℕ) : List Spoke :=
  (ids.insertionSort (· ≤ ·)).map fun i => (i,1)

def compareVariance (G : List Edge) (ids : List ℕ) (steps k m : ℕ) : Bool :=
  test (List.range steps) (join (scale k G) (clique m (terminals ids)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
lemma scale_cost (x : ℕ → E) (G : List Edge) (k : ℕ) :
    energy x (scale k G) = k * energy x G := by
  induction G with
  | nil => simp [energy,scale]
  | cons e G ih =>
    simp only [scale,List.map_cons,energy_cons, Int.cast_mul,Int.cast_natCast] at ih ⊢
    rw [ih]
    ring

private lemma unit_pairs (l : List Spoke) (hl : ∀ t ∈ l, t.2 = 1) :
    ∀ z ∈ pairs l, z.1.2 = 1 ∧ z.2.2 = 1 := by
  induction l with
  | nil => simp [pairs]
  | cons r l ih =>
    rw [pairs]
    intro z hz
    rcases List.mem_append.mp hz with hx|hx
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
      exact ⟨hl _ (by simp),hl s (by simp [hs])⟩
    · exact ih (fun s hs => hl s (by simp [hs])) z hx

omit [InnerProductSpace ℝ E] in
private lemma clique_cost (x : ℕ → E) (m : ℕ) (l : List Spoke) (hl : ∀ t ∈ l, t.2 = 1) :
    energy x (clique m l) = -(m:ℝ) * ((pairs l).map (pairCost x)).sum := by
  unfold clique
  have hh := unit_pairs l hl
  generalize pairs l = qs at hh ⊢
  induction qs with
  | nil => simp [energy]
  | cons t qs ih =>
    obtain ⟨u,v⟩ := t
    have hu : u.2 = 1 ∧ v.2 = 1 := hh (u,v) List.mem_cons_self
    specialize ih fun z hz => hh z (by simp [hz])
    rw [List.filterMap_cons,List.map_cons,List.sum_cons,mul_add]
    by_cases h : u.1 = v.1
    · simpa only [pairCost,h,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,mul_zero,zero_add,beq_self_eq_true,ite_true] using ih
    · have hne : (u.1 == v.1) = false := by simp [h]
      simp only [hne,Bool.false_eq_true,ite_false,energy_cons,ih,pairCost,hu.1,hu.2,
        Int.cast_neg,Int.cast_natCast,Int.cast_one,one_mul]

lemma terminals_cost (x : ℕ → E) (ids : List ℕ) (m : ℕ) :
    energy x (clique m (terminals ids)) =
      -(m:ℝ) * (ids.length * (ids.map fun i => ‖x i‖^2).sum - ‖(ids.map x).sum‖^2) := by
  have hh : ∀ r ∈ terminals ids, r.2 = 1 := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    rfl
  have hp := List.perm_insertionSort (· ≤ ·) ids
  rw [clique_cost x m _ hh,pairs_eq x 0]
  simp only [charge,moment,starCost,terminals,List.map_map,Function.comp_def,Int.cast_one,one_mul,
    sub_zero,one_smul,List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one,
    Int.cast_natCast, hp.length_eq, (hp.map x).sum_eq, (hp.map (fun i => ‖x i‖^2)).sum_eq]

theorem compareVariance_sound (x : ℕ → E) (G : List Edge) (ids : List ℕ)
    (steps k m : ℕ) (h : compareVariance G ids steps k m = true) :
    (m:ℝ) * (ids.length * (ids.map fun i => ‖x i‖^2).sum - ‖(ids.map x).sum‖^2) ≤
      k * energy x G := by
  have he := test_sound x _ _ h
  rw [join_cost,scale_cost,terminals_cost] at he
  linarith only [he]

end Mettapedia.Analysis.SignedNetwork
