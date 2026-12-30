import Mettapedia.Combinatorics.PolymerGas.CoverOccupancy

/-!
# Ordering occupied sites by paths with a bound on every prefix

A short cycle contains a site from which the entire cycle can be read
within a linear budget at every prefix. Consequently, when sites are
restored in increasing order of their greatest such path length, long
cycles of small average cost are excluded until a high level is reached.

For a metric, the level test only reads sites in a finite ball. For symmetric costs,
sites of high level can all be covered by disjoint sets admitting short
walks, even if the paths used to test their levels overlap.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.Restoration

variable {V : Type*} {n j : ℕ} {d : V → V → ℝ} {L : ℝ} {A : Finset V} {x : V}

/-- Total length of the first k jumps, starting at index zero. -/
def lengthAt (d : V → V → ℝ) (p : ℕ → V) (k : ℕ) :=
  ∑ i ∈ range k, d (p i) (p (i+1))

/-- The witness has n distinct occupied sites, hence n - 1 jumps. -/
structure Route (d : V → V → ℝ) (L : ℝ) (A : Finset V) (x : V)
    (n : ℕ) (p : ℕ → V) : Prop where
  start : p 0 = x
  inside : ∀ i < n, p i ∈ A
  simple : ∀ i < n, ∀ k < n, p i = p k → i = k
  cost : ∀ k < n, lengthAt d p k ≤ (k : ℝ) * L

def Reaches (d : V → V → ℝ) (L : ℝ) (A : Finset V) (x : V) (n : ℕ) :=
  ∃ p, Route d L A x n p

theorem Reaches.mono (h : Reaches d L A x n) (hj : j ≤ n) : Reaches d L A x j := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp.start, fun i hi => hp.inside i (hi.trans_le hj),
    fun i hi k hk => hp.simple i (hi.trans_le hj) k (hk.trans_le hj),
    fun k hk => hp.cost k (hk.trans_le hj)⟩

theorem Reaches.bound (h : Reaches d L A x n) : n ≤ A.card := by
  obtain ⟨p,hp⟩ := h
  have hi : Set.InjOn p (range n) :=
    fun i hi k hk => hp.simple _ (mem_range.mp hi) _ (mem_range.mp hk)
  have he := card_image_of_injOn hi
  rw [card_range] at he
  rw [← he]
  exact card_le_card (image_subset_iff.mpr fun i hi => hp.inside i (mem_range.mp hi))

/-- The greatest number of sites that can be visited starting at x. -/
def level (d : V → V → ℝ) (L : ℝ) (A : Finset V) (x : V) :=
  (range (A.card+1)).sup fun j => if Reaches d L A x j then j else 0

theorem le_level_iff : n ≤ level d L A x ↔ Reaches d L A x n := by
  constructor
  · intro hn
    by_cases hz : n = 0
    · subst n
      exact ⟨fun _ => x,rfl,by simp,by simp,by simp⟩
    by_contra hb
    have hu : level d L A x ≤ n - 1 := by
      apply Finset.sup_le
      intro i _
      split
      next h =>
        by_contra! hi
        exact hb (h.mono (by omega))
      next => exact Nat.zero_le _
    omega
  · intro h
    exact le_sup_of_le (mem_range.mpr (Nat.lt_succ_iff.mpr h.bound)) (by simp [h])

theorem level_local (hL : 0 ≤ L) (h0 : ∀ y, d y y = 0)
    (ht : ∀ y z w, d y w ≤ d y z + d z w) (A : Finset V) (x : V) (n : ℕ) :
    n ≤ level d L A x ↔
      n ≤ level d L (A.filter fun y => d x y ≤ (n : ℝ)*L) x := by
  rw [le_level_iff, le_level_iff]
  constructor
  · rintro ⟨p,hp⟩
    have he (k : ℕ) : d x (p k) ≤ lengthAt d p k := by
      induction k with
      | zero => simp [hp.start, h0, lengthAt]
      | succ k ih =>
        rw [lengthAt, sum_range_succ]
        exact (ht x (p k) _).trans (add_le_add_left ih _)
    refine ⟨p,hp.start,fun i hi => mem_filter.mpr ⟨hp.inside i hi,?_⟩,hp.simple,hp.cost⟩
    exact (he i).trans ((hp.cost i hi).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hi.le) hL))
  · rintro ⟨p,hp⟩
    exact ⟨p,hp.start,fun i hi => (mem_filter.mp (hp.inside i hi)).1,hp.simple,hp.cost⟩

/-- Rotate a periodic list at a maximum of its partial sums. -/
theorem prefix_rotation {f : ℕ → ℝ} (hn : 0 < n) (hf : ∀ i, f (i+n) = f i)
    (h : ∑ i ∈ range n, f i ≤ 0) :
    ∃ a < n, ∀ k ≤ n, ∑ i ∈ range k, f (a+i) ≤ 0 := by
  let S (i : ℕ) := ∑ t ∈ range i, f t
  obtain ⟨a,ha,hm⟩ := exists_max_image (range n) S (nonempty_range_iff.mpr hn.ne')
  have han := mem_range.mp ha
  refine ⟨a,han,fun k hk => ?_⟩
  have hu : S (a+k) ≤ S a := by
    by_cases hb : a+k < n
    · exact hm _ (mem_range.mpr hb)
    · let i := a+k-n
      have hi := hm i (mem_range.mpr (by unfold i; omega))
      have hs : S (a+k) = S n + S i := by
        have hnk : a+k = n+i := by unfold i; omega
        unfold S
        rw [hnk, sum_range_add]
        simp_rw [Nat.add_comm n _, hf]
      rw [hs]
      exact add_le_of_nonpos_of_le h hi
  unfold S at hu
  rw [sum_range_add] at hu
  linarith

/-- Any cycle through n different occupied sites with average cost at most L
contains a site at level at least n. The last jump returns to the start. -/
theorem late_site {p : ℕ → V} (hn : 0 < n) (hp : ∀ i < n, p i ∈ A)
    (hi : ∀ i < n, ∀ k < n, p i = p k → i = k) (hc : p n = p 0)
    (hl : lengthAt d p n ≤ (n : ℝ)*L) :
    ∃ i < n, n ≤ level d L A (p i) := by
  let q (i : ℕ) := p (i % n)
  have he (i : ℕ) (h : i ≤ n) : q i = p i := by
    rcases h.eq_or_lt with rfl | ha
    · simp [q,hc]
    · simp [q,Nat.mod_eq_of_lt ha]
  let f (i : ℕ) := d (q i) (q (i+1)) - L
  have hf (i : ℕ) : f (i+n) = f i := by
    simp [f,q,show i+n+1 = i+1+n by omega]
  have hs : ∑ i ∈ range n, f i ≤ 0 := by
    unfold f
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_nonpos]
    refine le_trans (le_of_eq ?_) hl
    apply sum_congr rfl
    intro i hit
    have him := mem_range.mp hit
    rw [he i him.le,he (i+1) him]
  obtain ⟨a,ha,hm⟩ := prefix_rotation hn hf hs
  refine ⟨a,ha,le_level_iff.mpr ⟨fun i => q (a+i),?_,?_,?_,?_⟩⟩
  · exact he a ha.le
  · exact fun i _ => hp _ (Nat.mod_lt _ hn)
  · intro i hit k hkt hj
    have hj' : a+i ≡ a+k [MOD n] :=
      hi _ (Nat.mod_lt (a+i) hn) _ (Nat.mod_lt (a+k) hn) hj
    exact (Nat.ModEq.add_left_cancel' a hj').eq_of_lt_of_lt hit hkt
  · intro k hk
    have hm' := hm k hk.le
    simp only [f, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_nonpos,
      Nat.add_assoc] at hm'
    exact hm'

theorem cycle_cost {p : ℕ → V} (hn : 0 < n) (hp : ∀ i < n, p i ∈ A)
    (hi : ∀ i < n, ∀ k < n, p i = p k → i = k) (hc : p n = p 0)
    (hl : ∀ i < n, level d L A (p i) < n) :
    (n : ℝ)*L < lengthAt d p n := by
  by_contra! h
  obtain ⟨i,hit,he⟩ := late_site hn hp hi hc h
  exact (hl i hit).not_ge he

section Packing

variable [DecidableEq V]

/-- Length of the walk from x through a list of subsequent sites. -/
def travel (d : V → V → ℝ) (x : V) : List V → ℝ
  | [] => 0
  | y :: l => d x y + travel d y l

/-- A walk of exactly two steps per site after the first. -/
def WalkBudget (d : V → V → ℝ) (B : ℝ) (S : Finset V) : Prop :=
  ∃ x l, insert x (List.toFinset l) = S ∧ l.length+2 = 2*S.card ∧ travel d x l ≤ B

theorem singleton_walk (x : V) : WalkBudget d 0 {x} :=
  ⟨x,[],by simp,by simp,le_rfl⟩

private theorem detour (d : V → V → ℝ) {y : V} (z : V) (x : V) (l : List V)
    (hy : y ∈ insert x l.toFinset) :
    ∃ l', insert x (List.toFinset l') = insert z (insert x l.toFinset) ∧
        l'.length = l.length+2 ∧
        travel d x l' = travel d x l + (d y z + d z y) := by
  induction l generalizing x with
  | nil =>
    simp at hy
    subst y
    exact ⟨[z,x], by simp,rfl,by simp [travel]⟩
  | cons u l ih =>
    rcases mem_insert.mp hy with rfl | hy'
    · refine ⟨z :: y :: u :: l,?_,rfl,?_⟩
      · simp only [List.toFinset_cons]
        ext
        simp
      · simp only [travel]
        ring
    · rw [List.toFinset_cons] at hy'
      obtain ⟨t,ht,htl,htc⟩ := ih _ hy'
      refine ⟨u :: t,?_,?_,?_⟩
      · rw [List.toFinset_cons,List.toFinset_cons,ht,Finset.insert_comm x z]
      · simp [htl]
      · rw [travel,travel,htc,add_assoc]

theorem WalkBudget.insert {B : ℝ} {S : Finset V} {y z : V}
    (h : WalkBudget d B S) (hs : ∀ u v, d u v = d v u)
    (hy : y ∈ S) (hz : z ∉ S) :
    WalkBudget d (B+2*d z y) (insert z S) := by
  obtain ⟨x,l,rfl,hl,hc⟩ := h
  obtain ⟨t,ht,htl,htc⟩ := detour d z x l hy
  refine ⟨x,t,ht,?_,?_⟩
  · rw [htl,card_insert_of_notMem hz]
    omega
  · rw [htc,hs y z,← two_mul]
    exact add_le_add_left hc _

/-- Attach the part of a path before its first hit of S. -/
theorem WalkBudget.prepend {B : ℝ} {S : Finset V} {p : ℕ → V}
    (h : WalkBudget d B S) (hs : ∀ u v, d u v = d v u)
    (hy : p n ∈ S) (ho : ∀ t < n, p t ∉ S)
    (hi : ∀ i < n, ∀ k < n, p i = p k → i = k) :
    WalkBudget d (B+2*lengthAt d p n) (S ∪ (range n).image p) := by
  induction n generalizing S B with
  | zero => simpa [lengthAt]
  | succ n ih =>
    have hn := h.insert hs hy (ho n n.lt_succ_self)
    have h' := ih hn (mem_insert_self _ _)
      (fun i hit => by
        intro hmem
        rcases mem_insert.mp hmem with he | he
        · exact hit.ne (hi _ (by omega) _ n.lt_succ_self he)
        · exact ho _ (by omega) he)
      (fun i hit k hkt => hi i (by omega) k (by omega))
    rw [lengthAt, sum_range_succ, range_add_one, image_insert, union_insert, ← insert_union]
    convert h' using 1
    unfold lengthAt
    ring

/-- All candidates for one tree in the covering forest. -/
def Eligible (d : V → V → ℝ) (L : ℝ) (j : ℕ) (S : Finset V) : Prop :=
  j ≤ S.card ∧ WalkBudget d (2 * S.card * L) S

private lemma WalkBudget.increase {B C : ℝ} {S : Finset V} (h : WalkBudget d B S)
    (hb : B ≤ C) : WalkBudget d C S := by
  obtain ⟨x,l,he,hl,hc⟩ := h
  exact ⟨x,l,he,hl,hc.trans hb⟩

omit [DecidableEq V] in
private lemma Route.injOn {p : ℕ → V} (h : Route d L A x n p) (hj : j ≤ n) :
    Set.InjOn p (range j) :=
  fun _ hi _ hk => h.simple _ ((mem_range.mp hi).trans_le hj)
    _ ((mem_range.mp hk).trans_le hj)

theorem Route.extend {S : Finset V} {p : ℕ → V}
    (h : Route d L A x j p) (hS : Eligible d L j S)
    (hs : ∀ u v, d u v = d v u) (hn : n < j)
    (hy : p n ∈ S) (ho : ∀ t < n, p t ∉ S) :
    Eligible d L j (S ∪ (range n).image p) := by
  refine ⟨hS.1.trans (card_le_card subset_union_left), ?_⟩
  apply (hS.2.prepend hs hy ho (fun i hit k hkt => h.simple i (by omega) k (by omega))).increase
  have hd : Disjoint S ((range n).image p) := by
    refine disjoint_left.mpr fun y hy' hm => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact ho i (mem_range.mp hi) hy'
  rw [card_union_of_disjoint hd,card_image_of_injOn (h.injOn hn.le),card_range,Nat.cast_add]
  linarith [h.cost n hn]

theorem Route.tree {p : ℕ → V} (h : Route d L A x j p) (hj : 0 < j) (hL : 0 ≤ L)
    (hs : ∀ u v, d u v = d v u) :
    Eligible d L j ((range j).image p) := by
  cases j with
  | zero => omega
  | succ n =>
    have ho (t : ℕ) (ht : t < n) : p t ∉ ({p n} : Finset V) :=
      fun hm => ht.ne (h.simple t (by omega) n (by omega) (mem_singleton.mp hm))
    have hw := (singleton_walk (d := d) (p n)).prepend hs (mem_singleton_self _) ho
      (fun i hit k hkt => h.simple i (by omega) k (by omega))
    rw [singleton_union,← image_insert,← range_add_one] at hw
    have hc := card_image_of_injOn (h.injOn le_rfl)
    rw [card_range] at hc
    refine ⟨hc.ge,hw.increase ?_⟩
    rw [hc,Nat.cast_add,Nat.cast_one]
    linarith [h.cost n (by omega)]

def late (d : V → V → ℝ) (L : ℝ) (A : Finset V) (j : ℕ) :=
  A.filter fun x => j ≤ level d L A x

/-- A cover with disjoint vertex sets. -/
structure Packing (d : V → V → ℝ) (L : ℝ) (A : Finset V) (j : ℕ)
    (I : Finset (Finset V)) : Prop where
  inside : ∀ S ∈ I, S ⊆ A
  apart : (I : Set (Finset V)).PairwiseDisjoint id
  budget : ∀ S ∈ I, Eligible d L j S

variable {I : Finset (Finset V)}

theorem Packing.add {S : Finset V} (h : Packing d L A j I)
    (hin : S ⊆ A) (he : Eligible d L j S)
    (hd : ∀ T ∈ I, Disjoint S T) :
    Packing d L A j (insert S I) where
  inside T hT := by
    rcases mem_insert.mp hT with rfl | hm
    · exact hin
    · exact h.inside _ hm
  apart := by
    rw [coe_insert,Set.pairwiseDisjoint_insert]
    exact ⟨h.apart,fun T hT _ => hd T hT⟩
  budget T hT := by
    rcases mem_insert.mp hT with rfl | hm
    · exact he
    · exact h.budget _ hm

theorem Packing.shrink {J : Finset (Finset V)} (h : Packing d L A j I) (hJ : J ⊆ I) :
    Packing d L A j J :=
  ⟨fun _ hS => h.inside _ (hJ hS), fun _ hS _ hT => h.apart (hJ hS) (hJ hT),
    fun _ hS => h.budget _ (hJ hS)⟩

/-- Adjoin a route only up to the first previously covered site. -/
theorem Packing.visit {p : ℕ → V} (h : Packing d L A j I)
    (hr : Route d L A x j p) (hj : 0 < j) (hL : 0 ≤ L)
    (hs : ∀ u v, d u v = d v u) :
    ∃ J, Packing d L A j J ∧ insert x (I.biUnion id) ⊆ J.biUnion id := by
  have ha (m : ℕ) (hm : m ≤ j) : (range m).image p ⊆ A :=
    image_subset_iff.mpr fun i hi => hr.inside i ((mem_range.mp hi).trans_le hm)
  by_cases hx : x ∈ I.biUnion id
  · exact ⟨I,h,by rw [insert_eq_of_mem hx]⟩
  by_cases hit : ∃ t, t < j ∧ p t ∈ I.biUnion id
  · let n := Nat.find hit
    obtain ⟨hn,hb⟩ := Nat.find_spec hit
    have ho (t : ℕ) (ht : t < n) : p t ∉ I.biUnion id :=
      fun hm => Nat.find_min hit ht ⟨ht.trans hn,hm⟩
    have hn' : 0 < n := by
      by_contra! hz
      have hb' : p n ∈ I.biUnion id := hb
      rw [show n = 0 by omega,hr.start] at hb'
      exact hx hb'
    obtain ⟨S,hS,hy⟩ := mem_biUnion.mp hb
    let B := (range n).image p
    have he : Eligible d L j (S ∪ B) := hr.extend (h.budget S hS) hs hn hy
      (fun t ht hm => ho t ht (mem_biUnion.mpr ⟨_,hS,hm⟩))
    have hd (T : Finset V) (hT : T ∈ I.erase S) : Disjoint (S ∪ B) T := by
      obtain ⟨hne,hm⟩ := mem_erase.mp hT
      have hst : Disjoint S T := h.apart hS hm (Ne.symm hne)
      refine disjoint_union_left.mpr ⟨hst, disjoint_left.mpr fun v hv hv' => ?_⟩
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
      exact ho t (mem_range.mp ht) (mem_biUnion.mpr ⟨_,hm,hv'⟩)
    refine ⟨_,(h.shrink (erase_subset S I)).add
      (union_subset (h.inside S hS) (ha _ hn.le)) he hd,?_⟩
    have hu : I.biUnion id = S ∪ (I.erase S).biUnion id := by
      rw [← show (insert S (I.erase S)).biUnion id = S ∪ (I.erase S).biUnion id from
        biUnion_insert,insert_erase hS]
    rw [biUnion_insert]
    conv_lhs => rw [hu]
    have hxB : x ∈ B := mem_image.mpr ⟨0,mem_range.mpr hn',hr.start⟩
    exact insert_subset (mem_union_left _ (mem_union_right _ hxB))
      (union_subset_union subset_union_left (Subset.refl _))
  · have hd (T : Finset V) (hT : T ∈ I) : Disjoint ((range j).image p) T := by
      refine disjoint_left.mpr fun v hv hv' => ?_
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
      exact hit ⟨t,mem_range.mp ht,mem_biUnion.mpr ⟨_,hT,hv'⟩⟩
    refine ⟨_,h.add (ha _ le_rfl) (hr.tree hj hL hs) hd,?_⟩
    rw [biUnion_insert]
    exact insert_subset (mem_union_left _ (mem_image.mpr ⟨0,mem_range.mpr hj,hr.start⟩))
      subset_union_right

theorem pack_late (A : Finset V) (hj : 0 < j) (hL : 0 ≤ L)
    (hs : ∀ u v, d u v = d v u) :
    ∃ I, Packing d L A j I ∧ late d L A j ⊆ I.biUnion id := by
  suffices ∀ S ⊆ late d L A j, ∃ I, Packing d L A j I ∧ S ⊆ I.biUnion id from
    this _ (Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨∅,⟨by simp,by simp,by simp⟩,empty_subset _⟩
  | @insert x S hx ih =>
    intro h
    obtain ⟨I,hI,hS⟩ := ih (Subset.trans (subset_insert _ _) h)
    obtain ⟨p,hp⟩ := le_level_iff.mp (mem_filter.mp (h (mem_insert_self x S))).2
    obtain ⟨J,hJ,hxJ⟩ := hI.visit hp hj hL hs
    exact ⟨J,hJ,Subset.trans (insert_subset_insert x hS) hxJ⟩

end Packing

section Count

open Real
variable [Fintype V] [DecidableEq V] {B c t v : ℝ}

private def paths (d : V → V → ℝ) (x : V) (n : ℕ) (b : ℝ) :=
  univ.filter fun S : Finset V =>
    ∃ l : List V, insert x l.toFinset = S ∧ l.length = n ∧ travel d x l ≤ b

/-- Count visited sets by summing the exponential kernel once per jump. -/
private theorem count_paths (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hrow : ∀ x, ∑ y, exp (-c*d x y) ≤ B) (x : V) (n : ℕ) (b : ℝ) :
    ((paths d x n b).card : ℝ) ≤ exp (c*b)*B^n := by
  induction n generalizing x b with
  | zero =>
    by_cases hb : 0 ≤ b
    · have he : paths d x 0 b ⊆ {{x}} := by
        intro S h
        obtain ⟨l,rfl,hl,_⟩ := (mem_filter.mp h).2
        simp [List.length_eq_zero_iff.mp hl]
      apply le_trans (Nat.cast_le.mpr (card_le_card he))
      simpa using one_le_exp (mul_nonneg hc hb)
    · have he : paths d x 0 b = ∅ := by
        apply eq_empty_of_forall_notMem
        intro S h
        obtain ⟨l,rfl,hl,hw⟩ := (mem_filter.mp h).2
        rw [List.length_eq_zero_iff.mp hl] at hw
        exact hb hw
      simp [he, (exp_pos _).le]
  | succ n ih =>
    let T (y : V) := paths d y n (b-d x y)
    have he : paths d x (n+1) b ⊆ univ.biUnion (fun y => (T y).image (insert x)) := by
      intro S h
      obtain ⟨l,rfl,hl,hw⟩ := (mem_filter.mp h).2
      cases l with
      | nil => simp at hl
      | cons y l =>
        refine mem_biUnion.mpr ⟨y,mem_univ _,mem_image.mpr
          ⟨insert y l.toFinset,mem_filter.mpr ⟨mem_univ _,l,rfl,?_,?_⟩,?_⟩⟩
        · simpa using hl
        · rw [travel] at hw
          linarith
        · rw [List.toFinset_cons]
    have hn : (paths d x (n+1) b).card ≤ ∑ y, (T y).card :=
      (card_le_card he).trans (card_biUnion_le.trans
        (sum_le_sum fun y _ => card_image_le))
    calc
      _ ≤ ((∑ y, (T y).card : ℕ) : ℝ) := Nat.cast_le.mpr hn
      _ ≤ ∑ y, exp (-c*d x y)*(exp (c*b)*B^n) := by
        rw [Nat.cast_sum]
        apply sum_le_sum
        intro y _
        refine (ih y (b-d x y)).trans ?_
        rw [← mul_assoc,← exp_add]
        apply le_of_eq
        ring_nf
      _ ≤ B*(exp (c*b)*B^n) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hrow _) (by positivity)
      _ = _ := by ring

def candidates (d : V → V → ℝ) (L : ℝ) (j : ℕ) :=
  univ.filter (Eligible d L j)

theorem count_candidates (hc : 0 ≤ c) (hB : 1 ≤ B)
    (hrow : ∀ x, ∑ y, exp (-c*d x y) ≤ B) (j n : ℕ) :
    (((candidates d L j).filter fun S => S.card = n).card : ℝ) ≤
      Fintype.card V * (exp (2*c*L)*B^2)^n := by
  let T (x : V) := paths d x (2*n-2) (2*n*L)
  have he : ((candidates d L j).filter fun S => S.card = n) ⊆ univ.biUnion T := by
    intro S h
    obtain ⟨hS,rfl⟩ := mem_filter.mp h
    obtain ⟨x,l,hl,hn,hc'⟩ := (mem_filter.mp hS).2.2
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,l,hl,by omega,hc'⟩⟩
  have hn := (card_le_card he).trans card_biUnion_le
  calc
    _ ≤ ((∑ x, (T x).card : ℕ) : ℝ) := Nat.cast_le.mpr hn
    _ ≤ ∑ _x : V, (exp (2*c*L)*B^2)^n := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro x _
      refine (count_paths hc (zero_le_one.trans hB) hrow x (2*n-2) (2*n*L)).trans ?_
      rw [mul_pow,←exp_nat_mul,←pow_mul,show c*(2*n*L) = (n:ℝ)*(2*c*L) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) (exp_pos _).le
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

private theorem geometric {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1/2) (m : ℕ) :
    (∑ i ∈ range m, q^i) ≤ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ',pow_zero]
    simp_rw [pow_succ',←mul_sum]
    linarith [mul_le_mul_of_nonneg_left ih h0]

theorem candidate_sum (hc : 0 ≤ c) (hB : 1 ≤ B)
    (hrow : ∀ x, ∑ y, exp (-c*d x y) ≤ B) (hv : 0 ≤ v)
    (hq : exp (2*c*L)*B^2 * v ≤ 1/2) (j : ℕ) :
    ∑ S ∈ candidates d L j, v^S.card ≤
      2 * Fintype.card V * (exp (2*c*L)*B^2 * v)^j := by
  let J := candidates d L j
  let H := exp (2*c*L)*B^2
  let m := Fintype.card V + 1
  let f (n : ℕ) := (((J.filter fun S => S.card = n).card : ℝ) * v^n)
  have he (S : Finset V) (_ : S ∈ J) : S.card ∈ range (j+m) := by
    have := card_le_univ S
    exact mem_range.mpr (by unfold m; omega)
  have hl : ∑ i ∈ range j, f i = 0 := by
    apply sum_eq_zero
    intro i hi
    have ht : (J.filter fun S => S.card = i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S h
      obtain ⟨hS,rfl⟩ := mem_filter.mp h
      exact (mem_range.mp hi).not_ge (mem_filter.mp hS).2.1
    simp [f,ht]
  calc
    _ = ∑ n ∈ range (j+m), f n := by
      rw [← sum_fiberwise_of_maps_to' (g := fun S : Finset V => S.card) he
        (fun n => v^n)]
      simp only [f,sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ range m, (Fintype.card V : ℝ)*(H*v)^j * (H*v)^i := by
      rw [sum_range_add,hl,zero_add]
      apply sum_le_sum
      intro i _
      unfold f
      refine (mul_le_mul_of_nonneg_right (count_candidates hc hB hrow j (j+i))
        (pow_nonneg hv _)).trans ?_
      unfold H
      rw [mul_assoc, ← mul_pow,pow_add]
      exact le_of_eq (mul_assoc _ _ _).symm
    _ ≤ Fintype.card V*(H*v)^j * 2 := by
      rw [← mul_sum]
      have h' : 0 ≤ H*v := by unfold H; positivity
      exact mul_le_mul_of_nonneg_left (geometric h' hq m) (by positivity)
    _ = _ := by unfold H; ring

/-- An occupation bound on each fixed set controls how many sites can
require long paths at the same time. The kernel row sum, exponential
scale and occupation probability need only satisfy the displayed ratio. -/
theorem late_moment (hj : 0 < j) (hL : 0 ≤ L) (hs : ∀ x y, d x y = d y x)
    (hc : 0 ≤ c) (hB : 1 ≤ B) (hrow : ∀ x, ∑ y, exp (-c*d x y) ≤ B)
    {m : Finset V → ℝ} (hm : ∀ S, 0 ≤ m S) (hv : 0 ≤ v)
    (ho : ∀ S, Occupancy.mass m S ≤ v^S.card)
    (ht : 0 ≤ t) (hq : exp (2*c*L)*B^2 * (exp t*v) ≤ 1/2) :
    ∑ A, m A * exp ((late d L A j).card * t) ≤
      exp (2 * Fintype.card V * (exp (2*c*L)*B^2 * (exp t*v))^j) := by
  choose select hpack hsub using fun A => pack_late A hj hL hs
  have ha (A) : (select A).biUnion id ⊆ A := by
    intro y hy
    obtain ⟨S,hS,hy'⟩ := mem_biUnion.mp hy
    exact (hpack A).inside S hS hy'
  let J := candidates d L j
  let f (S : Finset V) := S.card * t
  have he := Occupancy.selection_moment select (fun A => (hpack A).apart)
    ha hm hv ho J (f := f) (by intros; unfold f; positivity)
  refine le_trans ?_ (he.trans (exp_le_exp.mpr ?_))
  · apply sum_le_sum
    intro A _
    have hu : select A ⊆ J :=
      fun S hS => mem_filter.mpr ⟨mem_univ _,(hpack A).budget S hS⟩
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (hm _)
    rw [inter_eq_right.mpr hu]
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (hsub A))) ht) ?_
    rw [card_biUnion (hpack A).apart,Nat.cast_sum,sum_mul]
    exact le_rfl
  · refine le_trans ?_ (candidate_sum hc hB hrow (mul_nonneg (exp_pos _).le hv) hq j)
    apply sum_le_sum
    intro S _
    unfold f
    rw [mul_pow,exp_nat_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (pow_nonneg hv _)

end Count

end Mettapedia.Combinatorics.PolymerGas.Restoration
