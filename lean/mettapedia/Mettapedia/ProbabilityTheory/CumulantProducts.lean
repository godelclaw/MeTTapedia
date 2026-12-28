import Mettapedia.ProbabilityTheory.CumulantReconstruction

/-!
# Connected expansion for cumulants of products

Each input slot belongs to one output vertex. Moments are expanded
in partitions of the slots. Extracting the connected row on the
vertices retains precisely the partitions that join all the vertices,
even for a vertex with no slots. Counting the slots in such a partition
bounds the degree of the resulting term in the external sources.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.ProbabilityTheory.CumulantProducts

variable {V I : Type*} {v : I → V}
  {b c : Finset (Finset I)} {s t : Finset V} {x : V}

structure Partition (v : I → V) (s : Finset V) (b : Finset (Finset I)) : Prop where
  nonempty : ∀ a ∈ b, a.Nonempty
  inside : ∀ a ∈ b, ∀ i ∈ a, v i ∈ s
  once : ∀ i, v i ∈ s → ∃! a, a ∈ b ∧ i ∈ a

def Closed (v : I → V) (b : Finset (Finset I)) (t : Finset V) :=
  ∀ a ∈ b, ∀ i ∈ a, v i ∈ t → ∀ j ∈ a, v j ∈ t

def Joined (v : I → V) (b : Finset (Finset I)) (x : V) (s : Finset V) :=
  ∀ t, x ∈ t → Closed v b t → s ⊆ t

def part (v : I → V) (b : Finset (Finset I)) (t : Finset V) :=
  b.filter fun a => ∀ i ∈ a, v i ∈ t

def reach (v : I → V) (b : Finset (Finset I)) (x : V) (s : Finset V) :=
  s.filter fun y => ∀ t, x ∈ t → Closed v b t → y ∈ t

theorem Partition.closed (hb : Partition v s b) : Closed v b s :=
  fun a ha _ _ _ => hb.inside a ha

theorem Partition.restrict (hb : Partition v s b) (ht : t ⊆ s) (hc : Closed v b t) :
    Partition v t (part v b t) where
  nonempty a ha := hb.nonempty a (mem_filter.mp ha).1
  inside _ ha := (mem_filter.mp ha).2
  once i hi := by
    obtain ⟨a,⟨ha,h⟩,hu⟩ := hb.once i (ht hi)
    exact ⟨a, ⟨mem_filter.mpr ⟨ha,hc a ha i h hi⟩,h⟩, fun d hd =>
      hu d ⟨(mem_filter.mp hd.1).1, hd.2⟩⟩

theorem Partition.sdiff_closed (hb : Partition v s b) (ht : Closed v b t) :
    Closed v b (s \ t) := by
  intro a ha i hi h j hj
  exact mem_sdiff.mpr ⟨hb.inside a ha j hj,
    fun h' => (mem_sdiff.mp h).2 (ht a ha j hj h' i hi)⟩

theorem Partition.split (hb : Partition v s b) (ht : Closed v b t) :
    part v b t ∪ part v b (s \ t) = b := by
  refine Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
  intro a ha
  obtain ⟨i,hi⟩ := hb.nonempty a ha
  by_cases h : v i ∈ t
  · exact mem_union_left _ (mem_filter.mpr ⟨ha,ht a ha i hi h⟩)
  · exact mem_union_right _ (mem_filter.mpr
      ⟨ha,hb.sdiff_closed ht a ha i hi (mem_sdiff.mpr ⟨hb.inside a ha i hi,h⟩)⟩)

theorem reach_subset (v : I → V) (b : Finset (Finset I)) (x : V) (s : Finset V) :
    reach v b x s ⊆ s := filter_subset _ _

theorem mem_reach (v : I → V) (b : Finset (Finset I)) (hx : x ∈ s) :
    x ∈ reach v b x s := mem_filter.mpr ⟨hx,fun _ h _ => h⟩

theorem Partition.reach_closed (hb : Partition v s b) (x : V) :
    Closed v b (reach v b x s) := by
  intro a ha i hi h j hj
  exact mem_filter.mpr ⟨hb.inside a ha j hj,fun t hx ht =>
    ht a ha i hi ((mem_filter.mp h).2 t hx ht) j hj⟩

theorem Partition.reach_joined (hb : Partition v s b) (hx : x ∈ s) :
    Joined v (part v b (reach v b x s)) x (reach v b x s) := by
  intro t ht hc y hy
  have he : Closed v b (reach v b x s ∩ t) := by
    intro a ha i hi h j hj
    have hh := hb.reach_closed x a ha i hi (mem_inter.mp h).1
    exact mem_inter.mpr ⟨hh j hj,hc a (mem_filter.mpr ⟨ha,hh⟩) i hi (mem_inter.mp h).2 j hj⟩
  exact (mem_inter.mp ((mem_filter.mp hy).2 _ (mem_inter.mpr ⟨mem_reach v b hx,ht⟩) he)).2

theorem Partition.separate (hb : Partition v s b) (hc : Partition v t c)
    (hd : Disjoint s t) : Disjoint b c := by
  refine disjoint_left.mpr fun a ha ha' => ?_
  obtain ⟨i,hi⟩ := hb.nonempty a ha
  exact disjoint_left.mp hd (hb.inside a ha i hi) (hc.inside a ha' i hi)

theorem Partition.join (hb : Partition v s b) (hc : Partition v t c)
    (hd : Disjoint s t) : Partition v (s ∪ t) (b ∪ c) where
  nonempty a ha := (mem_union.mp ha).elim (hb.nonempty a) (hc.nonempty a)
  inside a ha i hi := (mem_union.mp ha).elim
    (fun h => mem_union_left _ (hb.inside a h i hi))
    (fun h => mem_union_right _ (hc.inside a h i hi))
  once i hi := by
    rcases mem_union.mp hi with h|h
    · obtain ⟨a,⟨ha,h'⟩,hu⟩ := hb.once i h
      refine ⟨a,⟨mem_union_left _ ha,h'⟩,fun d ht => ?_⟩
      rcases mem_union.mp ht.1 with h₁|h₁
      · exact hu d ⟨h₁, ht.2⟩
      exact False.elim (disjoint_left.mp hd h (hc.inside d h₁ i ht.2))
    · obtain ⟨a,⟨ha,h'⟩,hu⟩ := hc.once i h
      refine ⟨a,⟨mem_union_right _ ha,h'⟩,fun d ht => ?_⟩
      rcases mem_union.mp ht.1 with h₁|h₁
      · exact False.elim (disjoint_left.mp hd (hb.inside d h₁ i ht.2) h)
      exact hu d ⟨h₁, ht.2⟩

theorem Partition.recover (hb : Partition v s b) (hc : Partition v t c)
    (hd : Disjoint s t) : part v (b ∪ c) s = b := by
  ext a
  rw [part, mem_filter,mem_union]
  refine ⟨fun h => h.1.elim id fun ha => ?_, fun ha => ⟨Or.inl ha,hb.inside a ha⟩⟩
  obtain ⟨i,hi⟩ := hc.nonempty a ha
  exact False.elim (disjoint_left.mp hd (h.2 i hi) (hc.inside a ha i hi))

theorem Partition.recover_reach (hb : Partition v s b) (hc : Partition v t c)
    (hd : Disjoint s t) (hx : x ∈ s) (hj : Joined v b x s) :
    reach v (b ∪ c) x (s ∪ t) = s := by
  have he : Closed v (b ∪ c) s := by
    intro a ha i hi h
    rcases mem_union.mp ha with ha|ha
    · exact hb.inside a ha
    exact False.elim (disjoint_left.mp hd h (hc.inside a ha i hi))
  refine Subset.antisymm (fun _ hy => (mem_filter.mp hy).2 s hx he) ?_
  exact hj _ (mem_reach v _ (mem_union_left t hx))
    (fun a ha => (hb.join hc hd).reach_closed x a (mem_union_left c ha))

variable [Fintype I]

def all (v : I → V) (s : Finset V) := univ.filter (Partition v s)

def connected (v : I → V) (x : V) (s : Finset V) :=
  (all v s).filter fun b => Joined v b x s

@[simp] theorem mem_all : b ∈ all v s ↔ Partition v s b := by simp [all]

@[simp] theorem mem_connected :
    b ∈ connected v x s ↔ Partition v s b ∧ Joined v b x s := by simp [connected]

def weight (w : Finset I → ℂ) (b : Finset (Finset I)) := ∏ a ∈ b, w a

def moment (v : I → V) (w : Finset I → ℂ) (s : Finset V) :=
  ∑ b ∈ all v s, weight w b

def terms (v : I → V) (w : Finset I → ℂ) (x : V) (s : Finset V) :=
  ∑ b ∈ connected v x s, weight w b

theorem moment_empty (v : I → V) (w : Finset I → ℂ) : moment v w ∅ = 1 := by
  have he : all v ∅ = {∅} := by
    ext b
    rw [mem_all,mem_singleton]
    constructor
    · intro hb
      refine eq_empty_iff_forall_notMem.mpr fun a ha => ?_
      obtain ⟨i,hi⟩ := hb.nonempty a ha
      exact notMem_empty _ (hb.inside a ha i hi)
    · rintro rfl
      constructor <;> simp
  simp [moment,he,weight]

theorem fibre (v : I → V) (w : Finset I → ℂ) (hx : x ∈ s) (hd : Disjoint s t) :
    terms v w x s * moment v w t =
       ∑ b ∈ all v (s ∪ t) with reach v b x (s ∪ t) = s, weight w b := by
  unfold terms moment
  rw [sum_mul_sum,← sum_product']
  have ht : (s ∪ t) \ s = t := by rw [union_sdiff_left,sdiff_eq_self_of_disjoint hd.symm]
  refine sum_bij' (fun d _ => d.1 ∪ d.2) (fun b _ => (part v b s,part v b t))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b,c⟩ hh
    simp only [mem_product,mem_connected,mem_all] at hh
    exact mem_filter.mpr ⟨mem_all.mpr (hh.1.1.join hh.2 hd),
      hh.1.1.recover_reach hh.2 hd hx hh.1.2⟩
  · intro b hh
    obtain ⟨hb,he⟩ := mem_filter.mp hh
    have h := mem_all.mp hb
    have hu := h.reach_closed x
    have hj := h.reach_joined (mem_union_left t hx)
    rw [he] at hu hj
    have hv := h.sdiff_closed hu
    rw [ht] at hv
    exact mem_product.mpr ⟨mem_connected.mpr ⟨h.restrict subset_union_left hu,hj⟩,
      mem_all.mpr (h.restrict subset_union_right hv)⟩
  · rintro ⟨b,c⟩ hh
    simp only [mem_product,mem_connected,mem_all] at hh
    exact Prod.ext (hh.1.1.recover hh.2 hd)
      (by rw [union_comm]; exact hh.2.recover hh.1.1 hd.symm)
  · intro b hh
    obtain ⟨hb,he⟩ := mem_filter.mp hh
    have h := mem_all.mp hb
    have hq := h.split (h.reach_closed x)
    rw [he,ht] at hq
    exact hq
  · rintro ⟨b,c⟩ hh
    simp only [mem_product,mem_connected,mem_all] at hh
    exact (prod_union (hh.1.1.separate hh.2 hd)).symm

/-- Decompose at the vertices reached from the distinguished vertex. -/
theorem restore (v : I → V) (w : Finset I → ℂ) (hx : x ∉ s) :
    (∑ t ∈ s.powerset, terms v w x (insert x t) * moment v w (s \ t)) =
      moment v w (insert x s) := by
  let f := fun b => (reach v b x (insert x s)).erase x
  have hh (b) (_ : b ∈ all v (insert x s)) : f b ∈ s.powerset := by
    refine mem_powerset.mpr ?_
    exact (erase_subset_erase x (reach_subset v b x (insert x s))).trans_eq (erase_insert hx)
  conv_rhs => unfold moment; rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun t ht => ?_
  have h := mem_powerset.mp ht
  have hd : Disjoint (insert x t) (s \ t) :=
    disjoint_insert_left.mpr ⟨fun hm => hx (mem_sdiff.mp hm).1, disjoint_sdiff⟩
  rw [fibre v w (mem_insert_self _ _) hd,insert_union,union_sdiff_of_subset h]
  refine sum_congr ?_ fun _ _ => rfl
  refine filter_congr fun b _ => ?_
  have hm := mem_reach v b (mem_insert_self x s)
  have hn : x ∉ t := fun ht => hx (h ht)
  exact ⟨fun he => by unfold f; rw [he,erase_insert hn],
    fun he => by rw [← he]; exact (insert_erase hm).symm⟩

/-- Product cumulant formula. A block may have several slots with the
same vertex label. There is no assumption of independence or positivity. -/
theorem row_eq_connected (v : I → V) (w : Finset I → ℂ) (hx : x ∉ s) :
    CumulantReconstruction.row (moment v w) x s = terms v w x (insert x s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [CumulantReconstruction.row,CumulantResampling.coeff_eq, ← restore v w hx,
      ← sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : s ⊆ s)),
      sdiff_self,bot_eq_empty,moment_empty,mul_one]
    have he (t : Finset V) (ht : t ∈ s.powerset.erase s) :
        CumulantResampling.coeff (moment v w) (fun d => moment v w (insert x d)) t *
        moment v w (s \ t) = terms v w x (insert x t) * moment v w (s \ t) := by
      have hh := mem_powerset.mp (mem_erase.mp ht).2
      exact congrArg (· * _) (ih t (Finset.ssubset_iff_subset_ne.mpr ⟨hh,(mem_erase.mp ht).1⟩)
        (fun hm => hx (hh hm)))
    rw [sum_congr rfl he,add_sub_cancel_left]

omit [Fintype I] in
private theorem grow (hb : Partition v s b) (hj : Joined v b x s)
    (hx : x ∈ t) (hcb : c ⊆ b) (hf : ∀ a ∈ b, a ∉ c → ∀ i ∈ a, v i ∈ t) :
    s.card + c.card ≤ t.card + ∑ a ∈ c, a.card := by
  induction c using Finset.strongInductionOn generalizing t with
  | _ c ih =>
    by_cases ht : Closed v b t
    · refine Nat.add_le_add (card_le_card (hj t hx ht)) ?_
      simpa only [sum_const_zero, sum_const, smul_eq_mul, mul_one] using
        (sum_le_sum (s := c) (f := fun _ => 1) (g := fun a => a.card)
          (fun a ha => (hb.nonempty a (hcb ha)).card_pos))
    simp only [Closed,not_forall] at ht
    obtain ⟨a,ha,i,hi,hit,j,hj',hjt⟩ := ht
    have hc : a ∈ c := by_contra fun h => hjt (hf a ha h j hj')
    have hn : ∀ d ∈ b, d ∉ c.erase a → ∀ l ∈ d, v l ∈ t ∪ a.image v := by
      intro d hd hn l hl
      by_cases he : d = a
      · subst d
        exact mem_union_right _ (mem_image_of_mem v hl)
      exact mem_union_left _ (hf d hd (fun h => hn (mem_erase.mpr ⟨he,h⟩)) l hl)
    have h := ih (c.erase a) (erase_ssubset hc) (mem_union_left _ hx)
      ((erase_subset _ _).trans hcb) hn
    have hu := card_union_add_card_inter t (a.image v)
    have hp : 0 < (t ∩ a.image v).card :=
      card_pos.mpr ⟨v i,mem_inter.mpr ⟨hit,mem_image_of_mem v hi⟩⟩
    have hl : (a.image v).card ≤ a.card := card_image_le
    have he := card_erase_add_one hc
    rw [← sum_erase_add _ _ hc]
    omega

omit [Fintype I] in
/-- Only the slots after the first in each block can pay for a new
vertex reached by that block. -/
theorem connected_size (hb : Partition v s b) (hj : Joined v b x s) :
    s.card + b.card ≤ 1 + ∑ a ∈ b, a.card := by
  simpa using grow hb hj (mem_singleton_self x) (Subset.rfl : b ⊆ b)
    (fun _ h hh => False.elim (hh h))

theorem Partition.slots (hb : Partition v s b) :
    ∑ a ∈ b, a.card = ∑ y ∈ s, (univ.filter fun i => v i = y).card := by
  have hd : (↑b : Set (Finset I)).PairwiseDisjoint id := by
    intro a ha d h₁ hne
    refine disjoint_left.mpr fun i hi hi' => ?_
    exact hne ((hb.once i (hb.inside a ha i hi)).unique ⟨ha,hi⟩ ⟨h₁,hi'⟩)
  have he : b.biUnion id = univ.filter fun i => v i ∈ s := by
    ext i
    simp only [mem_biUnion,id_eq,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨a,ha,hi⟩ => hb.inside a ha i hi,fun hi => (hb.once i hi).exists⟩
  exact (card_biUnion hd).symm.trans ((congrArg Finset.card he).trans
    (sum_card_fiberwise_eq_card_filter univ s v).symm)

/-- Each vertex at cost d has at most d+1 slots. An input cumulant at
cost j has at most j+2 slots. The connected term has at most two more
vertices than its total cost, in every order. -/
theorem degree_bound (hb : Partition v s b) (hj : Joined v b x s)
    (d : V → ℕ) (u : Finset I → ℕ)
    (hv : ∀ y ∈ s, (univ.filter fun i => v i = y).card ≤ d y + 1)
    (hc : ∀ a ∈ b, a.card ≤ u a + 2) :
    s.card ≤ (∑ y ∈ s, d y) + (∑ a ∈ b, u a) + 2 := by
  have ha := connected_size hb hj
  have h₁ := sum_le_sum hv
  have h₂ := sum_le_sum hc
  rw [sum_add_distrib, ← hb.slots, sum_const, smul_eq_mul, mul_one] at h₁
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h₂
  omega

/-- The order bound is a factorization at the level of the connected
row. The scalar z may be zero. No division by a small parameter occurs. -/
theorem row_factor (v : I → V) (w : Finset I → ℂ) (hx : x ∉ s)
    (d : V → ℕ) (u : Finset I → ℕ)
    (hv : ∀ y ∈ insert x s, (univ.filter fun i => v i = y).card ≤ d y + 1)
    (hc : ∀ a, w a ≠ 0 → a.card ≤ u a + 2) (z : ℂ) :
    z^(∑ y ∈ insert x s, d y) *
      CumulantReconstruction.row (moment v (fun a => z^(u a) * w a)) x s =
    z^(s.card-1) * ∑ b ∈ connected v x (insert x s),
      z^((∑ y ∈ insert x s, d y) + (∑ a ∈ b, u a) - (s.card-1)) * weight w b := by
  rw [row_eq_connected _ _ hx,terms,mul_sum,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  unfold weight
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_assoc, ← mul_assoc,
    ← pow_add, ← pow_add]
  by_cases hn : ∀ a ∈ b, w a ≠ 0
  · have hd := degree_bound (mem_connected.mp hb).1 (mem_connected.mp hb).2 d u hv
      (fun a h => hc a (hn a h))
    rw [card_insert_of_notMem hx] at hd
    rw [Nat.add_sub_of_le (by omega : s.card-1 ≤
        (∑ y ∈ insert x s, d y) + ∑ a ∈ b, u a)]
  · push Not at hn
    obtain ⟨a,ha,he⟩ := hn
    rw [prod_eq_zero ha he,mul_zero,mul_zero]

end Mettapedia.ProbabilityTheory.CumulantProducts
