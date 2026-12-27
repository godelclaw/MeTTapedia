import Mettapedia.Combinatorics.WitnessRigidity.LatticePackingPrimal

/-!
# Weighted packing equals minimum cover in an ordered family

The construction stays in the original ordered additive group. Its support is
linearly ordered, and every element has a resource missing from all later ones.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
open Finset
open scoped Classical

variable {X V M : Type*} [Lattice X] [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

structure Stair (t : Finset X) (d : X → Finset V) : Prop where
  chain : ∀ x ∈ t, ∀ y ∈ t, x ≤ y ∨ y ≤ x
  lastUse : ∀ x ∈ t, ∃ v ∈ d x, ∀ y ∈ t, x < y → v ∉ d y

variable {s t : Finset X} {d : X → Finset V} {u : V} {a : X}

theorem Stair.prepend (h : Stair t d) (hu : u ∈ d a) (ht : t ⊆ avoid s d u)
    (ha : ∀ y ∈ s, a ≤ y) : Stair (insert a t) d := by
  have ha' : ∀ y ∈ t, a ≤ y := fun y hy => ha y (mem_avoid.mp (ht hy)).1
  constructor
  · intro x hx y hy
    rcases mem_insert.mp hx with ex|tx <;> rcases mem_insert.mp hy with ey|ty
    · rw [ex,ey]; exact .inl le_rfl
    · rw [ex]; exact .inl (ha' y ty)
    · rw [ey]; exact .inr (ha' x tx)
    · exact h.chain x tx y ty
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨u,hu,fun _ hy hl =>
        (mem_avoid.mp (ht ((mem_insert.mp hy).resolve_left hl.ne'))).2⟩
    obtain ⟨v,hv,hl⟩ := h.lastUse x hx
    refine ⟨v,hv,fun y hy hxy => hl y ?_ hxy⟩
    exact (mem_insert.mp hy).resolve_left fun he => (ha' x hx).not_gt (he ▸ hxy)

/-- Lower observations stable under joining two acceptable outcomes. -/
structure IdealTest (P : X → Prop) : Prop where
  down : ∀ {x y}, x ≤ y → P y → P x
  join : ∀ {x y}, P x → P y → P (x ⊔ y)

theorem Closed.test (h : Closed s) {P : X → Prop} (ht : IdealTest P) :
    Closed (s.filter P) := by
  constructor
  · intro x hx y hy
    exact mem_filter.mpr ⟨h.lower _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1,
      ht.down inf_le_left (mem_filter.mp hx).2⟩
  · intro x hx y hy
    exact mem_filter.mpr ⟨h.upper _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1,
      ht.join (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩

/-- A single packing attains the best possible mass for every ideal.
Each observed value comes with its own irredundant cover. -/
theorem simultaneous (hs : Closed s) (hd : Compatible d) (he : ∀ x ∈ s, (d x).Nonempty)
    (b : V → M) (hb : ∀ v, 0 ≤ b v) :
    ∃ (t : Finset X) (w : X → M), Packing s d b t w ∧ Stair t d ∧
      ∀ P : X → Prop, IdealTest P → ∃ c : Finset V,
        Irredundant (s.filter P) d c ∧ ∑ x ∈ t with P x, w x = ∑ v ∈ c, b v := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      exact ⟨∅,fun _ => 0,⟨by simp,by simp,by simpa [usage] using hb⟩,
        ⟨by simp,by simp⟩,fun _ _ => ⟨∅,⟨by simp [Hits],by simp⟩,by simp⟩⟩
    obtain ⟨a,has,ha⟩ := hs.bottom h
    obtain ⟨u,hu,hu'⟩ := exists_min_image (d a) b (he a has)
    obtain ⟨t,w,hp,hst,cert⟩ := ih (avoid s d u) (avoid_lt has hu)
      (hs.avoid hd u) (fun x hx => he x (mem_avoid.mp hx).1)
      (debit b (d a) (b u)) (debit_nn hb hu')
    have hat : a ∉ t := fun hh => (mem_avoid.mp (hp.inside hh)).2 hu
    refine ⟨insert a t,pay a (b u) w,hp.lift has hu (hb u),
      hst.prepend hu hp.inside ha,?_⟩
    intro P ht
    by_cases pa : P a
    · obtain ⟨c,hc,heq⟩ := cert P ht
      have hh : (avoid s d u).filter P = avoid (s.filter P) d u := by
        ext
        simp only [mem_filter,mem_avoid,and_right_comm]
      rw [hh] at hc
      obtain ⟨c',hc',cost⟩ := extend_price (hs.test ht) hd (mem_filter.mpr ⟨has,pa⟩)
        (fun y hy => ha y (mem_filter.mp hy).1) hu hc b
      refine ⟨c',hc',?_⟩
      rw [filter_insert,ite_eq_left pa,pay_sum (fun h => hat (mem_filter.mp h).1),heq,cost]
    · have hnone : ∀ x ∈ s, ¬ P x := fun x hx h => pa (ht.down (ha x hx) h)
      have es : s.filter P = ∅ := filter_eq_empty_iff.mpr hnone
      have et : t.filter P = ∅ :=
        filter_eq_empty_iff.mpr fun x hx => hnone x (mem_avoid.mp (hp.inside hx)).1
      exact ⟨∅,⟨by simp [Hits,es],by simp⟩,by rw [filter_insert,ite_eq_right pa,et]; simp⟩

/-- An optimal primal and dual pair. This works for integral capacities,
real capacities and non-Archimedean ordered additive groups alike. -/
theorem optimal (hs : Closed s) (hd : Compatible d) (he : ∀ x ∈ s, (d x).Nonempty)
    (b : V → M) (hb : ∀ v, 0 ≤ b v) :
    ∃ (t : Finset X) (w : X → M) (c : Finset V),
      Packing s d b t w ∧ Stair t d ∧ Irredundant s d c ∧
        ∑ x ∈ t, w x = ∑ v ∈ c, b v := by
  obtain ⟨t,w,hp,hst,h⟩ := simultaneous hs hd he b hb
  obtain ⟨c,hc,heq⟩ := h (fun _ => True) ⟨fun _ _ => trivial,fun _ _ => trivial⟩
  exact ⟨t,w,c,hp,hst,by simpa using hc,by simpa using heq⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
