import Mettapedia.Combinatorics.WitnessRigidity.LexChainsSystems

/-!
# Allocating the next coordinate using only visitors to the current point

For every point x choose a balanced family in the second order, indexed
by the sections visiting x. Concatenation is ordered lexicographically.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LexChains
open Finset
open scoped Classical

variable {X Y A B : Type*} {I J : Type} {g : ℕ}

variable [PartialOrder X] [PartialOrder Y] [LinearOrder A] [LinearOrder B]
  [Fintype I] {r : X → A} {s : Y → B} {c : I → A → X}

def ranks (r : X → A) (s : Y → B) (z : X ×ₗ Y) : A ×ₗ B :=
  toLex (r (ofLex z).1, s (ofLex z).2)

theorem ranks_strict (hr : StrictMono r) (hs : StrictMono s) : StrictMono (ranks r s) := by
  intro x y le
  rw [Prod.Lex.lt_iff] at le ⊢
  exact le.imp (fun e => hr e) (fun h => ⟨congrArg r h.1, hs h.2⟩)

namespace Family

variable (h : Family r c) (d : ∀ x, visitors r c x → B → Y)

noncomputable def bundle (h : Family r c) (d : ∀ x, visitors r c x → B → Y)
    (i : I) (z : A ×ₗ B) : X ×ₗ Y :=
  let a := (ofLex z).1
  let e : i ∈ visitors r c (c i a) := mem_visitors.mpr (by rw [h.section_at])
  toLex (c i a, d (c i a) ⟨i,e⟩ (ofLex z).2)

omit [PartialOrder Y] [LinearOrder B] in
theorem apply_bundle {x : X} {i : I} (mem : i ∈ visitors r c x) (b : B) :
    h.bundle d i (toLex (r x, b)) = toLex (x, d x ⟨i, mem⟩ b) := by
  simp only [bundle, ofLex_toLex]
  generalize_proofs p
  revert p
  rw [mem_visitors.mp mem]
  exact fun _ => rfl

theorem bundle_order (valid : ∀ x, Family s (d x)) (i : I) :
    Monotone (h.bundle d i) := by
  intro u v le
  rw [Prod.Lex.le_iff] at le ⊢
  rcases le with lt | ⟨eq, small⟩
  · exact .inl (h.strict i lt)
  right
  simp only [bundle, ofLex_toLex]
  generalize_proofs p q
  revert p q
  rw [eq]
  exact fun _ _ => ⟨rfl, (valid _).order _ small⟩

omit [PartialOrder Y] [LinearOrder B] in
theorem bundle_count (x : X) (y : Y) :
    (visitors (ranks r s) (h.bundle d) (toLex (x,y))).card =
      (visitors s (d x) y).card := by
  symm
  apply card_bij (fun i _ => i.val)
  · intro i hi
    have e := mem_visitors.mp hi
    apply mem_visitors.mpr
    change h.bundle d i.val (toLex (r x, s y)) = toLex (x,y)
    rw [h.apply_bundle d i.property, e]
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro i hi
    have e := mem_visitors.mp hi
    change h.bundle d i (toLex (r x, s y)) = toLex (x,y) at e
    have m : i ∈ visitors r c x := mem_visitors.mpr (congrArg (fun z => (ofLex z).1) e)
    rw [h.apply_bundle d m] at e
    exact ⟨⟨i,m⟩, mem_visitors.mpr (congrArg (fun z => (ofLex z).2) e), rfl⟩

end Family

/-- The same finite collection of chains is balanced at every rank of
the product. The second family need only exist at the visitor counts. -/
theorem Family.product [Fintype Y] (h : Family r c)
    {d : ∀ x, visitors r c x → B → Y} (valid : ∀ x, Family s (d x)) :
    Family (ranks r s) (h.bundle d) := by
  refine ⟨?_, h.bundle_order d valid, ?_⟩
  · intro i z
    apply ofLex.injective
    ext
    · exact h.section_at i _
    · exact (valid _).section_at _ _
  · intro u v eq
    let x := (ofLex u).1
    let y := (ofLex u).2
    let x' := (ofLex v).1
    let y' := (ofLex v).2
    have e : r x = r x' := congrArg (fun z => (ofLex z).1) eq
    have f : s y = s y' := congrArg (fun z => (ofLex z).2) eq
    have sums : ∀ a, ∑ z ∈ level s (s y), (visitors s (d a) z).card =
        (visitors r c a).card := fun a => ((valid a).total _).trans (Fintype.card_coe _)
    change (visitors _ _ (toLex (x,y))).card ≤ (visitors _ _ (toLex (x',y'))).card + 1
    rw [h.bundle_count, h.bundle_count]
    refine compare_rows (level s (s y)) (fun z => (visitors s (d x) z).card)
      (fun z => (visitors s (d x') z).card) ?_ ?_ ?_
      (mem_filter.mpr ⟨mem_univ _, rfl⟩) (mem_filter.mpr ⟨mem_univ _, f.symm⟩)
    · rw [sums, sums]
      exact h.near x x' e
    · exact fun a ha b hb => (valid _).near a b ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    · exact fun a ha b hb => (valid _).near a b ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

theorem System.product [Fintype Y] (hr : System r) (hs : System s) :
    System (ranks r s) := by
  refine ⟨ranks_strict hr.strict hs.strict, fun I _ => ?_⟩
  obtain ⟨c, h⟩ := hr.supply I
  choose d valid using fun x => hs.supply (visitors r c x)
  exact ⟨h.bundle d, h.product valid⟩

end Mettapedia.Combinatorics.WitnessRigidity.LexChains
