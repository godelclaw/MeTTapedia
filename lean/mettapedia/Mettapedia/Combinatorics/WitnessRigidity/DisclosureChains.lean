import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Chain labels on a finite order

A proof of finite Dilworth via Hall. Give each point a distinct successor,
either strictly larger or one of r new endpoints. The only possible deficit
in Hall's condition comes from the minimal elements of the tested subset.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Disclosure
open Finset
variable {α : Type*} {r : ℕ}

private inductive Path (f : α → α ⊕ Fin r) (x : α) : α ⊕ Fin r → Prop where
  | one : Path f x (f x)
  | next {y} : Path f x (.inl y) → Path f x (f y)

variable {f : α → α ⊕ Fin r} {x y : α} {z : α ⊕ Fin r}

private theorem prepend (e : f x = .inl y) (p : Path f y z) : Path f x z := by
  induction p with
  | one => exact .next (e ▸ Path.one)
  | next _ ih => exact .next ih

variable [PartialOrder α]

private theorem below (up : ∀ a b, f a = .inl b → a < b)
    (p : Path f x z) : ∀ b, z = .inl b → x < b := by
  induction p with
  | one => exact up x
  | next _ ih => exact fun b h => lt_trans (ih _ rfl) (up _ b h)

private theorem comparePaths (inj : Function.Injective f)
    (up : ∀ a b, f a = .inl b → a < b) (p : Path f x z) (q : Path f y z) :
    x ≤ y ∨ y ≤ x := by
  induction p with
  | one =>
    generalize h : f x = t at q
    cases q with
    | one => exact .inl (inj h).le
    | next q => exact .inr (below up q _ (congrArg Sum.inl (inj h).symm)).le
  | @next a p ih =>
    generalize h : f a = t at q
    cases q with
    | one => exact .inl (below up p _ (congrArg Sum.inl (inj h))).le
    | @next b q => obtain rfl := inj h; exact ih q

/-- A budget of r chain labels works exactly when it bounds every antichain. -/
theorem chains_iff [Finite α] :
    (∃ c : α → Fin r, ∀ a b, c a = c b → a ≤ b ∨ b ≤ a) ↔
      ∀ s : Finset α, IsAntichain (· ≤ ·) (s : Set α) → s.card ≤ r := by
  classical
  let := Fintype.ofFinite α
  constructor
  · rintro ⟨c,h⟩ s hs
    have hc : Set.InjOn c s := by
      intro a ha b hb e
      by_contra ne
      exact (h a b e).elim (hs ha hb ne) (hs hb ha (Ne.symm ne))
    simpa [card_image_of_injOn hc] using card_le_univ (s.image c)
  intro bound
  let above := fun x : α => univ.filter (x < ·)
  let t := fun x => (above x).disjSum (univ : Finset (Fin r))
  have hall : ∀ s : Finset α, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases h : s.Nonempty
    · let u := s.biUnion above
      have ha : IsAntichain (· ≤ ·) (↑(s \ u) : Set α) := by
        intro a ha b hb ne le
        exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr
          ⟨a,(mem_sdiff.mp ha).1,mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne le ne⟩⟩)
      have sub : u.disjSum (univ : Finset (Fin r)) ⊆ s.biUnion t := by
        intro z hz
        rcases mem_disjSum.mp hz with ⟨b,hb,rfl⟩ | ⟨i,hi,rfl⟩
        · obtain ⟨a,hs,hb⟩ := mem_biUnion.mp hb
          exact mem_biUnion.mpr ⟨a,hs,mem_disjSum.mpr (.inl ⟨b,hb,rfl⟩)⟩
        · obtain ⟨a,hs⟩ := h
          exact mem_biUnion.mpr ⟨a,hs,mem_disjSum.mpr (.inr ⟨i,hi,rfl⟩)⟩
      refine le_trans ?_ (card_le_card sub)
      rw [card_disjSum,card_univ,Fintype.card_fin,add_comm]
      exact (card_sdiff_add_card_inter s u).symm.le.trans
        (Nat.add_le_add (bound _ ha) (card_le_card inter_subset_right))
    · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have up : ∀ a b, f a = .inl b → a < b := by
    intro a b e
    have h := hf a
    simp [e,t,above] at h
    exact h
  have ends : ∀ a, ∃ i, Path f a (.inr i) := by
    intro a
    by_contra bad
    let s := univ.filter (fun x => ¬ ∃ i, Path f x (.inr i))
    obtain ⟨b,hb,maxb⟩ := exists_maximal (s := s) ⟨a,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
    apply (mem_filter.mp hb).2
    cases e : f b with
    | inr i => exact ⟨i, e ▸ Path.one⟩
    | inl c =>
      by_contra no
      have hc : c ∈ s := mem_filter.mpr ⟨mem_univ _,fun ⟨i,p⟩ => no ⟨i,prepend e p⟩⟩
      exact (up b c e).not_ge (maxb hc (up b c e).le)
  choose c hc using ends
  exact ⟨c,fun a b e => comparePaths inj up (hc a) (by rw [e]; exact hc b)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Disclosure
