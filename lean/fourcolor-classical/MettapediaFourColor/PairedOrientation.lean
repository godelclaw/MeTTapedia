import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-!
# Orienting the tip edges of paired triangles

An edge label is a pair of triangles. Labels remain distinct even if
their endpoints coincide with those of another pair. A head tells
which tip receives the negative sign. Hall's theorem assigns labels
to distinct slots at their tips, giving an integral orientation.
-/
namespace FourColor.PairedOrientation

open Finset
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  (x y : I → V) (b : V → ℕ)

/-- Counts include every parallel occurrence. -/
def internal (u : Finset V) : Finset I :=
  univ.filter fun i => x i ∈ u ∧ y i ∈ u

def load (head : I → V) (v : V) : ℕ := (univ.filter fun i => head i = v).card

def Feasible : Prop :=
  (∑ v, b v) = Fintype.card I ∧
  ∀ u : Finset V, (internal x y u).card ≤ ∑ v ∈ u, b v

def Oriented (head : I → V) : Prop :=
  (∀ i, head i = x i ∨ head i = y i) ∧ ∀ v, load head v = b v

theorem necessary {head : I → V} (h : Oriented x y b head) : Feasible x y b := by
  have count (u : Finset V) :
      ∑ v ∈ u, b v = (univ.filter fun i => head i ∈ u).card := by
    rw [← sum_card_fiberwise_eq_card_filter]
    exact sum_congr rfl fun v _ => (h.2 v).symm
  constructor
  · rw [count]; simp
  intro u
  rw [count]
  apply card_le_card
  intro i hi
  obtain ⟨hu,hx,hy⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hu,?_⟩
  rcases h.1 i with e|e
  · rwa [e]
  · rwa [e]

private abbrev Slot := Σ v, Fin (b v)

private def slots (u : Finset V) : Finset (Slot b) :=
  u.sigma fun v => (univ : Finset (Fin (b v)))

omit [Fintype V] [DecidableEq V] in
private theorem count_slots (u : Finset V) :
    (slots b u).card = ∑ v ∈ u, b v := by
  simp [slots]

omit [Fintype V] [DecidableEq V] in
private theorem member (u : Finset V) (s : Slot b) :
    s ∈ slots b u ↔ s.1 ∈ u := by simp [slots]

theorem sufficient (h : Feasible x y b) : ∃ head, Oriented x y b head := by
  classical
  let choices (i : I) := slots b {x i,y i}
  have hall (a : Finset I) : a.card ≤ (a.biUnion choices).card := by
    let u := a.image x ∪ a.image y
    have inside : a ⊆ internal x y u := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, mem_union_left _ (mem_image_of_mem x hi),
        mem_union_right _ (mem_image_of_mem y hi)⟩
    refine (card_le_card inside).trans ((h.2 u).trans ?_)
    rw [← count_slots]
    apply card_le_card
    intro s hs
    rcases mem_union.mp ((member b u s).mp hs) with left|right
    · obtain ⟨i,hi,he⟩ := mem_image.mp left
      exact mem_biUnion.mpr ⟨i,hi,(member b _ _).mpr (by simp [he])⟩
    · obtain ⟨i,hi,he⟩ := mem_image.mp right
      exact mem_biUnion.mpr ⟨i,hi,(member b _ _).mpr (by simp [he])⟩
  obtain ⟨f,inj,valid⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    exact ⟨inj, by simp [Slot, Fintype.card_sigma,h.1]⟩
  refine ⟨fun i => (f i).1,?_,?_⟩
  · intro i
    simpa using (member b {x i,y i} (f i)).mp (valid i)
  intro v
  have eq : load (fun i => (f i).1) v = (slots b {v}).card := by
    unfold load
    apply Finset.card_equiv (Equiv.ofBijective f bij)
    intro i
    simp [member, Equiv.ofBijective_apply]
  rw [eq,count_slots,sum_singleton]

theorem criterion : (∃ head, Oriented x y b head) ↔ Feasible x y b :=
  ⟨fun ⟨_,h⟩ => necessary x y b h, sufficient x y b⟩

/-- At each vertex c counts the negative incidences already fixed by
shared edges and negative singletons. Truncation cannot conceal a deficit. -/
theorem quota (c k : V → ℕ) :
    (∃ head : I → V, (∀ i, head i = x i ∨ head i = y i) ∧
      ∀ v, c v + load head v = k v) ↔
    (∀ v, c v ≤ k v) ∧ Feasible x y (fun v => k v - c v) := by
  constructor
  · rintro ⟨head,tip,exactCount⟩
    refine ⟨fun v => by have := exactCount v; omega,
      necessary _ _ _ (head := head) ⟨tip,?_⟩⟩
    intro v
    have := exactCount v
    change load head v = k v - c v
    omega
  · rintro ⟨enough,cut⟩
    obtain ⟨head,tip,amount⟩ := sufficient _ _ _ cut
    exact ⟨head,tip,fun v => by rw [amount]; exact Nat.add_sub_of_le (enough v)⟩

end
end FourColor.PairedOrientation
