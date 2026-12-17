import Mettapedia.Combinatorics.WitnessRigidity.CornerExtension

/-!
# Adjoining arbitrary ternary affine readings

On the original relation each extra reading takes values in the
two signs. At a rejected point it may vanish, excluding that point
from the Boolean graph.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Corner

open Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Finset ι → Prop}
  {x y a b c u v w z : Finset ι} {L : Finset ι → F} {m d : ℕ}
variable {J : Type*} [Fintype J] [DecidableEq J] {T : J → Finset ι → F}
  {q : Finset (ι ⊕ J)}

def Graph (P : Finset ι → Prop) (T : J → Finset ι → F) (z : Finset (ι ⊕ J)) :=
  P z.toLeft ∧ ∀ j, T j z.toLeft = spin (.inr j) z

def Admissible (P : Finset ι → Prop) (T : J → Finset ι → F) :=
  (∀ j, LinearForm (T j)) ∧ ∀ x, P x → ∀ j, T j x ≠ 0

omit [Fintype ι] [Fintype J] in
theorem left_read : AffineBits F (Finset.toLeft : Finset (ι ⊕ J) → Finset ι) := by
  intro i
  have he (z : Finset (ι ⊕ J)) : bit F i z.toLeft = bit F (.inl i) z := by simp [bit]
  simp_rw [he]
  exact LinearForm.bit F _

omit [Fintype ι] [Fintype J] in
theorem left_spin (i : ι) (z : Finset (ι ⊕ J)) :
    spin i z.toLeft = spin (.inl i) z := by simp [spin]

omit [Fintype ι] [Fintype J] [DecidableEq J] in
theorem coordinates (h : ∀ j, LinearForm (T j)) (i : ι ⊕ J) :
    LinearForm (Sum.elim spin T i) := by
  cases i with
  | inl i => exact spin_linear i
  | inr j => exact h j

omit [Fintype ι] [Fintype J] in
theorem coordinates_iff :
    (∀ i, Sum.elim spin T i x = spin i q) ↔ q.toLeft = x ∧ ∀ j, T j x = spin (.inr j) q := by
  refine ⟨fun h => ⟨spin_ext (fun i => (left_spin i q).trans (h (.inl i)).symm),
    fun j => h (.inr j)⟩,?_⟩
  rintro ⟨rfl,e⟩ (i|j)
  · exact left_spin i q
  exact e j

theorem graph_point (ok : ∀ j, T j x ≠ 0) :
    ∃ z, ∀ i, Sum.elim spin T i x = spin i z := by
  let v (i) := Sum.elim spin T i x
  have h (i) : v i ≠ 0 := by
    cases i with
    | inl i => exact spin_ne i x
    | inr j => exact ok j
  exact ⟨word v,fun i => (spin_word h i).symm⟩

theorem Admissible.extension (h : Admissible P T) :
    Extension P (Graph P T) Finset.toLeft (Sum.elim spin T) := by
  refine ⟨left_read,coordinates h.1,fun z hz => coordinates_iff.mpr ⟨rfl,hz.2⟩,?_⟩
  intro s
  constructor
  · intro hs
    obtain ⟨z,e⟩ := graph_point (h.2 s hs)
    obtain ⟨rfl,g⟩ := coordinates_iff.mp e
    exact ⟨z,⟨hs,g⟩,e⟩
  rintro ⟨z,hz,e⟩
  rw [← (coordinates_iff.mp e).1]
  exact hz.1

theorem Admissible.live (h : Admissible P T) (hx : Hull P x) (ok : ∀ j, T j x ≠ 0) :
    ∃ z, z.toLeft = x ∧ Hull (Graph P T) z := by
  obtain ⟨z,e⟩ := graph_point ok
  refine ⟨z,(coordinates_iff.mp e).1,?_⟩
  intro L hL zero
  obtain ⟨M,hM,g⟩ := substitute hL (coordinates h.1)
  rw [← g _ _ e]
  apply hx M hM
  intro s hs
  obtain ⟨w,hw,eq⟩ := (h.extension.exact _).mp hs
  rw [g _ _ eq,zero _ hw]

theorem Admissible.corner (h : Admissible P T) (b : AtPoint (Graph P T) q) :
    AtPoint P q.toLeft ∧ ∀ j, T j q.toLeft ≠ 0 := by
  have e := h.extension
  have hs := b.hull
  refine ⟨⟨e.reject hs b.1,?_⟩,fun j => ?_⟩
  · obtain ⟨_,i,j,k,hi,hj,hk,r⟩ := b
    exact ⟨_,_,_,hi.1,hj.1,hk.1,fun a => r.apply ((spin_linear a).comp e.read)⟩
  have eq : T j q.toLeft = spin (.inr j) q := (e.hull hs).2 (.inr j)
  rw [eq]
  exact spin_ne _ _

/-- The converse uses at most one new coordinate per original corner.
Take, for each corner, a reading which kills it but spares the hole x. -/
theorem obstruction (bad : ¬ Stable P) :
    ∃ T : {y // AtPoint P y} → Finset ι → F, Admissible P T ∧
      ¬ Closed (Graph P T) ∧ ∀ z, ¬ AtPoint (Graph P T) z := by
  classical
  unfold Stable at bad
  push Not at bad
  obtain ⟨x,hx,bx,kill⟩ := bad
  have sources (j : {y // AtPoint P y}) :
      ∃ L : Finset ι → F, LinearForm L ∧ (∀ y, P y → L y ≠ 0) ∧ L x ≠ 0 ∧ L j = 0 := by
    have e := kill j j.property
    unfold Survives at e
    push Not at e
    exact e
  choose T lin ok live hit using sources
  have h : Admissible P T := ⟨lin,fun y hy j => ok j y hy⟩
  refine ⟨T,h,?_,?_⟩
  · obtain ⟨z,rfl,good⟩ := h.live hx live
    exact fun closed => bx (closed z good).1
  intro z b
  obtain ⟨c,u⟩ := h.corner b
  exact u ⟨_,c⟩ (hit ⟨_,c⟩)

universe u

/-- Stability is exactly closedness being detected by corners on
every finite graph of admissible affine readings. -/
theorem stable_iff {I : Type u} [Fintype I] [DecidableEq I] {S : Finset I → Prop} :
    Stable S ↔ ∀ (J : Type u) [Fintype J] [DecidableEq J] (T : J → Finset I → F),
      Admissible S T → (Closed (Graph S T) ↔ ∀ z, ¬ AtPoint (Graph S T) z) := by
  classical
  refine ⟨fun h _ _ _ _ e => (e.extension.stable h).closed_iff,?_⟩
  intro g
  by_contra bad
  obtain ⟨T,h,a,b⟩ := obstruction bad
  exact a ((g _ T h).mpr b)

end Corner

end Mettapedia.Combinatorics.WitnessRigidity
