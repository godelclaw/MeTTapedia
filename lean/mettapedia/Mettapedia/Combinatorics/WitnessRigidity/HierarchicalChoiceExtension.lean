import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceOmission

/-!
# All safe sets of omissions extend to whole legal graphs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}

variable {U : Set (X × Y)} {g : Y → X} {f : X → Y}


def Partial (d : X → X → P) (e : Y → Y → P) (U : Set (X × Y)) :=
  ∀ x y, (x,y) ∈ U → ∀ u v, (u,v) ∈ U → y = v ∨ (x ≠ u ∧ e y v ≤ d x u)

theorem split_dual (hd : Sym d) (he : Sym e) (hw : Cuts d e)
    {x u : X} {y v : Y} (hn : y ≠ v) (hh : x = u ∨ d x u < e y v) :
    ∃ g, Dual d e g ∧ g y = x ∧ g v = u := by
  by_cases hx : x = u
  · exact ⟨fun _ => x,fun _ _ => Or.inl rfl,rfl,hx⟩
  let r := Fits e (d x u)
  have hc : Chain r := hw.answers _ _ hx
  have hr {p q} (h : r p q) : r q p :=
    h.imp Eq.symm fun k => (he q p).trans_le k
  have hy : r y y := Or.inl rfl
  have hv : ¬ r y v := fun h => (hh.resolve_left hx).not_ge (h.resolve_left hn)
  refine ⟨fun w => if r y w then x else u,?_,ite_eq_left hy,ite_eq_right hv⟩
  intro p q
  by_cases hp : r y p <;> by_cases hq : r y q <;> simp only [hp,hq,↓reduceIte]
  · exact Or.inl trivial
  · exact Or.inr (lt_of_not_ge fun h => hq (hc y p q hp (Or.inr h)))
  · rw [hd u x]
    exact Or.inr (lt_of_not_ge fun h => hp (hc y q p hq (hr (Or.inr h))))
  exact Or.inl trivial

theorem pair_test (hd : Sym d) (he : Sym e) (hw : Cuts d e) (h : Sparse d e U) :
    Partial d e U := by
  intro x y hy u v hv
  by_cases hn : y = v
  · exact Or.inl hn
  by_contra hk
  have hh : x = u ∨ d x u < e y v := by
    by_cases hx : x = u
    · exact Or.inl hx
    exact Or.inr (lt_of_not_ge fun hl => hk (Or.inr ⟨hx,hl⟩))
  obtain ⟨g,hg,hx,hu⟩ := split_dual hd he hw hn hh
  exact hn (h g hg y v (by rwa [hx]) (by rwa [hu]))

theorem extend [Finite Y] [Nonempty Y] (hd : Sym d) (he : Sym e) (hw : Cuts d e)
    (hu : Partial d e U) :
    ∃ f, Legal d e f ∧ ∀ x y, (x,y) ∈ U → f x = y := by
  let R (x : X) (y : Y) := ∀ v, (x,v) ∈ U → y = v
  rcases dichotomy hd he hw R with ⟨f,hf,hl⟩|⟨g,hg,hb⟩
  · exact ⟨f,hl,hf⟩
  have h (y) : ∃ v, (g y,v) ∈ U ∧ y ≠ v := by simpa [R] using hg y
  choose v hv hn using h
  have hc (y z) : v y = v z ∨ e (v y) (v z) < e y z := by
    rcases hu _ _ (hv y) _ _ (hv z) with he|⟨hne,hl⟩
    · exact Or.inl he
    exact Or.inr (hl.trans_lt ((hb y z).resolve_left hne))
  obtain ⟨y,hh,_⟩ := unique_crossing hc
  exact (hn y hh.symm).elim

theorem graph_sparse (hl : Legal d e f) (hf : ∀ x y, (x,y) ∈ U → f x = y) :
    Sparse d e U := by
  intro g hg y v hy hv
  have hy' := hf _ _ hy
  have hv' := hf _ _ hv
  rcases hl (g y) (g v) with hh|hh
  · exact (hy'.symm.trans hh).trans hv'
  rw [hy',hv'] at hh
  exact (hy'.symm.trans (congrArg f ((hg y v).resolve_right (not_lt.mpr hh)))).trans hv'

theorem omission_graph [Finite Y] [Nonempty Y] (hd : Sym d) (he : Sym e) (hw : Cuts d e) :
    Omit d e U ↔ ∃ f, Legal d e f ∧ ∀ x y, (x,y) ∈ U → f x = y := by
  rw [omit_iff hd he hw]
  exact ⟨fun h => extend hd he hw (pair_test hd he hw h),
    fun ⟨_,hl,hf⟩ => graph_sparse hl hf⟩

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
