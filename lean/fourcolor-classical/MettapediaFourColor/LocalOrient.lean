import MettapediaFourColor.LocalCooling
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Orient a two-factor and read the colour of the incoming edge

Each vertex selects an incident edge, with no repeats. The incidence
count gives Hall and equality of the two populations. In particular
each exceptional vertex can spoil only its one outgoing edge.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] {H : SimpleGraph V}

theorem orient (two : ∀ i, H.degree i = 2) :
    ∃ f : V → Sym2 V, Function.Injective f ∧ (∀ i, f i ∈ H.incidenceFinset i) ∧
      ∀ i j, H.Adj i j → f i = s(i,j) ∨ f j = s(i,j) := by
  classical
  let R (i : V) (e : Sym2 V) := e ∈ H.incidenceFinset i
  have hall (B : Finset V) : B.card ≤
      (Finset.univ.filter fun e => ∃ i ∈ B, R i e).card := by
    let T := Finset.univ.filter fun e => ∃ i ∈ B, R i e
    have low (i) (hi : i ∈ B) : 2 ≤ (T.bipartiteAbove R i).card := by
      rw [← two i, ← H.card_incidenceFinset_eq_degree i]
      exact Finset.card_le_card fun e h => Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,h⟩,h⟩
    have high (e) (_ : e ∈ T) : (B.bipartiteBelow R e).card ≤ 2 := by
      refine (Finset.card_le_card (t := e.toFinset) ?_).trans ?_
      · intro i h
        have a : e ∈ H.incidenceFinset i := (Finset.mem_filter.mp h).2
        exact Sym2.mem_toFinset.mpr ((H.mem_incidenceFinset _ _).mp a).2
      rw [Sym2.card_toFinset]; split <;> decide
    exact Nat.le_of_mul_le_mul_right (Finset.card_mul_le_card_mul R low high) (by decide)
  obtain ⟨f,inj,ok⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  refine ⟨f,inj,ok,?_⟩
  have n := H.sum_degrees_eq_twice_card_edges
  have t : (∑ _ : V, 2 : ℕ) = 2 * H.edgeFinset.card := by
    refine Eq.trans ?_ n
    refine Finset.sum_congr rfl fun i _ => (two i).symm.trans ?_
    apply congrArg Finset.card
    ext; simp
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at t
  have onto := Finset.surjOn_of_injOn_of_card_le (s := Finset.univ) (t := H.edgeFinset) f
    (fun i _ => H.incidenceFinset_subset i (ok i)) inj.injOn
    (by rw [Finset.card_univ]; omega)
  intro i j h
  obtain ⟨x,_,e⟩ := onto (show s(i,j) ∈ H.edgeFinset from mem_edgeFinset.mpr h)
  have a : f x ∈ H.incidenceFinset x := ok x
  have b := ((H.mem_incidenceFinset _ _).mp a).2
  rw [e,Sym2.mem_iff] at b
  rcases b with rfl|rfl
  · exact .inl e
  exact .inr e

theorem signs_of_edges (two : ∀ i, H.degree i = 2)
    (label : Sym2 V → F2) (D : Finset V)
    (ok : ∀ i, i ∉ D → ∀ e f, e ∈ H.incidenceFinset i → f ∈ H.incidenceFinset i →
      label e = label f → e = f) :
    ∃ (q : V → F2) (E : Finset (Sym2 V)), E.card ≤ D.card ∧
      ∀ i j, H.Adj i j → q i = q j → s(i,j) ∈ E := by
  classical
  obtain ⟨f,inj,h,onto⟩ := orient two
  have other (i : V) : ∃ e, (H.incidenceFinset i).erase (f i) = {e} := by
    apply Finset.card_eq_one.mp
    rw [Finset.card_erase_of_mem (h i),card_incidenceFinset_eq_degree,two]
  choose b hb using other
  refine ⟨label ∘ f,D.image b,Finset.card_image_le,?_⟩
  have force (i j : V) (a : H.Adj i j) (e : f j = s(i,j)) (k : label (f i) = label (f j)) :
      s(i,j) ∈ D.image b := by
    have r : f j ∈ H.incidenceFinset i := by rw [e,mem_incidenceFinset,mem_incidenceSet]; exact a
    have ne := inj.ne a.ne
    have bad : i ∈ D := Classical.byContradiction fun n => ne (ok i n _ _ (h i) r k)
    have m := Finset.mem_erase.mpr ⟨ne.symm,r⟩
    rw [hb,Finset.mem_singleton] at m
    exact Finset.mem_image.mpr ⟨i,bad,m.symm.trans e⟩
  intro i j a k
  rcases onto i j a with e|e
  · rw [Sym2.eq_swap]
    exact force j i a.symm (e.trans (Sym2.eq_swap)) k.symm
  exact force i j a e k

end
end FourColor.Augment.Local
