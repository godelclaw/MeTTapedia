import MettapediaFourColor.LocalConflict
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Optional edges, deficiency and simultaneous exposure

For fixed signs every legal matching is the disjoint union of the
mandatory edges and an ordinary matching on loose vertices. Restricting
the latter matching to a common set gives the exact price of a change.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G M : SimpleGraph V} {p q : V → F2} {U T : Finset V}

def size (M : SimpleGraph V) := M.edgeFinset.card

theorem count (h : PairingChange G M) :
    rank M + 2 * size M = Fintype.card V := by
  have d (v : V) : M.degree v = if Free M v then 0 else 1 := by
    rw [← card_neighborFinset_eq_degree]
    by_cases f : Free M v
    · rw [ite_eq_left_iff.mpr (fun k => (k f).elim),Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      exact fun _ e => f _ ((M.mem_neighborFinset _ _).mp e)
    obtain ⟨x,e⟩ := not_forall_not.mp f
    rw [ite_eq_right_iff.mpr (fun k => (f k).elim),Finset.card_eq_one]
    refine ⟨x,?_⟩
    ext y
    rw [mem_neighborFinset,Finset.mem_singleton]
    exact ⟨fun a => h.unique a e,fun z => z.symm ▸ e⟩
  unfold rank size
  rw [← M.sum_degrees_eq_twice_card_edges]
  have k : ∑ v, M.degree v = (Finset.univ.filter (fun v => ¬Free M v)).card := by
    calc
      _ = ∑ v, (if ¬Free M v then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro v _
        exact (d v).trans (by simp)
      _ = _ := by rw [← Finset.sum_filter]; simp
  refine Eq.trans (congrArg (fun z => (Finset.univ.filter (Free M)).card + z) ?_)
    ((Finset.card_filter_add_card_filter_not (s := Finset.univ) (Free M)).trans Finset.card_univ)
  refine Eq.trans ?_ k
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  exact Subsingleton.elim _ _

def Inside (G : SimpleGraph V) (U : Finset V) (M : SimpleGraph V) :=
  PairingChange G M ∧ ∀ ⦃x y⦄, M.Adj x y → x ∈ U

theorem attain (G : SimpleGraph V) (U : Finset V) :
    ∃ B, Inside G U B ∧ ∀ A, Inside G U A → size A ≤ size B := by
  let L := Finset.univ.filter (Inside G U)
  have f : Inside G U ⊥ := ⟨⟨bot_le,fun _ _ _ a => a.elim⟩,fun _ _ e => e.elim⟩
  obtain ⟨B,h,k⟩ := L.exists_max_image size ⟨⊥,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩⟩
  exact ⟨B,(Finset.mem_filter.mp h).2,fun A a => k A (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,a⟩)⟩

def optimum (G : SimpleGraph V) (U : Finset V) := (attain G U).choose

def capacity (G : SimpleGraph V) (U : Finset V) := size (optimum G U)

theorem inside (G : SimpleGraph V) (U : Finset V) : Inside G U (optimum G U) :=
  (attain G U).choose_spec.1

theorem at_most (h : Inside G U M) : size M ≤ capacity G U :=
  (attain G U).choose_spec.2 M h

theorem mono (h : U ⊆ T) : capacity G U ≤ capacity G T :=
  at_most (M := optimum G U) ⟨(inside G U).1,fun _ _ e => h ((inside G U).2 e)⟩

theorem avail {x : V} : x ∈ loose G p ↔ Free (req G p) x := by simp [loose,req]

theorem add (h : Good G p) (a : Inside G (loose G p) M) :
    State G (req G p ⊔ M) p := by
  constructor
  · exact sup_le h.sub a.1.sub
  · rintro x y z (k|k) (l|l)
    · exact h.unique k l
    · exact (avail.mp (a.2 l) _ k).elim
    · exact (avail.mp (a.2 k) _ l).elim
    · exact a.1.unique k l
  exact fun _ _ e n u => n (.inl ⟨e,u⟩)

theorem optional (h : State G M p) :
    Inside G (loose G p) (M \ req G p) := by
  refine ⟨⟨sdiff_le.trans h.sub,fun _ _ _ a b => h.unique a.1 b.1⟩,?_⟩
  rintro x y ⟨e,n⟩
  exact avail.mpr fun z a => n ((h.unique (forced h a) e) ▸ a)

theorem sum (a : Inside G (loose G p) M) :
    size (req G p ⊔ M) = size (req G p) + size M := by
  have d : Disjoint (req G p).edgeFinset M.edgeFinset := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ h k
    exact avail.mp (a.2 (mem_edgeFinset.mp k)) _ (mem_edgeFinset.mp h)
  unfold size
  refine Eq.trans ?_ (Finset.card_union_of_disjoint d)
  congr 1
  ext ⟨i,j⟩
  simp

theorem split (h : State G M p) :
    size M = size (req G p) + size (M \ req G p) := by
  rw [← sum (optional h),sup_sdiff_cancel_right (forced h)]

def best (G : SimpleGraph V) (p : V → F2) :=
  req G p ⊔ optimum G (loose G p)

def deficit (G : SimpleGraph V) (p : V → F2) := rank (best G p)

theorem best_legal (h : Good G p) : State G (best G p) p := add h (inside _ _)

theorem best_size (G : SimpleGraph V) (p : V → F2) :
    size (best G p) = size (req G p) + capacity G (loose G p) := sum (inside _ _)

theorem minimum (h : State G M p) : deficit G p ≤ rank M := by
  have a := count (G := G) (M := M) ⟨h.sub,h.unique⟩
  have b := best_legal (good h)
  have c := count (G := G) (M := best G p) ⟨b.sub,b.unique⟩
  rw [best_size] at c
  rw [split h] at a
  unfold deficit
  have := at_most (optional h)
  omega

theorem formula (h : Good G p) :
    deficit G p + 2 * capacity G (loose G p) = (loose G p).card := by
  have k := count h
  have b := best_legal h
  have c := count (G := G) (M := best G p) ⟨b.sub,b.unique⟩
  rw [best_size] at c
  change (loose G p).card + _ = _ at k
  unfold deficit
  omega

theorem jointly_free (h : Good G p) (X : Finset V) (sub : X ⊆ loose G p) :
    (∃ M, State G M p ∧ rank M = deficit G p ∧ ∀ x ∈ X, Free M x) ↔
      capacity G (loose G p \ X) = capacity G (loose G p) := by
  have c := formula h
  have d := count h
  change (loose G p).card + _ = _ at d
  constructor
  · rintro ⟨M,s,k,f⟩
    have e : Inside G (loose G p \ X) (M \ req G p) :=
      ⟨(optional s).1,fun x _ m => Finset.mem_sdiff.mpr
        ⟨(optional s).2 m,fun u => f x u _ m.1⟩⟩
    have t := count (G := G) (M := M) ⟨s.sub,s.unique⟩
    rw [split s] at t
    have := at_most e
    exact le_antisymm (mono Finset.sdiff_subset) (by omega)
  intro k
  let B := optimum G (loose G p \ X)
  have a := inside G (loose G p \ X)
  have b : Inside G (loose G p) B :=
    ⟨a.1,fun _ _ m => (Finset.mem_sdiff.mp (a.2 m)).1⟩
  have s := add h b
  refine ⟨_,s,?_,?_⟩
  · have t := count (G := G) (M := req G p ⊔ B) ⟨s.sub,s.unique⟩
    rw [sum b] at t
    change size B = _ at k
    omega
  rintro x z y (m|m)
  · exact avail.mp (sub z) y m
  exact (Finset.mem_sdiff.mp (a.2 m)).2 z

end
end FourColor.Augment.Local
