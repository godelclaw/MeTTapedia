import MettapediaFourColor.LocalPortBendWheel

/-!
# Counting the unchanged neighbours of a pivot

Three neighbours in each layer must remain in place. In
particular a pentagon cannot be the only forward change,
and a heptagon permits at most one reverse change next to it.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}

variable {x y k w s t : W} {a : Bool} {d : W → F2} {r : Fin 3 → W}

variable {u m o l : W}

variable {n : ℕ} [NeZero n] {v : Fin n → W}

def slots (v : Fin n → W) (b c : W → F2) (a : Bool) :=
  Finset.univ.filter fun i => b (v i) = code a ∧ c (v i) = code a

abbrev changes (v : Fin n → W) (b c : W → F2) :=
  Finset.univ.filter fun i => b (v i) ≠ c (v i)

theorem Pivot.three (h : Pivot H z a b c x) (disk : Divides H z) (wheel : Wheel H x v) :
    3 ≤ (slots v b c a).card := by
  let S := slots v b c a
  let e := Fintype.equivFin (↥S)
  let t (j) := v (e.symm j).val
  have split := apart disk h.after
  rw [Bool.not_not] at split
  have tag (i) : b (ends z a i) = b x ∧ c (ends z a i) = b x := by
    rw [h.bx,read h.before.2.1,read h.after.2.1]
    exact ⟨rfl,rfl⟩
  have stay (i) (eq : b i = b x) (ne : i ≠ x) : c i = b x :=
    (h.stay i ne (eq.trans h.bx)).trans h.bx.symm
  have cover (i) (adj : H.Adj x i) (eq : b i = b x) : ∃ j, t j = i := by
    obtain ⟨j,rfl⟩ := wheel.cover _ adj
    have mem : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,eq.trans h.bx,h.stay _ adj.ne.symm (eq.trans h.bx)⟩
    exact ⟨e ⟨j,mem⟩,by simp [t]⟩
  obtain ⟨_,inj,_⟩ := assign (span h.before) split tag stay t cover
  simpa [S] using Fintype.card_le_of_injective _ inj

omit [NeZero n] in
theorem budget (v : Fin n → W) (a : Bool) (b c : W → F2) :
    (slots v b c a).card + (slots v c b (!a)).card + (changes v b c).card ≤ n := by
  let s := slots v b c a
  let t := slots v c b (!a)
  have st : Disjoint s t := by
    refine Finset.disjoint_left.mpr fun i f g => ?_
    exact distinct a ((Finset.mem_filter.mp f).2.1.symm.trans (Finset.mem_filter.mp g).2.2)
  have sep : Disjoint (s ∪ t) (changes v b c) := by
    refine Finset.disjoint_left.mpr fun i f g => (Finset.mem_filter.mp g).2 ?_
    rcases Finset.mem_union.mp f with d | d
    · obtain ⟨_,e,r⟩ := Finset.mem_filter.mp d
      exact e.trans r.symm
    obtain ⟨_,e,r⟩ := Finset.mem_filter.mp d
    exact r.trans e.symm
  have card := Finset.card_le_univ ((s ∪ t) ∪ changes v b c)
  rw [Finset.card_union_of_disjoint sep,Finset.card_union_of_disjoint st,Fintype.card_fin] at card
  exact card

theorem Pivot.bound (h : Pivot H z a b c x) (disk : Divides H z) (wheel : Wheel H x v) :
    6 + (changes v b c).card ≤ n := by
  have := budget (v := v) (a := a) (b := b) (c := c)
  have L := h.three disk wheel
  have R := h.rev.three disk wheel
  omega

theorem Pivot.exchange (h : Pivot H z a b c x) (disk : Divides H z) (wheel : Wheel H x v)
    (size : n ≤ 7) (adj : H.Adj x y) (diff : b y ≠ c y) : Swap H z a b c x y := by
  have by' := (bits a (b y)).resolve_left (fun f => diff
    (f.trans (h.stay y adj.ne.symm f).symm))
  have cy := (bits a (c y)).resolve_right (fun k => diff (by'.trans k.symm))
  refine ⟨h,by',cy,?_⟩
  intro i e ne
  by_contra changed
  have cap : (changes v b c).card ≤ 1 := by have := h.bound disk wheel; omega
  obtain ⟨j,rfl⟩ := wheel.cover _ e
  obtain ⟨k,rfl⟩ := wheel.cover _ adj
  apply ne
  exact congrArg v (Finset.card_le_one.mp cap j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,changed⟩) k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,diff⟩))


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
