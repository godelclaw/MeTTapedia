import MettapediaFourColor.LocalCrownPeak
import MettapediaFourColor.LocalCrownSchedules

/-!
# Sharp step sizes from every maximum cut of the cyclic covers

The obstruction to smaller steps persists under unlimited repetitions,
including free changes of signs. All three histories lead to the same
specified terminal matching and the same signs on its complement.
-/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {a b d : Actual G} {p : Policy}

theorem Travels.replace (t : Travels p a b) (drop : value b < value a)
    (e : d.val.1 = a.val.1) : Travels p d b := by
  have v : value d = value a := congrArg rank e
  rcases Relation.ReflTransGen.cases_head t with eq|⟨c,h,k⟩
  · exact (drop.ne (Prod.mk.inj eq).2.symm).elim
  obtain ⟨⟨g,i,j⟩,s⟩ := h
  refine Relation.ReflTransGen.head ?_ k
  change Leg (p.region G) a c.1 at g
  have u : Leg (p.region G) d c.1 := by unfold Leg; rw [e]; exact g
  refine ⟨⟨u,?_,?_⟩,?_⟩
  · change c.2 = min (value d) _
    rw [v]
    exact i
  · change value c.1 ≤ value d + _
    rw [v]
    exact j
  · change _ → value c.1 < value d
    rw [v]
    exact s

omit [Fintype V] in
theorem frozen {ok : Region V} (h : Walk ok a b)
    (empty : ∀ E, ok E → ∀ x y, G.Adj x y → s(x, y) ∉ E) :
    a.val.1 = b.val.1 := by
  induction h with
  | refl => rfl
  | @tail x y _ k ih =>
    rw [ih]
    obtain ⟨E,o,r⟩ := k
    ext i j
    exact ⟨fun l => Classical.byContradiction fun n =>
      empty E o _ _ (x.property.sub l) (r i j (.inl ⟨l,n⟩)),
      fun l => Classical.byContradiction fun n =>
      empty E o _ _ (y.property.sub l) (r i j (.inr ⟨l,n⟩))⟩

end

variable {I : Type} (σ : Equiv.Perm I)

abbrev opening := select σ (fun _ => start)
abbrev finalState := select σ (fun _ => finish)

theorem opening_eq : (opening σ).val.1 = req (graph σ) initial := by
  have m : ∀ x, start.val.mate x ≠ x → start.val.sign x = start.val.sign (start.val.mate x) :=
    by decide +kernel
  refine le_antisymm ?_ (forced (opening σ).property)
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  refine ⟨(opening σ).property.sub h,?_⟩
  change start.val.sign x = start.val.sign y
  have e : start.val.mate x = y := h.2.2
  exact e ▸ m x (fun u => h.2.1 (u.symm.trans e))

variable [Fintype I]

theorem opening_rank : value (opening σ) = Fintype.card I * 26 := by
  rw [opening,additive]
  simp only [initial_cost,Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem terminal : value (finalState σ) = 0 := by
  rw [finalState,additive]
  simp only [done,Finset.sum_const_zero]

variable [Nonempty I] {u v : Actual (graph σ)} {q : I × X → F2}

omit [Nonempty I] in
theorem total [DecidableEq I] (g : Geometry (graph σ)) (p : Peak (graph σ) q)
    (a : u.val.1 = req (graph σ) q) (b : value v = 0) :
    size (u.val.1 \ v.val.1) = 4 * Fintype.card I ∧
    size (v.val.1 \ u.val.1) = 17 * Fintype.card I := by
  have t := (single_side σ).turnover ((initial_peak σ).stable g) g v.property b
  rw [initial_size] at t
  have d := delta (req (graph σ) initial) v.val.1
  have c := count (G := graph σ) (M := v.val.1) ⟨v.property.sub,v.property.unique⟩
  rw [Fintype.card_prod,Fintype.card_fin] at c
  rw [initial_size] at d
  rw [a,unique σ p]
  unfold value at b
  omega

theorem sharp [DecidableEq I] (g : Geometry (graph σ)) (p : Peak (graph σ) q)
    (a : u.val.1 = req (graph σ) q) (b : value v = 0) :
    ¬StrictPath (Width 2) u v ∧ ¬StrictPath (Radius (graph σ) 1) u v ∧
    ¬NeutralPath (Width 1) u v ∧ ¬Walk (Width 0) u v ∧ ¬Walk (Radius (graph σ) 0) u v := by
  have n : ¬u.val.1 ≤ v.val.1 := by
    intro k
    rw [a,unique σ p] at k
    have d := (single_side σ).residual ((initial_peak σ).stable g) g v.property k
    rw [initial_size] at d
    have := Fintype.card_pos (α := I)
    unfold value at b
    omega
  refine ⟨fun h => n h.keep,fun h => n (h.star g).keep,fun h => n h.keep,
    fun h => n (frozen h ?_).le,fun h => n (frozen h ?_).le⟩
  · intro E k i j _ r
    exact (Nat.not_lt_of_ge k) (Finset.card_pos.mpr ⟨_,r⟩)
  · rintro E ⟨c,w⟩ i j e r
    obtain ⟨x,y⟩ := w _ _ r
    exact e.ne ((g.conn.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero x)).symm.trans
      (g.conn.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero y)))

theorem schedules (p : Peak (graph σ) q) (a : u.val.1 = req (graph σ) q) :
    StrictPath (strictPolicy.region (graph σ)) u (finalState σ) ∧
    NeutralPath (neutralPolicy.region (graph σ)) u (finalState σ) ∧
    Buffered (singlePolicy.region (graph σ)) 1 u (finalState σ) := by
  have e : u.val.1 = (opening σ).val.1 := by rw [opening_eq,a,unique σ p]
  have lt : value (finalState σ) < value (opening σ) := by
    rw [opening_rank,terminal]
    exact Nat.mul_pos Fintype.card_pos (by decide)
  exact ⟨((around σ strictTour).replace lt e).strict rfl,
    neutral_iff.mpr ((around σ neutralTour).replace lt e).paid,
    ((around σ singleTour).replace lt e).paid⟩

end
end FourColor.Augment.Local.Crown
