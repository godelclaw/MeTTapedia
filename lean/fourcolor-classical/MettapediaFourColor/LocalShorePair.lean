import MettapediaFourColor.LocalShoreInk

/-!
# Finding two ports to exchange

Count an occurrence of the first colour on a left rail or the second
on a right rail as positive. If there are more positive occurrences
than negative ones, two positives must lie on a common two-colour
component inside the shore. Only parity and connectivity are needed.
-/
namespace FourColor.Augment.Local.Rails
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I V : Type} {G : SimpleGraph V} {f : Sym2 V → Ink}
  {C : Frame G I} {w : Word I} {a b : Dye}

def band (C : Frame G I) (f : Sym2 V → Ink) (a b : Dye) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ C.side i ∧ C.side j ∧ (f s(i, j) = shade a ∨ f s(i, j) = shade b)
  symm := ⟨fun i j h => ⟨h.1.symm,h.2.2.1,h.2.1,by rw [Sym2.eq_swap]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def Plus (a b : Dye) (w : Word I) (i : Port I) :=
  w i = if i.1 then a else b

variable [Fintype I]

def excess (w : Word I) (a : Dye) : ℤ := (number w true a : ℤ) - number w false a

theorem plus_count (w : Word I) (a b : Dye) :
    (Finset.univ.filter (Plus a b w)).card = number w true a + number w false b := by
  simp only [number,Finset.card_filter,Port,Fintype.sum_prod_type,Fintype.sum_bool,Plus,
    Bool.false_eq_true,ite_true,ite_false]

theorem total (w : Word I) : ∑ a, excess w a = 0 := by
  have side (b : Bool) : ∑ a, number w b a = Fintype.card I := by
    simp only [number,Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  simp only [excess,Finset.sum_sub_distrib,← Nat.cast_sum,side,sub_self]

theorem has_sides (z : ¬ Balanced w) :
    ∃ a b, 0 < excess w a ∧ excess w b < 0 := by
  have u := total w
  rw [Fin.sum_univ_three] at u
  have d : ∃ a, excess w a ≠ 0 := by
    unfold Balanced at z
    push Not at z
    obtain ⟨a,e⟩ := z
    exact ⟨a,by unfold excess; omega⟩
  obtain ⟨a,e⟩ := d
  have pos : ∃ b, 0 < excess w b := by
    by_contra! h
    have := h 0
    have := h 1
    have := h 2
    rcases (by decide +kernel : ∀ i : Dye, i=0 ∨ i=1 ∨ i=2) a with rfl|rfl|rfl <;> omega
  have neg : ∃ b, excess w b < 0 := by
    by_contra! h
    have := h 0
    have := h 1
    have := h 2
    rcases (by decide +kernel : ∀ i : Dye, i=0 ∨ i=1 ∨ i=2) a with rfl|rfl|rfl <;> omega
  exact ⟨_,_,pos.choose_spec,neg.choose_spec⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem excess_even (g : Geometry G) (h : Proper G C.side f) (r : Shows C f w) (a : Dye) :
    excess w a % 2 = 0 := by
  have cut (d : Dye) : (number w true d + number w false d) % 2 =
      (Finset.univ.filter C.side).card % 2 := by
    have s := parity g h r C.side (fun _ z => z) d (fun _ _ _ z _ _ => z)
    have t : visits C w C.side d = Finset.univ.filter (Plus d d w) := by
      ext i
      simp [visits,Plus,C.near]
    rw [t,plus_count] at s
    exact (ZMod.natCast_eq_natCast_iff ..).mp s
  have k := total w
  rw [Fin.sum_univ_three] at k
  unfold excess at *
  have := cut 0
  have := cut 1
  have := cut 2
  rcases (by decide +kernel : ∀ i : Dye, i=0 ∨ i=1 ∨ i=2) a with rfl|rfl|rfl <;> omega

omit [Fintype V] [DecidableRel G.Adj] in
private theorem visit_eq {A : V → Prop} {d : Dye} {i : Port I} :
    i ∈ visits C w A d ↔ A (C.src i) ∧ w i = d := by simp [visits]

omit [Fintype I] in
theorem other [Finite I] (g : Geometry G) (h : Proper G C.side f) (r : Shows C f w)
    (n : a ≠ b) (i) (p : Plus a b w i) :
    ∃ j, i ≠ j ∧ (band C f a b).Reachable (C.src i) (C.src j) ∧ (w j = a ∨ w j = b) := by
  classical
  let := Fintype.ofFinite I
  by_contra! no
  let H := band C f a b
  let A := fun x => C.side x ∧ H.Reachable (C.src i) x
  have z (d : Dye) (e : d = a ∨ d = b) :
      ((visits C w A d).card : F2) =
        (@Finset.filter V A (fun i => Classical.propDecidable _) Finset.univ).card := by
    apply parity g h r A (fun _ t => t.1)
    intro x y u v l k
    exact ⟨v,u.2.trans (Adj.reachable (G := H)
      ⟨l,u.1,v,by rw [k]; exact e.imp (congrArg shade) (congrArg shade)⟩)⟩
  have t (d : Dye) (e : d = a ∨ d = b) : visits C w A d =
      if w i = d then {i} else ∅ := by
    ext j
    by_cases q : j = i
    · subst j
      rw [visit_eq]
      split <;> rename_i eq <;> simp [A,C.near,eq]
    have o : j ∉ visits C w A d := by
      intro m
      obtain ⟨l,u⟩ := visit_eq.mp m
      have k := no j (Ne.symm q) l.2
      grind
    split <;> simp [q,o]
  have u := (z a (.inl rfl)).trans (z b (.inr rfl)).symm
  rw [t _ (.inl rfl),t _ (.inr rfl)] at u
  unfold Plus at p
  split at p
  · simp [p,n] at u
  simp [p,Ne.symm n] at u

theorem paired (g : Geometry G) (h : Proper G C.side f) (r : Shows C f w)
    (hi : 0 < excess w a) (lo : excess w b < 0) :
    ∃ i j, Plus a b w i ∧ Plus a b w j ∧ i ≠ j ∧
      (band C f a b).Reachable (C.src i) (C.src j) := by
  classical
  have n : a ≠ b := by rintro rfl; omega
  by_contra! no
  let P := Finset.univ.filter (Plus a b w)
  let N := Finset.univ.filter (Plus b a w)
  have pick (i : Port I) (p : i ∈ P) :
      ∃ j ∈ N, (band C f a b).Reachable (C.src i) (C.src j) := by
    obtain ⟨j,d,t,z⟩ := other g h r n i (Finset.mem_filter.mp p).2
    have neg : ¬ Plus a b w j := fun u => no i j (Finset.mem_filter.mp p).2 u d t
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,t⟩
    unfold Plus at neg ⊢
    split <;> split at neg <;> grind
  choose! j e t using pick
  have bd : P.card ≤ N.card := by
    apply Finset.card_le_card_of_injOn j (fun i m => e i m)
    intro i u k v d
    by_contra z
    have w' := t i u
    rw [d] at w'
    exact no i k (Finset.mem_filter.mp u).2 (Finset.mem_filter.mp v).2 z
      (w'.trans (t k v).symm)
  unfold P N at bd
  rw [plus_count,plus_count] at bd
  unfold excess at *
  omega

end
end FourColor.Augment.Local.Rails
