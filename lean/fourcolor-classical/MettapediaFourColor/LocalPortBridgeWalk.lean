import MettapediaFourColor.LocalPortBridgeColumn

/-!
# An exchange can first disturb at most two blocks

Each intact block still contains two fixed columns. If a change
reaches three previously intact blocks, the middle one separates
the other two. This counts arbitrary intermediate choices, even
ones which restore some earlier blocks.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Barrier
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Finite V] {K A B C : SimpleGraph V} {W : Finset V}
  {S T : V → Prop} {x y i j k b q : V}

variable {n : ℕ}

structure Chain (K : SimpleGraph V) (W : Finset V) (n : ℕ) where
  wall : Fin n → Double K W
  zone : Fin n → V → Prop
  prior : ∀ ⦃i j⦄, i < j → ∀ ⦃x⦄, zone i x → (wall j).before x
  later : ∀ ⦃i j⦄, i < j → ∀ ⦃x⦄, zone j x → (wall i).after x

def Same (A B : SimpleGraph V) (P : V → Prop) :=
  ∀ ⦃i⦄, P i → ∀ j, A.Adj i j → B.Adj i j

variable {r : Chain K W n}

def broken (r : Chain K W n) (A B : SimpleGraph V) :=
  Finset.univ.filter fun i => ¬ Same A B (r.zone i)

structure Initial (r : Chain K W n) (A : SimpleGraph V) : Prop where
  keep : ∀ ⦃i B⦄, Same A B (r.zone i) → (r.wall i).fixed B

def Step (A B : SimpleGraph V) :=
  ∀ ⦃i j x y⦄, (diff A B).Adj i j → (diff A B).Adj x y → (diff A B).Reachable i x

omit [Finite V] in
theorem one_step (h : OneCircuit A B x y) : Step A B :=
  fun _ _ _ _ e f => (h.2 e).1.symm.trans (h.2 f).1

omit [Finite V] in
theorem loss {z : Fin n} (f : z ∈ broken r A C \ broken r A B) :
    Same A B (r.zone z) ∧ ∃ x y, r.zone z x ∧ (diff B C).Adj x y := by
  obtain ⟨p,q⟩ := Finset.mem_sdiff.mp f
  have ok : Same A B (r.zone z) := by simpa [broken] using q
  have bad := (Finset.mem_filter.mp p).2
  unfold Same at bad
  push Not at bad
  obtain ⟨x,h,y,e,d⟩ := bad
  exact ⟨ok,x,y,h,.inl ⟨ok h y e,d⟩⟩

theorem at_most_two (init : Initial r A) (b : OutsidePair K B W)
    (c : OutsidePair K C W) (move : Step B C) :
    (broken r A C \ broken r A B).card ≤ 2 := by
  let f := broken r A C \ broken r A B
  by_cases e : f.Nonempty
  · have sub : f ⊆ {f.min' e, f.max' e} := by
      intro j hj
      by_contra v
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at v
      have l := lt_of_le_of_ne (f.min'_le j hj) (Ne.symm v.1)
      have u := lt_of_le_of_ne (f.le_max' j hj) v.2
      obtain ⟨_,x,y,s,h⟩ := loss (r := r) (A := A) (B := B) (C := C) (f.min'_mem e)
      obtain ⟨_,z,t,p,m⟩ := loss (r := r) (A := A) (B := B) (C := C) (f.max'_mem e)
      exact Double.separates b c (init.keep (loss hj).1)
        (r.prior l s) (r.later u p) (move h m)
    exact (Finset.card_le_card sub).trans (Finset.card_le_two)
  rw [show broken r A C \ broken r A B = ∅ from Finset.not_nonempty_iff_eq_empty.mp e]
  simp

inductive Walk (K : SimpleGraph V) (W : Finset V) (A : SimpleGraph V) :
    SimpleGraph V → ℕ → Prop where
  | start : OutsidePair K A W → Walk K W A A 0
  | next {B C t} : Walk K W A B t → OutsidePair K C W → Step B C → Walk K W A C (t+1)

omit [Finite V] in
theorem Walk.last {t : ℕ} (p : Walk K W A B t) : OutsidePair K B W := by
  cases p with
  | start a => exact a
  | next _ c _ => exact c

theorem Walk.budget {t : ℕ} (init : Initial r A) (p : Walk K W A B t) :
    (broken r A B).card ≤ 2*t := by
  induction p with
  | start =>
    have e : broken r A A = ∅ := by
      ext j
      simp [broken,Same]
    simp [e]
  | @next B C t prev c step ih =>
    have small := at_most_two init prev.last c step
    have le := Finset.le_card_sdiff (broken r A B) (broken r A C)
    omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
