import MettapediaFourColor.LocalPortFreezeOrder
import MettapediaFourColor.LocalPortFreezeAnchor

/-!
# The sharp move budget with no limit on the number of moves
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

/-- A ring too wide for a move to reverse, or a single unmarked
sector pinning both orders even when an entire ring can change. -/
def Pinned (c : Circle I) (h : ℕ) := h < Fintype.card I * 2 ∨ ∃ i, i ∉ c.marked

variable {p : Node c h → Ink}

theorem cost (active : c.marked.Nonempty) (width : c.Pinned h)
    (ok : Proper (c.mesh h) p) (S : Finset (Node c h))
    (pays : ∀ i, c.initial.paint h i ≠ p i → i ∈ S) :
    h + 1 + c.marked.card ≤ S.card := by
  classical
  have a : h + 1 ≤ (S.filter exposed).card := by
    rcases width with w|⟨i,n⟩
    · obtain ⟨s,v,n⟩ := must_touch active ok
      have a := (guarded (c.keep h s)).bound (q := p)
        (fun _ _ d => ok d.1) (fun f => n (f 0 v)) (S.filter exposed)
        (fun _ _ d => Finset.mem_filter.mpr ⟨pays _ d,trivial⟩)
      rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,min_eq_right w] at a
      exact a
    obtain ⟨s,t⟩ := every_row active n ok
    apply hit_cost (p := p) (q := c.initial.paint h) s _
      (fun _ _ d => Finset.mem_filter.mpr ⟨pays _ d,trivial⟩)
    intro j
    obtain ⟨v,u⟩ := t j
    exact ⟨v,fun same => u (same ▸ initially c h s j v)⟩
  choose pick b using one_end ok
  let z (i : ↥c.marked) : Node c h := centre (pick i) i.val i.property
  have inj : Function.Injective z := by
    intro i j e
    exact Subtype.ext (centre.inj e).2
  have f : ∀ i ∈ Finset.univ, z i ∈ S.filter (fun v => ¬exposed v) := by
    intro i _
    exact Finset.mem_filter.mpr ⟨pays _ (b i),id⟩
  have t := Finset.card_le_card_of_injOn z f inj.injOn
  rw [Finset.card_univ,Fintype.card_coe] at t
  exact (Nat.add_le_add a t).trans_eq (Finset.card_filter_add_card_filter_not _)

theorem obstruction (active : c.marked.Nonempty) (width : c.Pinned h)
    {p : Node c h → Ink}
    (steps : ReflTransGen (Budget (c.opened h) h) (c.initial.paint h) p) :
    ¬ Proper (c.mesh h) p := by
  rcases width with w|⟨i,f⟩
  · exact no_short active w steps
  exact locked active f (c.keep h) (ReflTransGen.mono (fun _ _ r => missed r) _ _ steps)

theorem below {n : ℕ} (p : Node c h → Ink) (active : c.marked.Nonempty)
    (width : c.Pinned h) (ok : Proper (c.mesh h) p)
    (steps : ReflTransGen (Budget (c.opened h) n) (c.initial.paint h) p) : h + 1 ≤ n := by
  by_contra! less
  apply obstruction active width _ ok
  refine ReflTransGen.mono ?_ _ _ steps
  rintro u v ⟨d,S,small,all⟩
  exact ⟨d,S,small.trans (Nat.le_of_lt_succ less),all⟩

/-- An arbitrary sequence of moves has exactly the same optimal peak
as a sequence of genuine connected Kempe exchanges. There is no bound
on the number of marked pairs. -/
theorem threshold (active : c.marked.Nonempty) (width : c.Pinned h)
    (n : ℕ) :
    ((∃ p, Proper (c.mesh h) p ∧
        ReflTransGen (Budget (c.opened h) n) (c.initial.paint h) p) ↔ h + 1 ≤ n) ∧
    ((∃ p, Proper (c.mesh h) p ∧
        ReflTransGen (Pick (c.opened h) n) (c.initial.paint h) p) ↔ h + 1 ≤ n) := by
  have yes (le : h + 1 ≤ n) :
      ReflTransGen (Pick (c.opened h) n) (c.initial.paint h)
        ((c.chooseSide fun _ => true).paint h) :=
    run _ n (fun _ _ => le)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨p,d,r⟩
    exact below p active width d r
  · intro l
    exact ⟨_,paint_all _ _ _,ReflTransGen.mono (fun _ _ e => e.2) _ _ (yes l)⟩
  · rintro ⟨p,d,r⟩
    exact below p active width d (ReflTransGen.mono (fun _ _ e => e.2) _ _ r)
  intro l
  exact ⟨_,paint_all _ _ _,yes l⟩

theorem single_left {i : I} (single : c.marked = {i}) (h : ℕ) :
    ∃ p, Proper (c.mesh h) p ∧ Pick (c.opened h) (h + 2) (c.initial.paint h) p := by
  have e : i ∈ c.marked := by rw [single]; simp
  refine ⟨_,?_,c.initial.upper e rfl h⟩
  rw [Plan.closed]
  intro j u
  rw [single,Finset.mem_singleton] at u
  subst j
  simp [Plan.start,initial]

theorem single_right {i : I} (single : c.marked = {i}) (h : ℕ) :
    ∃ p q, Proper (c.mesh h) q ∧ Pick (c.opened h) (h + 1) (c.initial.paint h) p ∧
      Pick (c.opened h) 1 p q := by
  have e : i ∈ c.marked := by rw [single]; simp
  refine ⟨_,_,?_,c.initial.lower e rfl h,
    (c.initial.start true i e).finish_one e (c.initial.started e) rfl h⟩
  rw [Plan.closed]
  intro j u
  rw [single,Finset.mem_singleton] at u
  subst j
  simp [Plan.start,Plan.finish,initial]

/-- With one bad edge, a single switch attains the Hamming distance
to the set of all proper destinations. -/
theorem distance {i : I} (single : c.marked = {i}) (width : c.Pinned h)
    (n : ℕ) :
    (∃ p, Proper (c.mesh h) p ∧ Budget (c.opened h) n (c.initial.paint h) p) ↔
      h + 2 ≤ n := by
  constructor
  · rintro ⟨p,ok,_,S,le,b⟩
    have active : c.marked.Nonempty := by rw [single]; simp
    have t := cost active width ok S b
    rw [single,Finset.card_singleton] at t
    exact t.trans le
  intro le
  obtain ⟨p,ok,w⟩ := single_left single h
  exact ⟨p,ok,(widen w le).2⟩

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
