import MettapediaFourColor.LocalPortFreezeLock

/-!
# One untouched sector pins the order on both sides
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

variable {p : Node c h → Ink} {i : I}

theorem anchor_edge (s : Bool) (n : i ∉ c.marked) :
    (c.mesh h).Adj (tip s i) (top (!s) (c.turn (!s) i)) := by
  simp [adj,tip,star,inward_origin,inner,n]

/-- At the unmarked triangle the high site opposite the first two
entries cannot use 0. This distinguishes the order on the whole row. -/
theorem anchored (ok : Proper (c.mesh h) p) (e : Kept p)
    (n : i ∉ c.marked) (s : Bool) :
    c.initial.paint h (top (!s) (c.turn (!s) i)) = p (top (!s) (c.turn (!s) i)) := by
  let a := top (c := c) (h := h) (!s) (c.turn (!s) i)
  have f : Allowed s true (p a) := by
    refine two_left s false (p a) (p (top s i)) (p (tip s i)) ?_ ?_ ?_
      (e s 0 (i,false)) (e s 0 (i,true))
    · exact ok (tie s i).symm
    · exact ok (anchor_edge s n).symm
    exact ok (horizontal s 0 (i,false))
  have g : Allowed (!s) false (p a) := e _ _ _
  have unique : ∀ t : Bool, ∀ x : Ink,
      Allowed t true x → Allowed (!t) false x → light (!t) false = x := by
    unfold Allowed
    decide +kernel
  exact unique s _ f g

theorem fixed_rings (ok : Proper (c.mesh h) p) (e : Kept p)
    (n : i ∉ c.marked) (s : Bool) (v : I × Bool) :
    c.initial.paint h (ring s 0 v) = p (ring s 0 v) := by
  have t := anchored ok e n (!s)
  rw [Bool.not_not] at t
  exact ordered (c.keep h s) (fun _ _ d => ok d.1) (e s 0) t v

theorem escape (active : c.marked.Nonempty) (n : i ∉ c.marked)
    (ok : Proper (c.mesh h) p) : ¬ Kept p := by
  obtain ⟨s,v,d⟩ := must_touch active ok
  exact fun e => d (fixed_rings ok e n s v)

theorem every_row (active : c.marked.Nonempty) (n : i ∉ c.marked)
    (ok : Proper (c.mesh h) p) : ∃ s, ∀ j, ∃ v, ¬Allowed s (parity j.val) (p (ring s j v)) := by
  by_contra nf
  push Not at nf
  apply escape active n ok
  intro s
  obtain ⟨j,f⟩ := nf s
  exact sleeve (c.keep h s) (fun _ _ d => ok d.1) (j := j) f

/-- If each step misses one row on each side, even a long history
cannot reach a field admitting a complete repair. -/
theorem locked (active : c.marked.Nonempty) (n : i ∉ c.marked)
    {H : SimpleGraph (Node c h)} (t : ∀ s, c.Retains h H s)
    (r : ReflTransGen (Miss H) (c.initial.paint h) p) : ¬ Proper (c.mesh h) p :=
  fun ok => escape active n ok (invariant t (initially _ _) r)

omit [Fintype I] [DecidableEq I] in
theorem hit_cost {q : Node c h → Ink} (s : Bool) (S : Finset (Node c h))
    (pays : ∀ j v, q (ring s j v) ≠ p (ring s j v) → ring s j v ∈ S)
    (hit : ∀ j, ∃ v, q (ring s j v) ≠ p (ring s j v)) : h + 1 ≤ S.card := by
  choose v d using hit
  have u : Function.Injective (fun j => (ring s j (v j) : Node c h)) :=
    fun _ _ e => (ring.inj e).2.1
  have b := Finset.card_le_card_of_injOn _ (s := Finset.univ)
    (fun j _ => pays _ _ (d j)) u.injOn
  simpa only [Finset.card_univ,Fintype.card_fin] using b

omit [Fintype I] [DecidableEq I] in
theorem missed {H : SimpleGraph (Node c h)} {q : Node c h → Ink}
    (m : Budget H h p q) : Miss H p q := by
  obtain ⟨good,S,sm,all⟩ := m
  refine ⟨good,fun s => ?_⟩
  by_contra n
  push Not at n
  exact Nat.not_succ_le_self h ((hit_cost s S (fun _ _ => all _) n).trans sm)

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
