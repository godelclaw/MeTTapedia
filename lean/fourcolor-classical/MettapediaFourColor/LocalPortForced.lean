import MettapediaFourColor.LocalVertexKempe

/-!
# Edges forced by one Kempe class

Two vertices which always have different colours are already
connected by the chain of their own two colours. Inserting any set
of such edges preserves every exchange, including the root and the
whole component used at each step.
-/
namespace FourColor.Augment.Local.Port.Vertex
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {W : Type} {H K : SimpleGraph W} {p q : W → Ink} {a : Ink} {x y : W}

def forced (H : SimpleGraph W) (p : W → Ink) : SimpleGraph W where
  Adj i j := ∀ q, Route H p q → q i ≠ q j
  symm := ⟨fun _ _ h r e => (h r e).symm⟩
  loopless := ⟨fun _ h => h p .refl rfl⟩

theorem le_forced (ok : Proper H p) : H ≤ forced H p :=
  fun _ _ e _ t => route_proper ok t e

theorem forced_chain (link : (forced H p).Adj x y) (path : Route H p q)
    (diff : q x + q y = a) : (chains H q a).Reachable x y := by
  have nz : a ≠ 0 := by
    rw [← diff]
    exact fun e => link q path ((ink_zero _ _).mp e)
  by_contra miss
  have kept := link _ (path.tail (show Step H q (flip H q a x) from ⟨a,nz,x,rfl⟩))
  apply kept
  rw [flip,flip,ite_eq_left Reachable.rfl,ite_eq_right miss,← diff]
  exact (show ∀ x y : Ink, x + (x+y) = y by decide +kernel) _ _

theorem same_chains (lo : H ≤ K) (hi : K ≤ forced H p) (path : Route H p q) :
    (chains K q a).Reachable x y ↔ (chains H q a).Reachable x y := by
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact .refl _
    | tail _ e ih => exact ih.trans (forced_chain (hi e.1) path e.2)
  intro h
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .refl _
  | tail _ e ih =>
    have link : (chains K q a).Adj _ _ := ⟨lo e.1,e.2⟩
    exact ih.trans link.reachable

theorem same_flip (lo : H ≤ K) (hi : K ≤ forced H p) (path : Route H p q)
    (a : Ink) (r : W) : flip K q a r = flip H q a r := by
  funext i
  simp only [flip,same_chains lo hi path]

theorem same_step (lo : H ≤ K) (hi : K ≤ forced H p) (path : Route H p q) (r) :
    Step K q r ↔ Step H q r := by
  simp only [Step,same_flip lo hi path]

theorem same_class (lo : H ≤ K) (hi : K ≤ forced H p) (q : W → Ink) :
    Route K p q ↔ Route H p q := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail ((same_step lo hi ih _).mp e)
  intro h
  induction h with
  | refl => exact .refl
  | tail t e ih => exact ih.tail ((same_step lo hi t _).mpr e)

theorem maximal (lo : H ≤ K) : K ≤ forced H p ↔ Proper K p ∧ Route K p = Route H p := by
  constructor
  · intro hi
    exact ⟨fun _ _ e => hi e p .refl,funext fun q => propext (same_class lo hi q)⟩
  rintro ⟨ok,e⟩ i j k q t
  rw [← e] at t
  exact route_proper ok t k

theorem closed (ok : Proper H p) : forced (forced H p) p = forced H p := by
  have e := (maximal (le_forced ok)).mp le_rfl
  ext i j
  change (∀ q, Route (forced H p) p q → q i ≠ q j) ↔ _
  rw [e.2]
  rfl

end
end FourColor.Augment.Local.Port.Vertex
