import MettapediaFourColor.LocalPortPrismSlice

/-!
# Lifting a two-round XOR restriction to arbitrary group labels

No hypothesis is made about later choices of components. The first
round interrogates the actual horizontal returns. The second round
tests the new vertical matching in each resulting field.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {n : ℕ} [NeZero n]
  {z : Fin n → W} {i j b c d e f : Fin n} {a : Ink}
variable [Finite W] {s : Fin n → Bool}

theorem Fixed.build (stable : Fixed H z p s 2) (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    {m} (read : PlanarCuts.Reads H p axis z m) (l h : ℕ) (lh : l ≤ h) (hn : h ≤ n)
    (closed : Whole m l h) : Nest (reel s) (reel (p ∘ z)) l h := by
  by_cases same : l = h
  · subst l; exact .empty h
  let u : Fin n := ⟨l,by omega⟩
  have lu : u.val = l := rfl
  have uh : u.val < h := by omega
  have left : u ≤ m u := (closed u lu.ge uh).1
  have floor : l ≤ (m u).val := left
  have bound : (m u).val < h := (closed u lu.ge uh).2
  have tail : Whole m ((m u).val+1) h := Whole.tail (i := u) closed read.1 left
  have more := stable.build disk ok read ((m u).val+1) h bound hn tail
  change Nest _ _ u.val h
  rcases left.eq_or_lt with fixed|off
  · rw [← fixed] at more
    refine .flat uh ?_ more
    rw [reel_at,reel_after]
    exact not_not.mp (mt (read.1.moved u).mpr (not_not.mpr fixed.symm))
  have inner := stable.build disk ok read (u.val+1) (m u).val off (by omega)
    (middle read.1 off)
  obtain ⟨pair,matchRows⟩ := sides read.1 off
  refine .returnPair off bound ?_ ?_ ?_ ?_ inner more
  · rw [reel_at,reel_at]
    exact stable.respect disk ok (by decide +kernel : axis ≠ 0) read u
  · rw [reel_at,reel_after]; exact pair
  · rw [reel_after,reel_at]; exact matchRows
  rw [reel_at,reel_after,reel_at]
  exact stable.bill disk ok read off
termination_by h-l
decreasing_by all_goals dsimp [u] at floor bound ⊢; omega

theorem Fixed.nest (stable : Fixed H z p s 2) (disk : PlanarCuts H z) (ok : Vertex.Proper H p) :
    Nest (reel s) (reel (p ∘ z)) 0 n := by
  obtain ⟨m,read,_⟩ := disk.read (p := p) (a := axis)
  exact stable.build disk ok read _ _ (Nat.zero_le _) le_rfl
    (fun t _ _ => ⟨Nat.zero_le _,(m t).isLt⟩)

def ordered {G : Type*} [Group G] (F : Ink → G) (s : Fin n → Bool) (x : Word n) :=
  word F (reel s) (reel x) 0 n

theorem Fixed.lift (stable : Fixed H z p s 2) (disk : PlanarCuts H z)
    (ok : Vertex.Proper H p) {G : Type*} [Group G] (F : Ink → G) :
    ordered F s (p ∘ z) = 1 := by
  rw [ordered,(stable.nest disk ok).product,stable.whole disk ok,zpow_zero]

/-- An ordered defect gives an actual exchange sequence. -/
theorem escape (disk : PlanarCuts H z) (ok : Vertex.Proper H p)
    {G : Type*} [Group G] (F : Ink → G) (obstruction : ordered F s (p ∘ z) ≠ 1) :
    ∃ q, Rounds H 2 p q ∧ Vertex.Proper H q ∧
      total s (gap z q) ≠ total s (gap z p) := by
  by_contra! no
  have stable : Fixed H z p s 2 :=
    fun q path => no q path (Vertex.route_proper ok path.route)
  exact obstruction (stable.lift disk ok F)

end
end FourColor.Augment.Local.Port.Dual.Prism
