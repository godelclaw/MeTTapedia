import MettapediaFourColor.LocalPortTieTurn

/-!
# Escape from an odd fan

Look at the last B in the striped prefix. Start the new cut
immediately after it. If the return bounds exactly the 0,C
tail, exchange those colours there and install the tail. Any
other return permits changing that B to A without changing
either end. The first cut then guarantees completion.
-/
namespace FourColor.Augment.Local.Port.Wheel.Fan
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open Fin.NatCast
namespace Tie
local notation "A" => ink 1
local notation "B" => ink 2
local notation "C" => ink 3
variable {n : ℕ} {w : Word (n + 6)}

theorem location (p : Tied w) (r : see w (n + 3) = A)
    {j : ℕ} (le : j + 1 ≤ n)
    (sites : ∀ l, j < l → l ≤ n + 1 → A ≠ see w l ∧ B ≠ see w l)
    (y : Fin (n + 6)) (e : GoodEnd w C (slot n j) y) :
    y = slot n (n + 1) ∨ y.val < j ∨ y.val = n + 5 := by
  have a := index (n := n) j (by omega)
  have f := index (n := n) (n + 1) (by omega)
  have ne := e.1
  by_contra! h
  obtain ⟨neq,lo,hi⟩ := h
  have back : slot n y.val = y := Fin.ext (index _ y.isLt)
  apply e.2
  rw [← back,step]
  change bit C (see w y.val) = bit C (see w (y.val + 1))
  by_cases b : y.val < n + 1
  · have g : ∀ x, A ≠ x ∧ B ≠ x → bit C x = bit C 0 := by decide +kernel
    rw [g _ (sites _ (by omega) (by omega)),g _ (sites _ (by omega) (by omega))]
  rcases (show y.val = n + 2 ∨ y.val = n + 3 ∨ y.val = n + 4 by omega) with d|d|d
  · rw [d,p.seam,r]
    decide +kernel
  · rw [d,r,p.mid]
    decide +kernel
  rw [d,p.mid,p.left]
  decide +kernel

theorem solve (even : n % 2 = 0) (p : Tied w) : Reaches Ready w := by
  by_contra bad
  obtain ⟨r,absent⟩ := p.absent even bad
  obtain ⟨j,le,odd,head,sites⟩ := p.latest even bad
  have start := p.stripe (j + 1) le (by omega)
  have jump : Turn w C (slot n j) := by
    rw [Turn,step]
    change bit C (see w j) ≠ bit C (see w (j + 1))
    rw [head,start]
    decide +kernel
  obtain ⟨y,e,no⟩ := hold bad C (by decide +kernel) _ jump
  have a := index (n := n) j (by omega)
  have b := index (n := n) (n + 1) (by omega)
  have pos := location p r le sites y e
  rcases pos with rfl|outside
  · let S := Dual.between (slot n j) (slot n (n + 1))
    let V := paintOn w (release C) S
    have read (k) (bound : k < n + 6) :
        see V k = if j < k ∧ k ≤ n + 1 then release C (see w k) else see w k := by
      have idx := index k bound
      change (if S (slot n k) then _ else _) = _
      have h : S (slot n k) ↔ j < k ∧ k ≤ n + 1 := by
        dsimp only [S,Dual.between]
        omega
      simp only [h,see]
    have same (k) (lt : n + 1 < k) (gt : k < n + 6) : see V k = see w k := by
      rw [read k gt,ite_eq_right (by omega)]
    apply no V (moves (release_ok _) (fun _ _ h => h.mp))
    apply stop
    have rr := (same _ (by omega) (by omega)).trans r
    have ll := (same _ (by omega) (by omega)).trans p.left
    refine ⟨0,by rw [rr]; decide +kernel,
      by rw [same _ (by omega) (by omega),p.mid]; decide +kernel,
      by rw [ll]; decide +kernel,?_⟩
    rw [rr,ll]
    refine tail even le odd ?_ ?_ ?_ ?_ ?_ ((same _ (by omega) (by omega)).trans p.seam)
    · intro l lt o
      rw [read l (by omega),ite_eq_right (by omega),p.stripe _ (by omega) o]
    · rw [read j (by omega),ite_eq_right (by omega),head]
    · rw [read (j + 1) (by omega),ite_eq_left (by omega),start]
      decide +kernel
    · intro l lo hi
      rw [read l (by omega),ite_eq_left (by omega)]
      exact (by decide +kernel : ∀ t, A ≠ t ∧ B ≠ t → A ≠ release C t ∧ B ≠ release C t)
        _ (sites l lo hi)
    have c := p.turn.resolve_left (absent _ le_rfl)
    rw [read (n + 1) (by omega),ite_eq_left (by omega),c]
    decide +kernel
  let S := fun k => Dual.between (slot n j) y k ↔ y.val < j
  let V := paintOn w (trade C) S
  have read (k) : see V k = if S (slot n k) then trade C (see w k) else see w k := rfl
  have same (k) (lo : j < k) (hi : k < n + 6) : see V k = see w k := by
    have idx := index k hi
    rw [read,ite_eq_right]
    dsimp only [S,Dual.between]
    omega
  have stepBad : ¬ Reaches Ready V :=
    no V (moves (trade_ok _) (fun _ _ h m => h.symm.trans m))
  have tied : Tied V := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro k lt ev
      rw [read,p.stripe _ lt ev]
      split <;> rfl
    · rw [same _ (by omega) (by omega)]
      exact p.turn
    · rw [same _ (by omega) (by omega),p.seam]
    · rw [same _ (by omega) (by omega)]
      exact p.right
    · rw [same _ (by omega) (by omega),p.mid]
    rw [same _ (by omega) (by omega),p.left]
  apply (tied.absent even stepBad).2 j (by omega)
  have here : S (slot n j) := by
    dsimp only [S,Dual.between]
    omega
  rw [read,ite_eq_left here,head]
  decide +kernel

end Tie
end
end FourColor.Augment.Local.Port.Wheel.Fan
