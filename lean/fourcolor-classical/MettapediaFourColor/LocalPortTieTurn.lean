import MettapediaFourColor.LocalPortTieCuts

/-!
# An exchange at the last seam

The two neighbours of the tied seam must have opposite side
colours. A separating cut either brings them to the same colour
or releases just the seam. The released row can lock only when
the two ends agree and the left colour never recurs on the row.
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

theorem close (even : n % 2 = 0) (bits : EvenRow (see w) n)
    (l : Side (see w (n + 5))) (r : Side (see w (n + 3)))
    (mid : see w (n + 4) = B) (seam : see w (n + 2) = B)
    (t : see w (n + 1) = see w (n + 3)) : Ready w := by
  have g : ∀ i, Side i → 0 ≠ i := by decide +kernel
  exact ⟨0,g _ r,by rw [mid]; decide +kernel,g _ l,same even bits l r t seam⟩

theorem Tied.released (p : Tied w) (even : n % 2 = 0) (bad : ¬ Reaches Ready w) :
    ¬ Joins (see (paintOn w (release B) (· = slot n (n + 2)))) 0 0 (n + 2) A
      (see w (n + 3)) := by
  have ne : see w (n + 1) ≠ see w (n + 3) := by
    intro eq
    exact bad (stop (close even p.stripe (.inl p.left) p.right p.mid p.seam eq))
  have jump : Turn w B (slot n (n + 1)) := by
    rw [Turn,step]
    change bit B (see w (n + 1)) ≠ bit B (see w (n + 2))
    rw [p.seam]
    exact (by decide +kernel : ∀ t, Side t → bit B t ≠ bit B B) _ p.turn
  obtain ⟨j,ends,no⟩ := hold bad B (by decide +kernel) _ jump
  have a := index (n := n) (n + 1) (by omega)
  have b := index (n := n) (n + 2) (by omega)
  have c := index (n := n) (n + 3) (by omega)
  by_cases e : j = slot n (n + 2)
  · subst j
    intro path
    let V := paintOn w (release B) (· = slot n (n + 2))
    have keep (i) (l : n + 3 ≤ i) (h : i < n + 6) : see V i = see w i := by
      have := index i h
      exact ite_eq_right (by omega)
    apply no V (moves (release_ok _) (fun l r side hit => by
      change l = _ at hit
      unfold Dual.between at side
      omega))
    apply stop
    refine ⟨0,?_,?_,?_,?_⟩
    · rw [keep _ le_rfl (by omega)]
      exact (by decide +kernel : ∀ t, Side t → 0 ≠ t) _ p.right
    · rw [keep _ (by omega) (by omega),p.mid]
      decide +kernel
    · rw [keep _ (by omega) (by omega),p.left]
      decide +kernel
    rw [keep (n + 5) (by omega) (by omega),p.left,keep (n + 3) le_rfl (by omega)]
    exact path
  let S := Dual.between (slot n (n + 1)) j
  let V := paintOn w (trade B) S
  have read (k : ℕ) : see V k = if S (slot n k) then trade B (see w k) else see w k := rfl
  have keep (k) (u : Ink) (eq : see w k = u) (stable : trade B u = u) : see V k = u := by
    simp only [read,eq,stable,ite_self]
  have side (k) (s : Side (see w k)) : Side (see V k) := by
    rw [read]
    split
    · exact (by decide +kernel : ∀ u, Side u → Side (trade B u)) _ s
    exact s
  apply False.elim
  apply no V (moves (trade_ok _) (fun _ _ link => link.mp))
  apply stop
  refine close even (fun k l m => keep k _ (p.stripe _ l m) (by decide +kernel))
    (side _ (.inl p.left)) (side _ p.right) (keep _ _ p.mid (by decide +kernel))
    (keep _ _ p.seam (by decide +kernel)) ?_
  have h := ends.1
  have idx : S (slot n (n + 1)) ↔ ¬S (slot n (n + 3)) := by
    dsimp only [S,Dual.between]
    omega
  rw [read,read]
  by_cases atR : S (slot n (n + 3))
  · rw [ite_eq_left atR,ite_eq_right (mt idx.mp (not_not.mpr atR))]
    exact (by decide +kernel : ∀ t r, Side t → Side r → t ≠ r → t = trade B r)
      _ _ p.turn p.right ne
  rw [ite_eq_right atR,ite_eq_left (idx.mpr atR)]
  exact (by decide +kernel : ∀ t r, Side t → Side r → t ≠ r → trade B t = r)
    _ _ p.turn p.right ne

theorem Tied.absent (p : Tied w) (even : n % 2 = 0) (bad : ¬ Reaches Ready w) :
    see w (n + 3) = A ∧ ∀ l ≤ n + 1, see w l ≠ A := by
  let V := paintOn w (release B) (· = slot n (n + 2))
  have no : ¬ Joins (see V) 0 0 (n + 2) A (see w (n + 3)) := p.released even bad
  have keep (l) (lt : l ≤ n + 1) : see V l = see w l := by
    have := index (n := n) l (by omega)
    have b := index (n := n) (n + 2) (by omega)
    exact ite_eq_right (by omega)
  have f : EvenRow (see V) (n + 2) := by
    intro l le o
    by_cases h : l ≤ n
    · exact (keep l (by omega)).trans (p.stripe _ h o)
    rw [show l = n + 2 by omega]
    change (if slot n (n + 2) = slot n (n + 2) then release B (see w (n + 2))
      else see w (n + 2)) = 0
    rw [ite_eq_left rfl,p.seam]
    decide +kernel
  have r := Classical.byContradiction (fun h => no (stripeFrom (by omega) f
    (Ne.symm (show see w (n + 3) ≠ A from h))))
  refine ⟨r,fun l le e => ?_⟩
  rw [r] at no
  exact no (loosen (by omega) f ⟨l,by omega,(keep l le).trans e⟩)

theorem Tied.latest (p : Tied w) (even : n % 2 = 0) (bad : ¬ Reaches Ready w) :
    ∃ j, j + 1 ≤ n ∧ j % 2 = 1 ∧ see w j = B ∧
      ∀ l, j < l → l ≤ n + 1 → A ≠ see w l ∧ B ≠ see w l := by
  obtain ⟨r,absent⟩ := p.absent even bad
  have ex : ∃ t ≤ n + 1, see w t = B := by
    by_contra! h
    apply bad
    apply stop
    refine ⟨C,by rw [r]; decide +kernel,by rw [p.mid]; decide +kernel,
      by rw [p.left]; decide +kernel,?_⟩
    rw [r,p.left]
    exact otherHub even (fun t l => ⟨(absent t l).symm,(h t l).symm⟩)
      ((by decide +kernel : ∀ i, Side i → i ≠ 0) _ p.turn) p.seam
  let S := (Finset.range (n + 2)).filter fun i => see w i = B
  have pos : S.Nonempty := by
    obtain ⟨i,le,f⟩ := ex
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),f⟩⟩
  let j := S.max' pos
  obtain ⟨lo,b⟩ := Finset.mem_filter.mp (S.max'_mem pos)
  change see w j = B at b
  have gt : j < n + 2 := Finset.mem_range.mp lo
  have lower : j ≠ n + 1 := by
    rintro eq
    rw [eq] at b
    exact (by decide +kernel : ∀ i, Side i → i ≠ B) _ p.turn b
  have odd : j % 2 ≠ 0 := by
    intro e
    exact (by decide +kernel : B ≠ 0) (b.symm.trans (p.stripe j (by omega) e))
  refine ⟨j,by omega,by omega,b,fun l lt le => ⟨(absent l le).symm,fun eq => ?_⟩⟩
  exact (not_le.mpr lt) (S.le_max' l
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),eq.symm⟩))

end Tie
end
end FourColor.Augment.Local.Port.Wheel.Fan
