import MettapediaFourColor.LocalPortFourSites
import MettapediaFourColor.LocalPortForced

/-!
# The ends of a saturated five-site arc

If the ends agree, there are exactly four colours along the arc.
The second and fourth must be linked, as must the middle and one
of the ends. These two pairs alternate whichever end is used.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink}
  {n : ℕ} [NeZero n] {z : Fin n → W} {l : Fin 5 → Fin n}

def Arc (l : Fin 5 → Fin n) :=
  l 1 + 1 = l 2 ∧ ∀ j, j ≠ l 1 → (between (l 1) j (l 1) ↔ between (l 1) j (l 3)) →
    ∀ k, k = 0 ∨ k = 4 → ¬ (between (l 1) j (l 2) ↔ between (l 1) j (l k))

theorem ends (disk : Divides H z) (arc : Arc l)
    (all : Vertex.Covers H p (z ∘ l)) :
    (Vertex.forced H p).Adj (z (l 0)) (z (l 4)) := by
  intro q w same
  let f := z ∘ l
  let m : Fin 4 → Fin 5 := ![0,1,2,3]
  have c : Function.Injective (q ∘ f ∘ m) := by
    refine all.four w ?_
    intro i
    fin_cases i
    exacts [⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩,⟨0,same⟩]
  have a : q (f 0) ≠ q (f 1) := fun h =>
    (by decide : (0 : Fin 4) ≠ 1) (c (a₁ := 0) (a₂ := 1) h)
  have b : q (f 0) ≠ q (f 2) := fun h =>
    (by decide : (0 : Fin 4) ≠ 2) (c (a₁ := 0) (a₂ := 2) h)
  have d : q (f 0) ≠ q (f 3) := fun h =>
    (by decide : (0 : Fin 4) ≠ 3) (c (a₁ := 0) (a₂ := 3) h)
  have e : q (f 1) ≠ q (f 2) := fun h =>
    (by decide : (1 : Fin 4) ≠ 2) (c (a₁ := 1) (a₂ := 2) h)
  have g : q (f 1) ≠ q (f 3) := fun h =>
    (by decide : (1 : Fin 4) ≠ 3) (c (a₁ := 1) (a₂ := 3) h)
  have h : q (f 2) ≠ q (f 3) := fun t =>
    (by decide : (2 : Fin 4) ≠ 3) (c (a₁ := 2) (a₂ := 3) t)
  change q (f 0) = q (f 4) at same
  have one (i) (eq : q (f i) = q (f 1)) : i = 1 := by
    fin_cases i
    exacts [(a eq).elim,rfl,(e eq.symm).elim,(g eq.symm).elim,(a (same.trans eq)).elim]
  have two (i) (eq : q (f i) = q (f 2)) : i = 2 := by
    fin_cases i
    exacts [(b eq).elim,(e eq).elim,rfl,(h eq.symm).elim,(b (same.trans eq)).elim]
  let t := q (f 1) + q (f 3)
  have col : q (f 1) + t = q (f 3) ∧ q (f 2) + t = q (f 0) ∧
      bit t (q (f 1)) ≠ bit t (q (f 2)) :=
    (show ∀ x y v u : Ink, x ≠ y → x ≠ v → x ≠ u → y ≠ v → y ≠ u → v ≠ u →
      y + (y+u) = u ∧ v + (y+u) = x ∧ bit (y+u) y ≠ bit (y+u) v by decide +kernel)
      _ _ _ _ a b d e g h
  have nz : t ≠ 0 := fun u => g ((ink_zero _ _).mp u)
  obtain ⟨i,link,u⟩ := all.partner w one nz
  have r : i = 3 := by
    have v := u.trans col.1
    change q (f i) = q (f 3) at v
    fin_cases i
    exacts [(d v).elim,(g v).elim,(h v).elim,rfl,(d (same.trans v)).elim]
  subst i
  obtain ⟨k,other,bk⟩ := all.partner w two nz
  have atEnd : k = 0 ∨ k = 4 := by
    have v := bk.trans col.2.1
    change q (f k) = q (f 0) at v
    fin_cases k
    exacts [.inl rfl,(a v.symm).elim,(b v.symm).elim,(d v.symm).elim,.inr rfl]
  have turn : Turn (q ∘ z) t (l 1) := by
    change bit t (q (z (l 1))) ≠ bit t (q (z (l 1+1)))
    rw [arc.1]
    exact col.2.2
  obtain ⟨j,no,_,split⟩ := disk q t _ turn
  exact arc.2 j no (split.fixed link) k atEnd (split.fixed other)

theorem tail_arc : Arc (Fin.succ : Fin 5 → Fin 6) := by
  unfold Arc
  decide +kernel

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
