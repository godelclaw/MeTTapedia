import MettapediaFourColor.LocalPortSeamRotate

/-!
# Five corners up to cyclic order and palette

Fix a change of colour at the first two positions. Just three
remaining names are free. The representatives classify the corners
alone. Nothing is assumed about the five intervening hats.
-/
namespace FourColor.Augment.Local.Port.Dual.RingWalk
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Crown
variable {u v : Word 5}

def shapes : List ℕ :=
  [00001,00011,00012,00101,00102,00112,00121,00123,01012,01023]

theorem Locked.constant (b : Locked u v) (c : Ink) (same : ∀ i, u i = c) : False := by
  cases b with
  | @ofField W _ H z p t no =>
    let w : Word 10 := fun i => p (z (i+1))
    have ok : Proper w := by
      intro i
      exact t.proper (i+1)
    have ind : ∀ i : Fin 5, middle i + 1 + 1 = seam (i+1) ∧
        middle i - 1 + 1 = seam i ∧ middle i + 1 = hat i := by decide +kernel
    have same' : Hats w c := by
      intro i
      unfold w
      rw [(ind i).1]
      exact same _
    let z' := fun i => z (i+1)
    have div : Divides H z' := Height.Flood.shift_divides t.disk 1
    obtain ⟨q,e,_,x,k⟩ := Crown.hats ok same' div p t.ok rfl
    apply no q e x
    intro i
    have ⟨_,a,d,f,g⟩ := k i
    simp only [Function.comp_apply,z',(ind i).2.1,(ind i).2.2,(edge i).2] at d f g
    exact ⟨a,d,f,g⟩

abbrev hit (u : Word 5) :=
  ∃ i : Fin 5, shapes.any (fun m => decide (renameLike (spin u i) (band m))) = true

set_option maxHeartbeats 3200000 in
-- Sixty-four assignments after naming the first two positions.
private theorem classify : ∀ a b c : Ink,
    hit ![ink 0,ink 1,a,b,c] := by decide +kernel

theorem Locked.shape (b : Locked u v) : ∃ m ∈ shapes, ∃ t, Locked (band m) t := by
  have bend : ∃ i, Bend u i := by
    by_contra! h
    have g (i) : u i = u (i+1) := h i
    apply b.constant (u 0)
    intro i
    fin_cases i
    · rfl
    · exact (g 0).symm
    · exact ((g 0).trans (g 1)).symm
    · exact (g 3).trans (g 4)
    exact g 4
  obtain ⟨k,d⟩ := bend
  let a := Equiv.swap (u k) (ink 0)
  have f : a (u (k+1)) ≠ ink 0 := (a.injective.ne d.symm).trans_eq (Equiv.swap_apply_left _ _)
  let l := Equiv.swap (a (u (k+1))) (ink 1)
  let r := l ∘ a ∘ spin u k
  have start : r 0 = ink 0 := by
    change l (a (u (0+k))) = _
    rw [zero_add,show a (u k) = ink 0 from Equiv.swap_apply_left _ _]
    exact Equiv.swap_apply_of_ne_of_ne f.symm (by decide +kernel)
  have next : r 1 = ink 1 := by
    change l (a (u (1+k))) = _
    rw [add_comm]
    exact Equiv.swap_apply_left _ _
  have ok : hit r := by
    have g : r = ![ink 0,ink 1,r 2,r 3,r 4] := by
      funext i
      fin_cases i
      · exact start
      · exact next
      all_goals rfl
    rw [g]
    exact classify _ _ _
  obtain ⟨j,s⟩ := ok
  obtain ⟨m,mem,pat⟩ := List.any_eq_true.mp s
  have cur : Locked r (l ∘ a ∘ spin v k) :=
    ((b.rotate k).rename (u k) (ink 0)).rename _ _
  exact ⟨m,mem,(cur.rotate j).rewriteRow (of_decide_eq_true pat)⟩

end
end FourColor.Augment.Local.Port.Dual.RingWalk
