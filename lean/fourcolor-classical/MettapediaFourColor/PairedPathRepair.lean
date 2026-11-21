import MettapediaFourColor.EvenWheelListRepair

/-!
# Paired boundary lists between distinct retained endpoint colours

Each consecutive pair avoids the same boundary colour and one hub colour.
Two different endpoint colours suffice for every number of pairs. The
induction chooses both members together and retains the same final colour;
no independent marginal choices or finite closure tables are involved.
-/
namespace FourColor.PairedPathRepair
open Color
noncomputable section

private theorem pair : ∀ h a b p : Color,
    a ≠ h → b ≠ h → a ≠ b → p ≠ h →
    ∃ x y : Color, x ≠ h ∧ x ≠ p ∧ x ≠ a ∧
      y ≠ h ∧ y ≠ p ∧ y ≠ x ∧ y ≠ b := by decide +kernel

theorem repair (h : Color) (k : ℕ) (port : ℕ → Color)
    (outside : ∀ i, i < k → port i ≠ h) (a b : Color)
    (first : a ≠ h) (last : b ≠ h) (apart : a ≠ b) :
    ∃ value : ℕ → Color,
      value 0 = a ∧ value (2*k+1) = b ∧
      (∀ i, i ≤ 2*k+1 → value i ≠ h) ∧
      (∀ i, i < 2*k+1 → value i ≠ value (i+1)) ∧
      ∀ i, i < k → value (2*i+1) ≠ port i ∧ value (2*i+2) ≠ port i := by
  induction k generalizing port a with
  | zero =>
    let value : ℕ → Color := fun i => if i = 0 then a else b
    refine ⟨value,by simp [value],by simp [value],?_,?_,by omega⟩
    · intro i bound
      have cases : i = 0 ∨ i = 1 := by omega
      rcases cases with rfl | rfl
      · simpa [value] using first
      · simpa [value] using last
    · intro i bound
      have same : i = 0 := by omega
      subst i
      simpa [value] using apart
  | succ k ih =>
    obtain ⟨x,y,xh,xp,xa,yh,yp,yx,yb⟩ := pair h a b (port 0)
      first last apart (outside 0 (by omega))
    obtain ⟨old,atStart,atEnd,avoids,proper,slots⟩ :=
      ih (fun i => port (i+1)) (fun i bound => outside (i+1) (by omega)) y yh yb
    let value : ℕ → Color := fun i => if i = 0 then a else if i = 1 then x else old (i-2)
    have after (i : ℕ) : value (i+2) = old i := by simp [value]
    refine ⟨value,by simp [value],?_,?_,?_,?_⟩
    · simpa only [value,show 2*(k+1)+1 ≠ 0 by omega,ite_false,
        show 2*(k+1)+1 ≠ 1 by omega,show 2*(k+1)+1-2 = 2*k+1 by omega] using atEnd
    · intro i bound
      by_cases zero : i = 0
      · subst i; simpa [value] using first
      by_cases one : i = 1
      · subst i; simpa [value] using xh
      · simpa only [value,ite_eq_right zero,ite_eq_right one] using
          avoids (i-2) (by omega)
    · intro i bound
      by_cases zero : i = 0
      · subst i; simpa [value] using xa.symm
      by_cases one : i = 1
      · subst i; simpa [value,atStart] using yx.symm
      · have nextZero : i+1 ≠ 0 := by omega
        have nextOne : i+1 ≠ 1 := by omega
        simpa only [value,ite_eq_right zero,ite_eq_right one,
          ite_eq_right nextZero,ite_eq_right nextOne,
          show i+1-2 = (i-2)+1 by omega] using proper (i-2) (by omega)
    · intro i bound
      by_cases zero : i = 0
      · subst i; simpa [value,atStart] using And.intro xp yp
      · have previous := slots (i-1) (by omega)
        have index : i-1+1 = i := by omega
        have left : 2*i+1 = (2*(i-1)+1)+2 := by omega
        have right : 2*i+2 = (2*(i-1)+2)+2 := by omega
        simpa only [left,right,after,index] using previous

/-- Two adjacent terminal values close the paired path into a whole rim. -/
theorem cycle (h : Color) (k : ℕ) (port : ℕ → Color)
    (outside : ∀ i, i < k → port i ≠ h) (a b : Color)
    (first : a ≠ h) (last : b ≠ h) (apart : a ≠ b) :
    ∃ C : (SimpleGraph.cycleGraph (2*k+2)).Coloring Color,
      (∀ i, C i ≠ h) ∧
      (∀ i, i.val < 2*k → C i ≠ port (i.val/2)) ∧
      C ⟨2*k,by omega⟩ = b ∧ C ⟨2*k+1,by omega⟩ = a := by
  obtain ⟨value,atStart,atEnd,away,proper,slots⟩ :=
    repair h k port outside a b first last apart
  let c : Fin (2*k+2) → Color := fun i =>
    if i.val = 2*k+1 then a else value (i.val+1)
  have avoids (i : Fin (2*k+2)) : c i ≠ h := by
    by_cases terminal : i.val = 2*k+1
    · simpa only [c,ite_eq_left terminal] using first
    · simpa only [c,ite_eq_right terminal] using away (i.val+1) (by omega)
  have adjacent (i : Fin (2*k+2)) : c i ≠ c (i+1) := by
    by_cases wrap : i.val = 2*k+1
    · have next : i+1 = 0 := by apply Fin.ext; simp [Fin.val_add,wrap]
      rw [next]
      have start : c 0 = value 1 := by simp [c]
      rw [start]
      simpa only [c,ite_eq_left wrap,atStart] using proper 0 (by omega)
    · have next : (i+1).val = i.val+1 := Fin.val_add_one_of_lt' (by omega)
      by_cases before : i.val = 2*k
      · have endNow : c i = b := by simp only [c,ite_eq_right wrap,before,atEnd]
        have endNext : c (i+1) = a := by simp only [c,next,before,ite_true]
        rw [endNow,endNext]
        exact apart.symm
      · have notNext : (i+1).val ≠ 2*k+1 := by omega
        simpa only [c,ite_eq_right wrap,ite_eq_right notNext,next] using
          proper (i.val+1) (by omega)
  let C : (SimpleGraph.cycleGraph (2*k+2)).Coloring Color := .mk c (by
    intro i j edge
    rcases SimpleGraph.cycleGraph_adj.mp edge with step | step
    · have same : i = j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp step
      simpa only [same] using (adjacent j).symm
    · have same : j = i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp step
      simpa only [same] using adjacent i)
  refine ⟨C,avoids,?_,?_,?_⟩
  · intro i bound
    have selected := slots (i.val/2) (by omega)
    have nonterminal : i.val ≠ 2*k+1 := by omega
    change c i ≠ port (i.val/2)
    rw [show c i = value (i.val+1) by simp only [c,ite_eq_right nonterminal]]
    have parity : i.val = 2*(i.val/2) ∨ i.val = 2*(i.val/2)+1 := by omega
    rcases parity with even | odd
    · simpa only [show i.val+1 = 2*(i.val/2)+1 by omega] using selected.1
    · simpa only [show i.val+1 = 2*(i.val/2)+2 by omega] using selected.2
  · change c ⟨2*k,by omega⟩ = b
    simpa [c] using atEnd
  · change c ⟨2*k+1,by omega⟩ = a
    simp [c]

end
end FourColor.PairedPathRepair
