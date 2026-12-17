import MettapediaFourColor.LocalPolarBridge

/-! Accounting for both pairs of vacancies during the detour -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

variable (a : n % 12 = 1) (g : 12 ≤ n)

theorem short_free : ∀ b r x, (shortBlock b r x).1 = none ↔
    r.val = 0 ∧ x = (false,1) ∨ r.val = 3 ∧ x = (false,2) := by
  decide +kernel

theorem front (b : Bool) (x : Slot) (i : Fin (n + 1)) (h : i.val < 4) :
    (bridge a g b).tag (.inr (i,x)) = (shortBlock b ⟨i.val,h⟩ x).1 := by
  simp [Layout.tag,Layout.atSite,bridge,bridgeTile,h]

theorem far (b : Bool) (x : Slot) (i : Fin (n + 1)) (h : 4 ≤ i.val) :
    (bridge a g b).tag (.inr (i,x)) =
    if b ∧ i.val = n ∧ x = (true,0) then none else some 0 := by
  simp [Layout.tag,Layout.atSite,bridge,bridgeTile,not_lt.mpr h,rest]

def fourth (n : ℕ) (b : Bool) : V n := if b then pin n n true 0 else pole n true

def vacancies4 (n : ℕ) (b : Bool) : Finset (V n) :=
  {arm n false 0,pin n 0 false 1,pin n 3 false 2,fourth n b}

theorem four_mem (b : Bool) (g : 12 ≤ n) (i : Fin (n + 1)) (x : Slot) :
    Sum.inr (i,x) ∈ vacancies4 n b ↔
      (i.val = 0 ∧ x = (false,1)) ∨ (i.val = 3 ∧ x = (false,2)) ∨
      (b ∧ i.val = n ∧ x = (true,0)) := by
  have m : min 3 n = 3 := min_eq_left (by omega)
  cases b <;> simp only [vacancies4,pin,arm,fourth,pole,m,Fin.ext_iff,Finset.mem_insert,
    Finset.mem_singleton,Sum.inr.injEq,Prod.mk.injEq,ite_true,ite_false,Bool.false_eq_true,
    min_self,zero_min,reduceCtorEq,false_or,or_false,false_and,true_and]

theorem four_size (n : ℕ) (b : Bool) : (vacancies4 n b).card = 4 := by
  cases b <;> simp [vacancies4,fourth,pin,arm,pole]

theorem bridge_rank (b : Bool) : value (bridge a g b).play = 4 := by
  classical
  let d := bridge a g b
  let A := vacancies4 n b
  have e : Finset.univ.filter (Free d.accepts.net) = A := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,d.accepts.free]
    rcases x with ⟨c,j⟩|⟨i,x⟩
    · have law : ∀ l k (v : Option T), (if k then other l v else temporary v).1 = none ↔
          (k = false ∧ v = some 0 ∨ k = true ∧ l = false ∧ v = none) := by decide +kernel
      have y : d.tag (.inl (c,j)) = (if c then other b j else temporary j).1 := by cases c <;> rfl
      rw [y,law]
      cases b <;> simp [A,vacancies4,fourth,arm,pin,pole]
    rw [show A = vacancies4 n b from rfl, four_mem _ g]
    unfold d
    by_cases h : i.val < 4
    · rw [front _ _ _ _ _ h,short_free]
      have r : i.val ≠ n := by omega
      simp only [r,false_and,and_false,or_false]
    rw [far _ _ _ _ _ (by omega)]
    have r : i.val ≠ 0 := by omega
    have s : i.val ≠ 3 := by omega
    simp [r,s]
  change rank d.accepts.net = 4
  rw [rank,e]
  exact four_size n b

end
end FourColor.Augment.Local.Polar
