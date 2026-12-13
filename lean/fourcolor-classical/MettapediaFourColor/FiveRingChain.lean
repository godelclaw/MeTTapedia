import MettapediaFourColor.FiveRingRelay

/-!
# Rigidity through arbitrarily many pentagonal bands

The two-ring relation on boundaries missing one designated colour is a
rotation. A minimum use of colour 3 on an odd chain makes the required
omissions automatic. Both the boundary words and their intermediate
witnesses are then forced by the first word.
-/
namespace FourColor.FiveRingReturn
open CylinderDarts FiveCylinder FiveBandPalette FiveCylinderPalette
set_option backward.isDefEq.respectTransparency false

/-- Eliminate a middle row while retaining a witness for both bands. -/
theorem eliminate {a c : Word} {d : Colour} (ha : rim a) (da : cap d a) :
    (cap d c ∧ ∃ b, joins a b ∧ joins b c) ↔ c = shift a := by
  constructor
  · rintro ⟨dc,b,ab,bc⟩
    exact forced ab bc da dc
  · rintro rfl
    obtain ⟨b,⟨ab,_⟩,_⟩ := relay ha da
    exact ⟨fun i => da (i+1),b,ab,flipped ab⟩

abbrev Chain (m : ℕ) := Fin (2 * m + 1) → Word
def linked {m : ℕ} (a : Chain m) : Prop :=
  ∀ i j, j.val = i.val+1 → joins (a i) (a j)
def spend {m : ℕ} (a : Chain m) := ∑ i, cost (a i)
def rest {m : ℕ} (a : Chain (m + 1)) : Chain m := fun i => a i.succ.succ

private theorem next {m : ℕ} {a : Chain (m + 1)} (h : linked a) : linked (rest a) :=
  fun i j eq => h _ _ (by simp only [Fin.val_succ,eq])

private theorem split {m : ℕ} (a : Chain (m + 1)) :
    spend a = cost (a 0) + (cost (a (Fin.succ 0)) + spend (rest a)) := by
  change (∑ i : Fin (2 * m + 1+1+1), cost (a i)) = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  rfl

private theorem zero_cap {a : Word} (h : cost a = 0) : cap 3 a := by
  intro i e
  have one : unitCost (a i) ≤ cost a :=
    Finset.single_le_sum (f := fun j => unitCost (a j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  simp [h,← e,unitCost] at one

private theorem sparse_one {a : Word} (h : cost a = 1) : Sparse 3 a := by
  intro i j hi hj
  by_contra ne
  have two : (∑ k ∈ ({i,j} : Finset Column), unitCost (a k)) ≤ cost a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using ne),Finset.sum_singleton] at two
  simp [h,hi,hj,unitCost] at two

private theorem trim {m : ℕ} {a : Chain (m + 1)} (h : linked a) (bound : spend a ≤ m + 1) :
    spend (rest a) ≤ m := by
  have low := band_cost (h 0 (Fin.succ 0) rfl)
  rw [split] at bound
  omega

theorem tight {m : ℕ} {a : Chain m} (h : linked a) (bound : spend a ≤ m) :
    spend a = m ∧ cost (a 0) = 0 := by
  induction m with
  | zero =>
    have eq := Nat.eq_zero_of_le_zero bound
    exact ⟨eq,by simpa [spend] using eq⟩
  | succ m ih =>
    obtain ⟨eq,start⟩ := ih (next h) (trim h bound)
    have low := band_cost (h (Fin.succ 0) (Fin.succ (Fin.succ 0)) rfl)
    change 1 ≤ cost (a (Fin.succ 0)) + cost (rest a 0) at low
    rw [split] at bound ⊢
    omega

theorem advance {m : ℕ} {a : Chain (m + 1)} (h : linked a) (bound : spend a ≤ m + 1) :
    rest a 0 = shift (a 0) ∧ Sparse 3 (a (Fin.succ 0)) := by
  obtain ⟨_,start⟩ := tight h bound
  obtain ⟨eq,finish⟩ := tight (next h) (trim h bound)
  have ab := h 0 (Fin.succ 0) rfl
  refine ⟨forced ab (h _ _ rfl) (zero_cap start) (zero_cap finish),sparse_one ?_⟩
  have low := band_cost ab
  rw [split] at bound
  omega

theorem boundary {m : ℕ} {a : Chain m} (h : linked a) (bound : spend a ≤ m) :
    a (Fin.last (2 * m)) = shift^[m] (a 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply,← (advance h bound).1]
    exact ih (next h) (trim h bound)

theorem unique_chain {m : ℕ} {a b : Chain m} (ha : linked a) (hb : linked b)
    (ca : spend a ≤ m) (cb : spend b ≤ m) (start : a 0 = b 0) : a = b := by
  induction m with
  | zero =>
    funext i
    have e : i = 0 := Fin.ext (by omega)
    rw [e]; exact start
  | succ m ih =>
    obtain ⟨ea,sa⟩ := advance ha ca
    obtain ⟨eb,sb⟩ := advance hb cb
    have tail := ih (next ha) (next hb) (trim ha ca) (trim hb cb)
      (by rw [ea,eb,start])
    have ab := ha 0 (Fin.succ 0) rfl
    have bb := hb 0 (Fin.succ 0) rfl
    rw [← start] at bb
    have mid := (relay ab.1 (zero_cap (tight ha ca).2)).unique ⟨ab,sa⟩ ⟨bb,sb⟩
    funext i
    refine Fin.cases start (fun j => ?_) i
    exact Fin.cases mid (fun t => congrFun tail t) j

section Cylinder
variable {n : ℕ}

private theorem from_graph (C : (G (2 * n + 1)).Coloring (Fin 4))
    (top : C (.inr false) = 3) (bot : C (.inr true) = 3)
    (best : weight C = (2 * n + 3) / 2 + 2) :
    linked (m := n + 1) (row C) ∧ spend (m := n + 1) (row C) ≤ n + 1 := by
  constructor
  · intro i j e
    let r : Band (2 * n + 1) := ⟨i.val,by omega⟩
    have eq : upper r = j := Fin.ext e.symm
    rw [← eq]
    exact (fits C).2.2 r
  · rw [split_weight,top,bot] at best
    change spend (m := n + 1) (row C) + (1+1) = _ at best
    omega

/-- On an odd cylinder with both poles coloured 3, minimum weight forces
the last ring to be the indicated rotation of the first. -/
theorem end_ring (C : (G (2 * n + 1)).Coloring (Fin 4))
    (top : C (.inr false) = 3) (bot : C (.inr true) = 3)
    (best : weight C = (2 * n + 3) / 2 + 2) :
    row C (Fin.last (2 * n + 2)) = shift^[n + 1] (row C 0) := by
  obtain ⟨h,limit⟩ := from_graph C top bot best
  exact boundary h limit

/-- The first ring determines every vertex of a minimum colouring with
both poles in the designated fourth colour. -/
theorem cylinder_rigid (C D : (G (2 * n + 1)).Coloring (Fin 4))
    (ct : C (.inr false) = 3) (cb : C (.inr true) = 3)
    (dt : D (.inr false) = 3) (db : D (.inr true) = 3)
    (hc : weight C = (2 * n + 3) / 2 + 2) (hd : weight D = (2 * n + 3) / 2 + 2)
    (first : row C 0 = row D 0) : C = D := by
  obtain ⟨cs,cm⟩ := from_graph C ct cb hc
  obtain ⟨ds,dm⟩ := from_graph D dt db hd
  have same := unique_chain cs ds cm dm first
  ext v : 1
  rcases v with ⟨r,i⟩ | b
  · exact congrFun (congrFun same r) i
  · cases b
    · exact ct.trans dt.symm
    · exact cb.trans db.symm
end Cylinder

/-- Seven columns admit two different exits from the same middle. -/
theorem seven_drift :
    ∃ a b c : Fin 7 → Colour,
      (∀ i, a i ≠ a (i+1) ∧ b i ≠ b (i+1) ∧ c i ≠ c (i+1) ∧
        b i ≠ a i ∧ b i ≠ a (i+1) ∧ c i ≠ b i ∧ c i ≠ b (i+1) ∧
        a i ≠ 3 ∧ c i ≠ 3) ∧ c 0 ≠ a 1 := by
  refine ⟨![0,1,0,2,0,1,2],![3,2,3,1,2,3,1],![0,1,2,0,1,0,2],?_⟩
  decide +kernel

end FourColor.FiveRingReturn
