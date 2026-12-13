import MettapediaFourColor.FiveRingTransport

/-!
# Seven is sharp

A run of four entries on one side of the pairing forces three on the
other side, then two, then one. Opposing runs can force incompatible
values at the same vertex after three steps from each end.
-/
namespace FourColor.FiveRingReturn
open FiveCylinder FiveBandPalette

theorem row_chain {n : ℕ} {a b : Word} : Run n a b ↔
    ∃ f : Fin (n+1) → Word, f 0 = a ∧ f (Fin.last n) = b ∧
      (∀ j, rim (f j)) ∧ ∀ i : Fin n, joins (f i.castSucc) (f i.succ) := by
  constructor
  · intro h
    induction h with
    | start r => exact ⟨fun _ => _,rfl,rfl,fun _ => r,fun i => Fin.elim0 i⟩
    | @step n a b c _ edge ih =>
      obtain ⟨f,first,last,rings,bands⟩ := ih
      refine ⟨Fin.snoc f c,?_,by simp,?_,?_⟩
      · change Fin.snoc (α := fun _ => Word) f c (Fin.castSucc (0 : Fin (n+1))) = a
        rw [Fin.snoc_castSucc,first]
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa using edge.2.1
        · simpa using rings i
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last,last]
          exact edge
        · rw [Fin.snoc_castSucc,Fin.succ_castSucc,Fin.snoc_castSucc]
          exact bands i
  · rintro ⟨f,rfl,rfl,rings,bands⟩
    induction n with
    | zero => exact .start (rings 0)
    | succ n ih =>
      have path := ih (fun i => f i.castSucc) (fun i => rings _)
        (fun i => by simpa only [Fin.succ_castSucc] using bands i.castSucc)
      exact path.step (bands (Fin.last n))

private theorem force_side {a b : Word} (ab : joins a b) {i : Column} {t : Bool}
    (l : side 0 (a i) = t) (r : side 0 (a (i + 1)) = t) : side 0 (b i) = !t := by
  have ne := triangle 0 _ _ _ (ab.1 i) (ab.2.2 i).1 (ab.2.2 i).2 (l.trans r.symm)
  rw [l] at ne
  exact (by decide : ∀ x y : Bool, x ≠ y → x = !y) _ _ ne

private theorem back_side {a b : Word} (ab : joins a b) {i : Column} {t : Bool}
    (l : side 0 (b i) = t) (r : side 0 (b (i + 1)) = t) : side 0 (a (i + 1)) = !t :=
  force_side (flipped ab) l r

def leftEnd : Word := ![0,1,0,1,2]
def rightEnd : Word := ![2,0,3,2,3]

theorem threshold : Run 7 leftEnd rightEnd ∧ ¬Run 6 leftEnd rightEnd := by
  constructor
  · exact transport (k := 0) le_rfl (by unfold rim; decide +kernel)
      (by unfold rim; decide +kernel) ⟨0,rfl,rfl⟩ ⟨2,rfl,rfl⟩
  intro sixBands
  obtain ⟨f,front,back,_,edge⟩ := row_chain.mp sixBands
  have first : joins leftEnd (f 1) := by rw [← front]; exact edge 0
  have last : joins (f 5) rightEnd := by rw [← back]; exact edge 5
  have l0 := force_side (i := 0) (t := true) first rfl rfl
  have l1 := force_side (i := 1) (t := true) first rfl rfl
  have l2 := force_side (i := 2) (t := true) first rfl rfl
  have r2 := back_side (i := 2) (t := false) last rfl rfl
  have r3 := back_side (i := 3) (t := false) last rfl rfl
  have r4 := back_side (i := 4) (t := false) last rfl rfl
  have l : side 0 (f 3 0) = false := force_side (edge 2)
    (force_side (edge 1) l0 l1) (force_side (edge 1) l1 l2)
  have r : side 0 (f 3 0) = true := back_side (i := 4) (edge 3)
    (back_side (edge 4) r2 r3) (back_side (edge 4) r3 r4)
  exact Bool.false_ne_true (l.symm.trans r)

end FourColor.FiveRingReturn
