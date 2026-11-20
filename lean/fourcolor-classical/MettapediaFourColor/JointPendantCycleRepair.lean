import MettapediaFourColor.PendantPathRepair

/-!
# A cycle with jointly repaired pendant paths

The first attached path has two vertices and the second has one. Shared
exterior observations force compatible different root colours. All other
attached paths and the cycle may have arbitrary length. The resulting
nonconstant forbidden cycle colours supply complete reconstruction.
-/
namespace FourColor.JointPendantCycleRepair
open SimpleGraph Color

noncomputable section

abbrev length {n : ℕ} (other : Fin n → ℕ) : Fin (n + 2) → ℕ :=
  Fin.cases 1 (Fin.cases 0 other)

@[simp] theorem length_zero {n : ℕ} (other : Fin n → ℕ) : length other 0 = 1 := by
  simp [length]

instance {n : ℕ} (other : Fin n → ℕ) : NeZero (length other 0) :=
  ⟨by rw [length_zero]; decide⟩

abbrev Arm {n : ℕ} (other : Fin n → ℕ) := Σ i : Fin (n + 2), Fin (length other i + 1)
abbrev Vertex {n : ℕ} (other : Fin n → ℕ) := Fin (n + 2) ⊕ Arm other

def graph {n : ℕ} (other : Fin n → ℕ) : SimpleGraph (Vertex other) where
  Adj
    | .inl i, .inl j => (cycleGraph (n + 2)).Adj i j
    | .inl i, .inr j | .inr j, .inl i => i = j.1 ∧ j.2.val = 0
    | .inr i, .inr j => i.1 = j.1 ∧
        (i.2.val + 1 = j.2.val ∨ j.2.val + 1 = i.2.val)
  symm := ⟨by
    rintro (i | i) (j | j) edge
    · exact (cycleGraph _).adj_symm edge
    · exact edge
    · exact edge
    · exact ⟨edge.1.symm,edge.2.symm⟩⟩
  loopless := ⟨by
    rintro (i | i) edge
    · exact (cycleGraph _).loopless.irrefl _ edge
    · rcases edge.2 with first | last <;> omega⟩

instance {n : ℕ} (other : Fin n → ℕ) : DecidableRel (graph other).Adj := by
  rintro (i | i) (j | j) <;> dsimp only [graph] <;> infer_instance

private theorem fourth : ∀ a b c : Color, ∃ d : Color, d ≠ a ∧ d ≠ b ∧ d ≠ c :=
  by decide +kernel

private theorem shared_choice : ∀ hub x y t : Color,
    x ≠ hub → y ≠ hub → t ≠ hub →
    ∃ a b z : Color, a ≠ hub ∧ a ≠ x ∧ b ≠ hub ∧ b ≠ x ∧ b ≠ y ∧
      a ≠ b ∧ z ≠ hub ∧ z ≠ y ∧ z ≠ t ∧ a ≠ z := by
  intro hub x y t _xh yh _th
  by_cases same : x = y
  · subst y
    obtain ⟨b,bh,bx,bt⟩ := fourth hub x t
    obtain ⟨a,ah,ax,ab⟩ := fourth hub x b
    exact ⟨a,b,b,ah,ax,bh,bx,bx,ab,bh,bx,bt,ab⟩
  · obtain ⟨b,bh,bx,by_⟩ := fourth hub x y
    obtain ⟨z,zh,zy,zt⟩ := fourth hub y t
    exact ⟨y,b,z,yh,(fun equal => same equal.symm),bh,bx,by_,by_.symm,zh,zy,zt,zy.symm⟩

theorem repair {n : ℕ} (other : Fin n → ℕ) (hub : Color)
    (blocked : ∀ i : Fin (n + 2), Fin (length other i) → Color)
    (left right : Fin (n + 2) → Color)
    (first_same : blocked 0 0 = left 0) (shared : right 0 = left 1)
    (left_ne : ∀ i, left i ≠ hub) (right_ne : ∀ i, right i ≠ hub) :
    ∃ C : (graph other).Coloring Color, (∀ v, C v ≠ hub) ∧
      ∀ i, PendantPathRepair.Fits hub (blocked i) (left i) (right i)
        (fun j => C (.inr ⟨i,j⟩)) := by
  obtain ⟨a,b,z,ah,ax,bh,bx,by_,ab,zh,zy,zt,az⟩ := shared_choice hub
    (left 0) (right 0) (right 1) (left_ne 0) (right_ne 0) (right_ne 1)
  let other_fields : ∀ k : Fin n, Fin (other k + 1) → Color := fun k =>
    (PendantPathRepair.repair hub (blocked k.succ.succ)
      (left k.succ.succ) (right k.succ.succ)).choose
  have other_fits (k : Fin n) : PendantPathRepair.Fits hub (blocked k.succ.succ)
      (left k.succ.succ) (right k.succ.succ) (other_fields k) :=
    (PendantPathRepair.repair hub _ _ _).choose_spec
  let arms : ∀ i : Fin (n + 2), Fin (length other i + 1) → Color :=
    Fin.cases ![a,b] (Fin.cases (fun _ => z) other_fields)
  have fits (i) : PendantPathRepair.Fits hub (blocked i) (left i) (right i) (arms i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨?_,?_,?_,?_,?_⟩
      · intro j
        fin_cases j
        · exact ah
        · exact bh
      · intro j
        fin_cases j
        change a ≠ blocked 0 0
        simpa only [first_same] using ax
      · exact bx
      · exact by_
      · intro j k edge
        fin_cases j <;> fin_cases k
        · omega
        · exact ab
        · exact ab.symm
        · omega
    · refine Fin.cases ?_ (fun k => other_fits k) j
      refine ⟨fun _ => zh,?_,?_,zt,?_⟩
      · intro j
        exact Fin.elim0 j
      · change z ≠ left 1
        simpa only [shared] using zy
      · intro j k edge
        have first : j.val = 0 := by
          have bound := j.isLt
          change j.val < 1 at bound
          omega
        have last : k.val = 0 := by
          have bound := k.isLt
          change k.val < 1 at bound
          omega
        omega
  let observed (i : Fin (n + 2)) : Color := arms i 0
  have nonzero (i) : observed i ≠ hub := (fits i).1 0
  have changes : ¬ ∀ i, observed i = observed 0 := by
    intro same
    have equal := same 1
    change z = a at equal
    exact az equal.symm
  obtain ⟨cycle,cycle_fits⟩ := CycleBoundaryRepair.nonconstant hub observed nonzero changes
  let value : Vertex other → Color := Sum.elim cycle (fun i => arms i.1 i.2)
  let C : (graph other).Coloring Color := .mk value (by
    rintro (i | ⟨i,k⟩) (j | ⟨j,l⟩) edge
    · exact cycle.valid edge
    · rcases edge with ⟨rfl,zero⟩
      have same : l = 0 := Fin.ext zero
      subst l
      exact (cycle_fits _).2
    · rcases edge with ⟨rfl,zero⟩
      have same : k = 0 := Fin.ext zero
      subst k
      exact (cycle_fits _).2.symm
    · rcases edge with ⟨rfl,step⟩
      exact (fits i).2.2.2.2 k l step)
  refine ⟨C,?_,fits⟩
  rintro (i | ⟨i,j⟩)
  · exact (cycle_fits i).1
  · exact (fits i).1 j

end
end FourColor.JointPendantCycleRepair
