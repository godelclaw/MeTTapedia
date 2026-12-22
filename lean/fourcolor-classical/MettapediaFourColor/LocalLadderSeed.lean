import MettapediaFourColor.LocalLadderAlign

/-! Face representatives from the cap edges, horizontal rungs and internal ladder rectangles. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

abbrev Codes (k : ℕ) :=
  ((Bool × I k) ⊕ (Fin (h k - 1) × J k)) ⊕ (Bool × Fin (m k - 4))

def eastAt (t : ℕ) (i : J k) : I k := ⟨2*i.val+1-t%2,by omega⟩

def name : Codes k → Tag k
  | .inl (.inl (b,j)) => gap (if b then h k+1 else 0) j
  | .inl (.inr (t,i)) => .inl (t.val+1, eastAt t i)
  | .inr (b,x) => .inr (b,x.val+1)

theorem name_inj (k : ℕ) : Function.Injective (name (k := k)) := by
  have two : 2 ≤ h k := by unfold h; omega
  rintro ((⟨b,i⟩|⟨t,i⟩)|⟨b,x⟩) ((⟨c,j⟩|⟨u,j⟩)|⟨c,y⟩)
  · intro e
    have d : i = j := gap_index e
    subst j
    cases b <;> cases c <;> simp only [name,gap,Sum.inl.injEq,Prod.mk.injEq,
      ite_true,Bool.false_eq_true,ite_false] at e ⊢ <;>
        first | rfl | split_ifs at e <;> first | exact False.elim e.1 | omega
  · intro e
    simp only [name,gap,Sum.inl.injEq,Prod.mk.injEq] at e
    split_ifs at e <;> first | exact False.elim e.1 | omega
  · exact nofun
  · intro e
    simp only [name,gap,Sum.inl.injEq,Prod.mk.injEq] at e
    split_ifs at e <;> first | exact False.elim e.1 | omega
  · simp only [name,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,eastAt,Fin.ext_iff]
    omega
  · exact nofun
  · exact nofun
  · exact nofun
  simp [name,Fin.ext_iff]

theorem seed (k : ℕ) (c : Codes k) : ∃ d : D k, label d = name c := by
  rcases c with (⟨b,j⟩|⟨t,i⟩)|⟨b,x⟩
  · cases b
    · refine ⟨(bar (endAt k false) (next j),0),?_⟩
      change gap 0 (prev (next j)) = gap 0 j
      rw [prev_next]
    exact ⟨(bar (endAt k true) j,2),rfl⟩
  · let r : Row k := ⟨t.val,by omega⟩
    refine ⟨(bar r (eastAt t i),2),?_⟩
    change gap (t.val+1) (eastAt t i) = _
    have a : east t (eastAt t i) := by simp only [east,eastAt]; omega
    rw [gap,Nat.add_sub_cancel,ite_eq_left a]
    rfl
  let y : Y k := ⟨x.val+1,by omega⟩
  refine ⟨(tie b false y,1),?_⟩
  change panel b (lo y) = _
  rw [panel,ite_eq_right (by simp only [lo,y]; omega),
    ite_eq_right (by simp only [lo,y]; omega)]
  rfl

end
end FourColor.Augment.Local.Ladder
