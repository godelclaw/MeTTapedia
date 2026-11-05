import MettapediaFourColor.FiveCylinderTransport

/-!
# Geometry keeps the two-track cylinder fillings independent

The tracks occupy alternate rows. Within a row their two centres are two
columns apart; the terminal centre avoids both incoming stars. These are
actual adjacency exclusions, independent of any colouring.
-/
namespace FourColor.FiveCylinder
open CylinderDarts EulerianSphere FanHoleSite FanHoleBatch
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

def offset (b : Bool) : Column := if b then 1 else -1
theorem offset_injective : Function.Injective offset := by decide +kernel
theorem offsets_separate (p : Column) (a b : Bool) (different : a ≠ b) :
    p + offset a ≠ p + offset b + 1 ∧ p + offset b ≠ p + offset a + 1 := by
  revert p a b
  decide +kernel
theorem cap_separate (p : Column) (b : Bool) :
    p+2 ≠ p+offset b ∧ p+offset b ≠ (p+2)+1 := by
  revert p b
  decide +kernel

def bottom (n : ℕ) : Site (R (2*n+1)) :=
  bottomSite (2*n+1) cycle 0 no_fixed cyclic no_two (phase (n+1)+3)
theorem bottom_hub (n : ℕ) : (bottom n).hub =
    .inl (Fin.last (2*n+2),phase (n+1)+3) := bottomSite_hub _ _ _ _ _ _ _

def sites (n : ℕ) : Bool ⊕ (Fin (n+1) × Bool) → Site (R (2*n+1))
  | .inl false => topPole (2*n+1) 3
  | .inl true => bottom n
  | .inr (j,b) => transportSite n j b

theorem transport_injective (n : ℕ) :
    Function.Injective (fun p : Fin (n+1) × Bool => (transportSite n p.1 p.2).hub) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ same
  simp only [transport_hub,Sum.inl.injEq,Prod.mk.injEq] at same
  have ij : i = j := by
    apply Fin.ext
    have rows := congrArg Fin.val same.1
    change 2*i.val+1 = 2*j.val+1 at rows
    omega
  subst j
  have ab := add_left_cancel same.2
  exact Prod.ext rfl (offset_injective ab)

theorem transport_separate (n : ℕ) (i j : Fin (n+1)) (a b : Bool)
    (different : (i,a) ≠ (j,b)) :
    ¬ (rotationPrimalGraph (R (2*n+1))).Adj (transportSite n i a).hub (transportSite n j b).hub := by
  intro edge
  rw [transport_hub,transport_hub] at edge
  obtain same | next | prev := row_adjacent_cases (2*n+1) cycle 0 no_fixed _ _ _ _ edge
  · have ij : i = j := by
      apply Fin.ext
      have rows := congrArg Fin.val same.1
      change 2*i.val+1 = 2*j.val+1 at rows
      omega
    subst j
    have ab : a ≠ b := fun h => different (Prod.ext rfl h)
    have sep := offsets_separate (phase i.val) a b ab
    simp only [cycle_apply] at same
    rcases same.2 with h | h
    · exact sep.2 h
    · exact sep.1 h
  · have rows := next.1
    change 2*i.val+1+1 = 2*j.val+1 at rows
    omega
  · have rows := prev.1
    change 2*j.val+1+1 = 2*i.val+1 at rows
    omega

theorem top_transport_separate (n : ℕ) (j : Fin (n+1)) (b : Bool) :
    ¬ (rotationPrimalGraph (R (2*n+1))).Adj (topPole (2*n+1) 3).hub (transportSite n j b).hub := by
  rw [topPole_hub,transport_hub]
  intro edge
  have row := pole_row (2*n+1) _ _ edge
  have vals := congrArg Fin.val row
  change 2*j.val+1 = 0 at vals
  omega

theorem bottom_transport_separate (n : ℕ) (j : Fin (n+1)) (b : Bool) :
    ¬ (rotationPrimalGraph (R (2*n+1))).Adj (transportSite n j b).hub (bottom n).hub := by
  rw [bottom_hub,transport_hub]
  intro edge
  have bound := j.isLt
  obtain same | next | prev := row_adjacent_cases (2*n+1) cycle 0 no_fixed _ _ _ _ edge
  · have vals := congrArg Fin.val same.1
    change 2*j.val+1 = 2*n+2 at vals
    omega
  · have rows := next.1
    change 2*j.val+1+1 = 2*n+2 at rows
    have jn : j.val = n := by omega
    have col : phase (n+1)+3 = phase n+2 := by rw [phase_succ]; abel
    rw [jn,col] at next
    simp only [cycle_apply] at next
    have sep := cap_separate (phase n) b
    rcases next.2 with h | h
    · exact sep.1 h
    · exact sep.2 h
  · have rows := prev.1
    change 2*n+2+1 = 2*j.val+1 at rows
    omega

theorem top_bottom_separate (n : ℕ) :
    ¬ (rotationPrimalGraph (R (2*n+1))).Adj (topPole (2*n+1) 3).hub (bottom n).hub := by
  rw [topPole_hub,bottom_hub]
  intro edge
  have row := pole_row (2*n+1) _ _ edge
  have vals := congrArg Fin.val row
  change 2*n+2 = 0 at vals
  omega

theorem independent (n : ℕ) : Independent (R (2*n+1)) (sites n) := by
  intro i j different
  rcases i with a | ⟨i,a⟩ <;> rcases j with b | ⟨j,b⟩
  · cases a <;> cases b
    · exact False.elim (different rfl)
    · exact ⟨by simp [sites,topPole_hub,bottom_hub],top_bottom_separate n⟩
    · exact ⟨by simp [sites,topPole_hub,bottom_hub],fun h => top_bottom_separate n h.symm⟩
    · exact False.elim (different rfl)
  · cases a
    · exact ⟨by simp [sites,topPole_hub,transport_hub],top_transport_separate n j b⟩
    · refine ⟨?_,fun h => bottom_transport_separate n j b h.symm⟩
      intro same
      simp only [sites,bottom_hub,transport_hub] at same
      have rows := congrArg (fun x : Row (2*n+1) × Column => x.1.val) (Sum.inl.inj same)
      change 2*n+2 = 2*j.val+1 at rows
      omega
  · cases b
    · exact ⟨by simp [sites,topPole_hub,transport_hub],fun h => top_transport_separate n i a h.symm⟩
    · refine ⟨?_,bottom_transport_separate n i a⟩
      intro same
      simp only [sites,bottom_hub,transport_hub] at same
      have rows := congrArg (fun x : Row (2*n+1) × Column => x.1.val) (Sum.inl.inj same)
      change 2*i.val+1 = 2*n+2 at rows
      omega
  · have diff : (i,a) ≠ (j,b) := fun h => different (congrArg Sum.inr h)
    exact ⟨fun h => diff (transport_injective n h),transport_separate n i j a b diff⟩

end
end FourColor.FiveCylinder
