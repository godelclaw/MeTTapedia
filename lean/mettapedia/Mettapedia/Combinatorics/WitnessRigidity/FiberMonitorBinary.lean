import Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorDead

/-!
# The additive structure of parity observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
open Finset CrossRead SkipProgram ResidualMemory
open scoped Classical

noncomputable section


variable {I Q A : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {M : Machine I Q} {q l b r : ℕ} {f g : Test I}

variable {B : Type} {v : I → B} {U V : Finset I} {x y : Bits I} {i : I} {a : B}

variable [AddCancelCommMonoid B]

def Binary (v : I → B) := ∀ i, v i + v i = 0

def flips (x y : Bits I) : Bits I := fun i => xor (x i) (y i)

omit [Fintype I] in
theorem Binary.sum (hv : Binary v) (x y : Bits I) (U : Finset I) :
    tally v U (flips x y) = tally v U x + tally v U y := by
  rw [tally,tally,tally,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold flips
  cases x i <;> cases y i <;> simp [hv i]

theorem zero_mem (v : I → B) (U : Finset I) : 0 ∈ forms v U :=
  mem_forms.mpr ⟨fun _ => false,by simp [tally]⟩

theorem Binary.add (hv : Binary v) {b c : B} (hb : b ∈ forms v U) (hc : c ∈ forms v U) :
    b+c ∈ forms v U := by
  obtain ⟨x,rfl⟩ := mem_forms.mp hb
  obtain ⟨y,rfl⟩ := mem_forms.mp hc
  exact mem_forms.mpr ⟨_,hv.sum x y U⟩

theorem Binary.twice (hv : Binary v) {b : B} (hb : b ∈ forms v U) : b+b = 0 := by
  obtain ⟨x,rfl⟩ := mem_forms.mp hb
  rw [← hv.sum]
  simp [flips,tally]

theorem solution (h : cell v a x) (U : Finset I) :
    tally v Uᶜ x ∈ feasible v a U :=
  mem_feasible.mpr ⟨mem_forms.mpr ⟨x,rfl⟩,x,(tally_total v x U).symm.trans h⟩

theorem solvable (v : I → B) (a : B) (U : Finset I) :
    (feasible v a U).Nonempty ↔ ∃ x, cell v a x := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨hb,y,hy⟩ := mem_feasible.mp hb
    obtain ⟨x,rfl⟩ := mem_forms.mp hb
    have hh : sectionAt (cell v a) U x y := by rw [cell,section_test];exact hy
    exact ⟨_,hh⟩
  exact fun ⟨x,hx⟩ => ⟨_,solution hx _⟩
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
