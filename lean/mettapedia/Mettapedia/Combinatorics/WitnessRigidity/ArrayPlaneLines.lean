import Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneSlopes

/-!
# Unique intersections and translation of lines
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
open Finset Nibble Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}

variable {d s m q w u' : ℕ} {α β γ : ℝ}


variable {i j : Fin d} {x y : Pt s} {a b : Line s d}

def along (a : Line s d) (t : ZMod s) : Pt s :=
  (t,a.2+(a.1.val:ZMod s)*t)

theorem along_inj (a : Line s d) : Function.Injective (along a) :=
  fun _ _ h => congrArg Prod.fst h

theorem along_mem (a : Line s d) (t : ZMod s) : a ∈ trace d (along a t) := by
  rw [trace_mem]
  simp [height,along]

theorem along_eq (ha : a ∈ trace d x) : along a x.1 = x := by
  apply Prod.ext
  · rfl
  change a.2 + (a.1.val:ZMod s)*x.1 = x.2
  rw [← trace_mem.mp ha,height,sub_add_cancel]

theorem height_add (i : Fin d) (x y : Pt s) :
    height i (x+y) = height i x + height i y := by
  simp only [height,Prod.fst_add,Prod.snd_add]
  ring

theorem Good.meet (g : Good s d) (hn : a.1 ≠ b.1) :
    ∃ x : Pt s, a ∈ trace d x ∧ b ∈ trace d x := by
  obtain ⟨z,hz⟩ := g _ _ hn
  refine ⟨along a (z*(b.2-a.2)),along_mem ..,trace_mem.mpr ?_⟩
  unfold height along
  dsimp only
  calc
    _ = a.2 + ((a.1.val:ZMod s)-b.1.val)*z*(b.2-a.2) := by ring
    _ = _ := by rw [hz]; ring

theorem Good.unique (g : Good s d) (hne : a ≠ b) (ha : a ∈ trace d x) (hb : b ∈ trace d x)
    (ha' : a ∈ trace d y) (hb' : b ∈ trace d y) : x = y := by
  have hn : a.1 ≠ b.1 := by
    intro he
    exact hne (Prod.ext he (by rw [← trace_mem.mp ha,← trace_mem.mp hb,he]))
  obtain ⟨z,hz⟩ := g _ _ hn
  have hh (t : Pt s) (h₁ : a ∈ trace d t) (h₂ : b ∈ trace d t) : (b.2-a.2)*z = t.1 := by
    rw [← trace_mem.mp h₁,← trace_mem.mp h₂]
    calc
      _ = ((a.1.val:ZMod s)-b.1.val)*z*t.1 := by unfold height; ring
      _ = _ := by rw [hz,one_mul]
  have he := (hh x ha hb).symm.trans (hh y ha' hb')
  exact (along_eq ha).symm.trans ((congrArg (along a) he).trans (along_eq ha'))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
