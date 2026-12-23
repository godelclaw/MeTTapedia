import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportTail

/-!
# A single unmatched pair of labels at the truncation boundary
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


variable {n : ℕ}

def pivot (i : Fin n) (b : Bool) : World n := (i.succ,b,2)

theorem pivot_link (i : Fin n) (b : Bool) : link (pivot i b) = .inl (i,!b) := by
  rw [link_cell]
  exact Or.inr (Or.inr (by simp [pivot]))

def piece (i : Fin n) (b : Bool) := tail n (i.val+1) b

def unit (i : Fin n) : ℝ := (denom (n-(i.val+1)) : ℝ)⁻¹

theorem pivot_mass (i : Fin n) (b : Bool) : piece i b (pivot i b) = unit i := by
  simp [piece,tail,pivot,unit,freq]

theorem cut_equal (i : Fin n) :
    Equal (piece i false - atom (pivot i false) (unit i))
      (piece i true - atom (pivot i true) (unit i)) link link := by
  rintro (⟨j,b⟩|⟨l,x⟩)
  · rw [mass_sub,mass_sub,atom_mass,atom_mass,link_mass,link_mass,pivot_link,pivot_link]
    cases b <;> by_cases he : j = i
    · subst j
      simp [piece,tail,unit,freq_step]
      ring
    · have hne : j.val ≠ i.val := mt Fin.ext he
      simp [piece,tail,freq_step,hne,Ne.symm he]
      ring
    · subst j
      simp [piece,tail,unit,freq_step]
      ring
    have hne : j.val ≠ i.val := mt Fin.ext he
    simp [piece,tail,freq_step,hne,Ne.symm he]
    ring
  rw [mass_sub,mass_sub,atom_mass,atom_mass,end_mass,end_mass,pivot_link,pivot_link]
  simp [piece,tail]

theorem cut_price (i : Fin n) :
    value (piece i false) (piece i true) (miss link link) ≤ unit i := by
  have hn : 0 ≤ unit i := by unfold unit; positivity
  obtain ⟨π,hπ,he,_⟩ := replace_one (tail_law (Nat.succ_le_of_lt i.isLt) false)
    (tail_law (Nat.succ_le_of_lt i.isLt) true) hn (pivot_mass i false).ge
    (pivot_mass i true).ge (cut_equal i)
  apply (value_le (tail_law (Nat.succ_le_of_lt i.isLt) false)
    (tail_law (Nat.succ_le_of_lt i.isLt) true) hπ _).trans
  exact he.le.trans (mul_le_of_le_one_right hn ((unit_miss _ _) _ _).2)

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
