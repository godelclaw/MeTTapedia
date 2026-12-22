import MettapediaFourColor.LocalLadderRow

/-! Each layer delivers its ordered set of columns to the next one. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

def row (k : ℕ) (b : Bool) (i : ℕ) := line b (k := k) ⟨min i (h k),by omega⟩
def upstream (k : ℕ) (b : Bool) : ℕ → I k → V k
  | 0 => cap b
  | i+1 => row k b i

theorem row_height (b : Bool) {i : ℕ} (a : i ≤ h k) (x : I k) :
    level b (row k b i x) = i+1 := by rw [row,line_level]; simp [a]

theorem before_height (b : Bool) {i : ℕ} (a : i ≤ h k) (x : I k) :
    level b (upstream k b i x) = i := by
  cases i with
  | zero => simp [upstream,cap,post,level]
  | succ i => exact row_height b (by omega) x

theorem row_inj (k : ℕ) (b : Bool) (i : ℕ) : Function.Injective (row k b i) := by
  intro j u e
  simpa [row,line,bar] using e

theorem wire_adj (b : Bool) {i : ℕ} (a : i ≤ h k) (x : I k) :
    (graph k).Adj (row k b i x) (upstream k b i x) := by
  cases i with
  | zero => exact (edge_end b x).symm
  | succ i =>
    unfold upstream row
    exact (edge_line b (by simp only; omega) x).symm

theorem rung_adj (b : Bool) {i : ℕ} (a : i ≤ h k) (x : I k) :
    (graph k).Adj (row k b i x) (row k b i (mate i x)) := by
  simp only [row,min_eq_left a]
  exact rung_line _ _ _

theorem row_cases (b : Bool) {i : ℕ} (a : i ≤ h k) {v : V k} (e : level b v = i + 1) :
    ∃ x, v = row k b i x := by
  rcases v with ⟨t,j⟩|⟨p,q,x⟩|⟨p,q,y⟩
  · have u : index b t = ⟨min i (h k),by omega⟩ :=
      Fin.ext (by simp only [level] at e; simp only; omega)
    exact ⟨j,by rw [row,line,← u,index_index]; rfl⟩
  · simp only [level] at e; split at e <;> omega
  simp only [level] at e; split at e <;> omega

end
end FourColor.Augment.Local.Ladder
