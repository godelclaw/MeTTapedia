import Mettapedia.Combinatorics.WitnessRigidity.TropicalMenuCapacity

/-!
# Word prices and an exact cost for a shared label
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PriceRegister
open Finset Priced SpokeFit TropicalMenu
open scoped Classical

variable {W : Type*} {n m : ℕ} {u v x : Fin n → W} {tag : (Fin n → W) → ℕ}

def full (_ _ : W) := True

noncomputable def mismatch (a b : W) : ℝ := if a = b then 0 else 1

noncomputable def charge (tag : (Fin n → W) → ℕ) (u : Fin n → W) : ℝ :=
  (n+1 : ℝ) * tag u

noncomputable def bill (tag : (Fin n → W) → ℕ) := shift (total mismatch n) (charge tag)

theorem bounds (u v : Fin n → W) :
    0 ≤ total mismatch n u v ∧ total mismatch n u v ≤ (n : ℝ) := by
  constructor
  · exact sum_nonneg (fun _ _ => by unfold mismatch; split <;> simp)
  have e : ∑ _ : Fin n, (1 : ℝ) = n := by simp
  exact le_trans (sum_le_sum (fun _ _ => by unfold mismatch; split <;> simp)) e.le

theorem same (u : Fin n → W) : total mismatch n u u = 0 := by
  simp [total,mismatch]

theorem diff (h : u ≠ v) : 0 < total mismatch n u v := by
  obtain ⟨i,ne⟩ : ∃ i, u i ≠ v i := by
    by_contra! h'
    exact h (funext h')
  apply sum_pos'
  · intro j _
    unfold mismatch
    split <;> simp
  exact ⟨i,mem_univ _,by simp [mismatch,ne]⟩

theorem cheaper (h : tag u < tag v) (x : Fin n → W) :
    bill tag u x < bill tag v x := by
  have cmp : (tag u : ℝ) + 1 ≤ tag v := by exact_mod_cast h
  have le := mul_le_mul_of_nonneg_left cmp (by positivity : 0 ≤ (n : ℝ) + 1)
  unfold bill shift charge
  linarith [(bounds u x).2,(bounds v x).1]

theorem private_iff {s : Finset (Fin n → W)} :
    Private (repeatTest full n) (bill tag) s ↔ ∀ u ∈ s, ∀ v ∈ s, tag u = tag v := by
  constructor
  · intro h u hu v hv
    obtain ⟨x,_,a⟩ := h u hu
    obtain ⟨y,_,b⟩ := h v hv
    rcases lt_trichotomy (tag u) (tag v) with e | e | e
    · exact congrArg tag (b u hu (fun _ => trivial) (cheaper e y).le)
    · exact e
    exact congrArg tag (a v hv (fun _ => trivial) (cheaper e x).le).symm
  intro h u hu
  refine ⟨u,fun _ => trivial,fun v hv _ le => ?_⟩
  by_contra ne
  simp only [bill,shift,charge,h v hv u hu,same,add_le_add_iff_right] at le
  exact (diff ne).not_ge le

end Mettapedia.Combinatorics.WitnessRigidity.PriceRegister
