import Mettapedia.Combinatorics.WitnessRigidity.InteriorExclusion

/-!
# The only remaining nonempty cells are singletons
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


open SignCode

theorem single_visible (p : Pivot f Y) (z : visibleRank f Y = 0)
    (hy : y ⊆ Y) (ne : y ≠ ∅) : (cell f Y y).card = 1 := by
  obtain ⟨x,hx⟩ := p.nonempty hy
  have eq (w) (hw : w ∈ cell f Y y) (i : ι) : bit F i w = predict f Y i y := by
    obtain ⟨fw,t⟩ := mem_cell.mp hw
    have d : outside Y (residual f Y i) ∈ seen Y (residualSpace f Y) :=
      ⟨_,⟨_,p.centered_bit i,rfl⟩,rfl⟩
    rw [Submodule.finrank_eq_zero.mp z, Submodule.mem_bot] at d
    have zn : residual f Y i w = 0 :=
      (keep_eq (P := fun x => x ∩ Y ≠ ∅) (t.trans_ne ne)).symm.trans (congrFun d w)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp zn).resolve_left fw)).trans (predict_eq t f i)
  apply card_eq_one.mpr
  refine ⟨x,eq_singleton_iff_unique_mem.mpr ⟨hx,fun w hw => ?_⟩⟩
  exact ext_bit (K := F) (fun i => (eq w hw i).trans (eq x hx i).symm)

theorem no_narrow (a : Window f (n+1)) (h : Narrow f n)
    (signs : Checks (library f) (target f)) : False := by
  obtain ⟨Y,p,t⟩ := pivot_exact a.1 a.pos a.2.1
  obtain ⟨big,lt⟩ := a.large
  have r := reduced_rank a h signs p t
  have z := no_partial p (fun _ => lights_four p h t) r (by omega) (by rw [t]; exact a.2.1)
    (fun _ hi => low_branch h p t hi)
  obtain ⟨w,e,d⟩ := coherent_extension (checks_iff.mp signs)
  have b := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 2 < Y.card by omega)
  exact conflict d e p b (fun _ h ne => single_visible p z h ne) (by rwa [t]) (by rw [t]; exact a.2.1)

/-- An indicator has at most three extra affine parameters anywhere
in the open interval below twice minimum. -/
theorem no_window (ind : Indicator f) (m : ℕ) : ¬ Window (twist f) m := by
  induction m generalizing f with
  | zero =>
    intro h
    have := h.large
    omega
  | succ n ih =>
    intro h
    obtain ⟨_,a,b,c⟩ := h.represent ind (by
      intro i v
      rw [cut_twist]
      exact ih (indicator_cut ind i v))
    exact no_narrow a b c

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
