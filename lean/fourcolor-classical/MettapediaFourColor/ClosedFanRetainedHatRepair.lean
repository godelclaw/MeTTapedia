import MettapediaFourColor.ClosedFanRetainedHatPath
import MettapediaFourColor.KempePaletteTransport

/-!
# One physical exchange when a closed fan retains its final hat

The common end vertex has exactly the two end hats as possible exterior
neighbours. Their colours exclude the last free colour, so the relevant
Kempe component is an actual singleton. Its exchange supplies the complete
joint path reconstruction at every positive width. No planar separation
or successful exterior-colouring choice is assumed.
-/
namespace FourColor.ClosedFanRetainedHatRepair

open Color SimpleGraph PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

theorem reset {W : Type*} {H : SimpleGraph W} (C : H.Coloring Color)
    (tip : W) (b : Color) (allowed : ∀ w, H.Adj tip w → C w ≠ b) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 1 ∧ D tip = b ∧
      ∀ w, w ≠ tip → D w = C w := by
  classical
  by_cases already : C tip = b
  · exact ⟨C,.refl C,by change (0 : ℕ) ≤ 1; decide,already,fun _ _ => rfl⟩
  let K := (C.bicoloredSubgraph (C tip) b).connectedComponentMk ⟨tip,Or.inl rfl⟩
  have root : tip ∈ C.kempeComponentSet (C tip) b K := C.mem_kempeComponentSet_self _
  have closed : ∀ x ∈ [tip], ∀ y, H.Adj x y →
      (C y = C tip ∨ C y = b) → y ∈ [tip] := by
    intro x member y edge active
    obtain rfl := List.mem_singleton.mp member
    exact (active.elim (fun same => C.valid edge same.symm) (allowed y edge)).elim
  let D := C.swapOnKempeComponent (C tip) b K
  have values (w : W) : D w = if w = tip then b else C w := by
    rw [show D w = if w ∈ [tip] then Equiv.swap (C tip) b (C w) else C w from
      C.swap_apply_of_chain _ _ K [tip] (by simp)
        (by intro x member; obtain rfl := List.mem_singleton.mp member; exact Or.inl rfl)
        closed (by simp) root w]
    simp only [List.mem_singleton]
    split_ifs with same
    · rw [same,Equiv.swap_apply_left]
    · rfl
  exact ⟨D,.cons (.switch C _ _ K) (.refl D),by change (1 : ℕ) ≤ 1; decide,
    by rw [values,ite_eq_left rfl],fun w away => by rw [values,ite_eq_right away]⟩

theorem repair {k : ℕ} {W : Type*} {H : SimpleGraph W}
    (tip : W) (hats : Fin (k + 2) → W) (frees : Fin (k + 1) → W)
    (star : ∀ w, H.Adj tip w → w = hats 0 ∨ w = hats (Fin.last (k + 1)))
    (C : H.Coloring Color) (u v : Color)
    (tipHub : C tip ≠ u) (tipHat : C tip ≠ v) (hatHub : v ≠ u)
    (atHat : ∀ i : Fin (k + 1), C (hats i.castSucc) = u)
    (atLastHat : C (hats (Fin.last (k + 1))) = v)
    (freeHub : C (frees (Fin.last k)) ≠ u)
    (freeHat : C (frees (Fin.last k)) ≠ v) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 1 ∧
      ∃ F : (target H tip tip tip hats frees).Coloring Color,
        ∀ w, F (.inl w) = D w := by
  classical
  obtain ⟨D,h,length,dt,away⟩ := reset C tip (C (frees (Fin.last k))) (by
    intro w edge
    rcases star w edge with rfl | rfl
    · have zero : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := Fin.ext rfl
      rw [← zero,atHat]
      exact freeHub.symm
    · rw [atLastHat]
      exact freeHat.symm)
  have dh (i : Fin (k + 1)) : D (hats i.castSucc) = u := by
    rw [away]
    · exact atHat i
    · intro same
      exact tipHub (same ▸ atHat i)
  have dl : D (hats (Fin.last (k + 1))) = v := by
    rw [away]
    · exact atLastHat
    · intro same
      exact tipHat (same ▸ atLastHat)
  have dq : D (frees (Fin.last k)) = D tip := by
    by_cases same : frees (Fin.last k) = tip
    · exact congrArg D same
    · rw [away _ same,dt]
  let F := ClosedFanRetainedHatPath.reconstruct H tip hats frees D u v
    (dt ▸ freeHub) (dt ▸ freeHat) hatHub dh dl dq
  exact ⟨D,h,length,F,fun _ => rfl⟩

end
end FourColor.ClosedFanRetainedHatRepair
