import MettapediaFourColor.ClosedPairedFanConstant
import MettapediaFourColor.FanSevenSourceRepair

/-!
# Complete shared-field repair of a closed paired fan

All petal-path ends meet the same retained vertex. Its full exterior star
has two end hats and at most one further neighbour. If a free port differs
from that further neighbour, one actual singleton exchange sets the retained
vertex to the free colour and supplies direct reconstruction. Otherwise
all free ports have one colour, and the planar constant-fan argument applies.

The width is arbitrary and at least two. Every branch retains one complete
final exterior and uses at most one actual whole-component exchange. The
star and ordered planar separation are geometric input obligations.
-/
namespace FourColor.ClosedPairedFanRepair

open Color SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate KempePaletteTransport

noncomputable section

variable {m : ℕ} {W : Type*} {H : SimpleGraph W}
  (many : 2 ≤ m) (port : Fin (Size m) → W)

include many in
theorem reset_to_free (C : H.Coloring Color) (u : Color)
    (atTip : C (port tip) ≠ u) (atHat : ∀ i, C (port (hat i)) = u)
    (atFree : ∀ i, C (port (free i)) ≠ u) (chosen : Fin m)
    (allowed : ∀ v, H.Adj (port tip) v → C v ≠ C (port (free chosen))) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 1 ∧ Complete port D := by
  classical
  have direct (D : H.Coloring Color) (dt : D (port tip) ≠ u)
      (dh : ∀ i, D (port (hat i)) = u) (dq : ∀ i, D (port (free i)) ≠ u)
      (reset : D (port (free chosen)) = D (port tip)) : Complete port D := by
    apply (PairedFanReconstruction.reconstruct_iff H (port tip) (port tip) (port tip)
      (port ∘ hat) (port ∘ free) (by omega) D u dt dt dt dh dq).mpr
    exact Or.inr ⟨chosen,reset⟩
  by_cases already : C (port tip) = C (port (free chosen))
  · exact ⟨C,.refl C,by change (0 : ℕ) ≤ 1; decide,
      direct C atTip atHat atFree already.symm⟩
  let K := (C.bicoloredSubgraph (C (port tip)) (C (port (free chosen)))).connectedComponentMk
    ⟨port tip,Or.inl rfl⟩
  have root : port tip ∈ C.kempeComponentSet (C (port tip)) (C (port (free chosen))) K :=
    C.mem_kempeComponentSet_self _
  have closed : ∀ x ∈ [port tip], ∀ y, H.Adj x y →
      (C y = C (port tip) ∨ C y = C (port (free chosen))) → y ∈ [port tip] := by
    intro x member y edge active
    obtain rfl := List.mem_singleton.mp member
    exact (active.elim (fun same => C.valid edge same.symm) (allowed y edge)).elim
  let D := C.swapOnKempeComponent (C (port tip)) (C (port (free chosen))) K
  have values (v : W) : D v = if v = port tip then C (port (free chosen)) else C v := by
    rw [show D v = if v ∈ [port tip] then
        Equiv.swap (C (port tip)) (C (port (free chosen))) (C v) else C v from
      C.swap_apply_of_chain _ _ K [port tip] (by simp)
        (by intro x member; obtain rfl := List.mem_singleton.mp member; exact Or.inl rfl)
        closed (by simp) root v]
    simp only [List.mem_singleton]
    split_ifs with same
    · rw [same,Equiv.swap_apply_left]
    · rfl
  have dt : D (port tip) = C (port (free chosen)) := by rw [values,ite_eq_left rfl]
  have dh (i) : D (port (hat i)) = u := by
    have away : port (hat i) ≠ port tip := by
      intro same
      exact atTip (same ▸ atHat i)
    rw [values,ite_eq_right away,atHat]
  have dq (i) : D (port (free i)) ≠ u := by
    rw [values]
    split_ifs
    · exact atFree chosen
    · exact atFree i
  have chosen_away : port (free chosen) ≠ port tip := by
    intro same
    exact already (congrArg C same.symm)
  have reset : D (port (free chosen)) = D (port tip) := by
    rw [values,ite_eq_right chosen_away,dt]
  exact ⟨D,.cons (.switch C _ _ K) (.refl D),by change (1 : ℕ) ≤ 1; decide,
    direct D (dt ▸ atFree chosen) dh dq reset⟩

include many in
theorem repair
    (separate : KempeBoundaryOrder.Separation (H := H) (α := Color) port)
    (extra : W) (edge : H.Adj (port tip) extra)
    (star : ∀ v, H.Adj (port tip) v → v = port (hat (0 : Fin (m + 1))) ∨
      v = port (hat (⟨m, by omega⟩ : Fin (m + 1))) ∨ v = extra)
    (C : H.Coloring Color) (u : Color)
    (atTip : C (port tip) ≠ u) (atHat : ∀ i, C (port (hat i)) = u)
    (atFree : ∀ i, C (port (free i)) ≠ u) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 1 ∧ Complete port D := by
  classical
  by_cases good : ∃ i, C (port (free i)) ≠ C extra
  · obtain ⟨i,different⟩ := good
    apply reset_to_free many port C u atTip atHat atFree i
    intro v near
    rcases star v near with rfl | rfl | rfl
    · rw [atHat]
      exact (atFree i).symm
    · rw [atHat]
      exact (atFree i).symm
    · exact different.symm
  · have uniform (i) : C (port (free i)) = C extra := by
      by_contra different
      exact good ⟨i,different⟩
    let first : Fin m := ⟨0,by omega⟩
    have ux : u ≠ C extra := by
      have away := atFree first
      rw [uniform] at away
      exact away.symm
    obtain ⟨e,eu,ex,et⟩ := FanSevenSourceRepair.normalize u (C extra) (C (port tip))
      ux atTip.symm (C.valid edge).symm
    let E := recolor e C
    have ht : E (port tip) = c2 := et
    have hh (i) : E (port (hat i)) = c0 := by
      change e (C (port (hat i))) = c0
      rw [atHat,eu]
    have hq (i) : E (port (free i)) = c1 := by
      change e (C (port (free i))) = c1
      rw [uniform,ex]
    obtain ⟨D,h,len,F,kept⟩ := ClosedPairedFanConstant.repair many port separate E ht hh hq
    have back : ∃ p : History C (recolor e.symm D), p.length = h.length := by
      have transported := KempePaletteTransport.history e.symm h
      change ∃ p : History (recolor e.symm (recolor e C)) (recolor e.symm D),
        p.length = h.length at transported
      rw [KempePaletteTransport.undo e C] at transported
      exact transported
    obtain ⟨p,length⟩ := back
    refine ⟨recolor e.symm D,p,by omega,recolor e.symm F,?_⟩
    intro v
    exact congrArg e.symm (kept v)

end
end FourColor.ClosedPairedFanRepair
