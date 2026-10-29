import MettapediaFourColor.FanAllMiddleRepair
import MettapediaFourColor.FanReflectedMixedRepair
import MettapediaFourColor.FanConstantFourthRepair
import MettapediaFourColor.KempePaletteTransport

/-!
# Complete source-field repair for the four-petal degree-seven fan

Every admitted whole source field has monochromatic hats and non-hat
colours on the ends, middle neighbour and free ports. Direct extension
handles different ends or a free port with the end colour. Otherwise,
colour normalization leaves four symbolic free-port sources. The checked
all-middle, mixed, reflected-mixed and constant-fourth strategies cover
them, preserving the entire final exterior and at most six actual
component exchanges.

This theorem does not supply an ambient planar smaller quotient or its
strict native descent. Those geometric obligations are separate.
-/

namespace FourColor.FanSevenSourceRepair

open Color SimpleGraph PairedFanReconstruction FanMixedPairRepair
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open KempePaletteTransport

variable {W : Type*} {H : SimpleGraph W}

/-- Three swaps normalize three distinct colours; no palette table. -/
theorem normalize (u b a : Color) (ub : u ≠ b) (ua : u ≠ a) (ba : b ≠ a) :
    ∃ e : Color ≃ Color, e u = c0 ∧ e b = c1 ∧ e a = c2 := by
  let f := Equiv.swap u c0
  have fu : f u = c0 := Equiv.swap_apply_left _ _
  have fb : f b ≠ c0 := by
    intro eq
    exact ub (f.injective (fu.trans eq.symm))
  let g := Equiv.swap (f b) c1
  have g0 : g c0 = c0 := Equiv.swap_apply_of_ne_of_ne fb.symm (by decide)
  let h := f.trans g
  have hu : h u = c0 := by change g (f u) = c0; rw [fu,g0]
  have hb : h b = c1 := Equiv.swap_apply_left _ _
  have ha0 : h a ≠ c0 := by
    intro eq
    exact ua (h.injective (hu.trans eq.symm))
  have ha1 : h a ≠ c1 := by
    intro eq
    exact ba (h.injective (hb.trans eq.symm))
  let j := Equiv.swap (h a) c2
  have j0 : j c0 = c0 := Equiv.swap_apply_of_ne_of_ne ha0.symm (by decide)
  have j1 : j c1 = c1 := Equiv.swap_apply_of_ne_of_ne ha1.symm (by decide)
  refine ⟨h.trans j,?_,?_,?_⟩
  · change j (h u) = c0
    rw [hu,j0]
  · change j (h b) = c1
    rw [hb,j1]
  · exact Equiv.swap_apply_left _ _

private theorem fields (port : Fin 8 → W) (C : H.Coloring Color) (p q : Color)
    (ha : C (port 0) = c2) (hb : C (port 1) = c1) (hc : C (port 2) = c2)
    (hh : ∀ i, C (port (hats i)) = c0)
    (hp : C (port 4) = p) (hq : C (port 6) = q) :
    ∀ i, C (port i) = ![c2,c1,c2,c0,p,c0,q,c0] i := by
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hh 0
  · exact hp
  · exact hh 1
  · exact hq
  · exact hh 2

theorem normalized_of_separation (port : Fin 8 → W)
    (separate : KempeBoundaryOrder.Separation (H := H) (α := Color) port)
    (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1)))
    (C : H.Coloring Color) (ha : C (port 0) = c2) (hb : C (port 1) = c1)
    (hc : C (port 2) = c2) (hh : ∀ i, C (port (hats i)) = c0)
    (hq : ∀ i, C (port (frees i)) = c1 ∨ C (port (frees i)) = c3) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 6 ∧ Complete port D := by
  rcases hq 0 with hp | hp <;> rcases hq 1 with hq | hq
  · exact FanAllMiddleRepair.repair_of_separation port separate edges C
      (fields port C c1 c1 ha hb hc hh hp hq)
  · obtain ⟨D,h,len,done⟩ := FanMixedPairRepair.repair_of_separation port separate edges C
      (by simpa [frame] using fields port C c1 c3 ha hb hc hh hp hq)
    exact ⟨D,h,by omega,done⟩
  · obtain ⟨D,h,len,done⟩ := FanReflectedMixedRepair.repair_of_separation port separate edges C
      (fields port C c3 c1 ha hb hc hh hp hq)
    exact ⟨D,h,by omega,done⟩
  · have source (i : Fin 8) : C (port i) = FanMajorityBranch.boundary (m := 2) i := by
      exact (fields port C c3 c3 ha hb hc hh hp hq i).trans
        ((by decide +kernel : ∀ i : Fin 8,
          ![c2,c1,c2,c0,c3,c0,c3,c0] i = FanMajorityBranch.boundary (m := 2) i) i)
    obtain ⟨D,h,len,done⟩ := FanConstantFourthRepair.repair_of_separation (k := 1)
      port separate C source
    have sameGraph : FanConstantFourthRepair.graph (H := H) (k := 1) port =
        FanMixedPairRepair.graph (H := H) port := by
      unfold FanConstantFourthRepair.graph FanMixedPairRepair.graph
      congr 1 <;> funext i <;> fin_cases i <;> rfl
    refine ⟨D,h,by omega,?_⟩
    unfold FanConstantFourthRepair.Complete at done
    rw [sameGraph] at done
    exact done

/-- Every whole source field repairs. The conclusion includes both the
actual route and the entire shared exterior of the reconstructed field. -/
theorem repair_of_separation (port : Fin 8 → W)
    (separate : KempeBoundaryOrder.Separation (H := H) (α := Color) port)
    (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1)))
    (C : H.Coloring Color) (hub : Color)
    (ha : C (port 0) ≠ hub) (hb : C (port 1) ≠ hub) (hc : C (port 2) ≠ hub)
    (hh : ∀ i, C (port (hats i)) = hub)
    (hq : ∀ i, C (port (frees i)) ≠ hub) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 6 ∧ Complete port D := by
  classical
  have direct (good : C (port 2) ≠ C (port 0) ∨
      ∃ i, C (port (frees i)) = C (port 0)) : Complete port C :=
    (PairedFanReconstruction.reconstruct_iff H (port 0) (port 1) (port 2)
      (port ∘ hats) (port ∘ frees) (by decide) C hub ha hb hc hh hq).mpr good
  by_cases different : C (port 2) ≠ C (port 0)
  · exact ⟨C,.refl C,by change (0 : ℕ) ≤ 6; decide,direct (Or.inl different)⟩
  have ends : C (port 2) = C (port 0) := not_not.mp different
  by_cases reset : ∃ i, C (port (frees i)) = C (port 0)
  · exact ⟨C,.refl C,by change (0 : ℕ) ≤ 6; decide,direct (Or.inr reset)⟩
  obtain ⟨e,eu,eb,ea⟩ := normalize hub (C (port 1)) (C (port 0))
    hb.symm ha.symm (C.valid (edges 0)).symm
  let E := recolor e C
  have eha : E (port 0) = c2 := ea
  have ehb : E (port 1) = c1 := eb
  have ehc : E (port 2) = c2 := by change e (C (port 2)) = c2; rw [ends,ea]
  have ehh (i) : E (port (hats i)) = c0 := by
    change e (C (port (hats i))) = c0
    rw [hh,eu]
  have ehq (i) : E (port (frees i)) = c1 ∨ E (port (frees i)) = c3 := by
    have no0 : E (port (frees i)) ≠ c0 := by
      intro eq
      exact hq i (e.injective (eq.trans eu.symm))
    have no2 : E (port (frees i)) ≠ c2 := by
      intro eq
      exact reset ⟨i,e.injective (eq.trans ea.symm)⟩
    cases value : E (port (frees i))
    · exact False.elim (no0 value)
    · exact Or.inl rfl
    · exact False.elim (no2 value)
    · exact Or.inr rfl
  obtain ⟨D,h,len,F,same⟩ := normalized_of_separation port separate edges E eha ehb ehc ehh ehq
  have back : ∃ p : History C (recolor e.symm D), p.length = h.length := by
    have transported := KempePaletteTransport.history e.symm h
    change ∃ p : History (recolor e.symm (recolor e C)) (recolor e.symm D),
      p.length = h.length at transported
    rw [KempePaletteTransport.undo e C] at transported
    exact transported
  obtain ⟨p,plen⟩ := back
  refine ⟨recolor e.symm D,p,by omega,recolor e.symm F,?_⟩
  intro v
  exact congrArg e.symm (same v)

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {data : Data G}

theorem normalized (s : FacialComponentBoundary.Collar H data 8)
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (edges : ∀ i : Fin 8, H.Adj (s.port i) (s.port (i+1)))
    (C : H.Coloring Color) (ha : C (s.port 0) = c2) (hb : C (s.port 1) = c1)
    (hc : C (s.port 2) = c2) (hh : ∀ i, C (s.port (hats i)) = c0)
    (hq : ∀ i, C (s.port (frees i)) = c1 ∨ C (s.port (frees i)) = c3) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 6 ∧ Complete s.port D :=
  normalized_of_separation s.port (KempeBoundaryOrder.of_collar s cyclic connected planar)
    edges C ha hb hc hh hq

/-- The collar is a geometric supplier, not an additional colouring choice. -/
theorem repair (s : FacialComponentBoundary.Collar H data 8)
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (edges : ∀ i : Fin 8, H.Adj (s.port i) (s.port (i+1)))
    (C : H.Coloring Color) (hub : Color)
    (ha : C (s.port 0) ≠ hub) (hb : C (s.port 1) ≠ hub) (hc : C (s.port 2) ≠ hub)
    (hh : ∀ i, C (s.port (hats i)) = hub)
    (hq : ∀ i, C (s.port (frees i)) ≠ hub) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length ≤ 6 ∧ Complete s.port D :=
  repair_of_separation s.port (KempeBoundaryOrder.of_collar s cyclic connected planar)
    edges C hub ha hb hc hh hq

end FourColor.FanSevenSourceRepair
