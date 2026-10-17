import Mettapedia.GraphTheory.FourColor.RotationNonsingularStrands

/-! # Facial closure from two equal-coloured continuations

A proper face cannot put equal colours on consecutive edges. Thus a known
facial arc and two equal-coloured end continuations exclude one possible
face length. On a map with pentagonal and hexagonal faces, a four-edge arc
forces the continuations to be the same actual dart; a three-edge arc
instead forces a hexagon. No colouring choice or useful Kempe exchange is
assumed or concluded.
-/

namespace Mettapedia.GraphTheory.FourColor.L0ForcedCapFace

open Equiv Equiv.Perm
open PhysicalForkCodeFaces PhysicalForkCodeFold GoertzelV24HexFaceRungType

noncomputable section
set_option autoImplicit false

variable {V E A : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] (RS : RotationSystem V E)

/-- Properness is read on the original pair of incident edges. -/
theorem consecutive_colours_ne (cubic : Cubic3 RS) (C : RS.EdgeColoring A)
    (d : RS.D) : C (RS.edgeOf d) ≠ C (RS.edgeOf (RS.phi d)) := by
  rw [RotationSystem.phi_apply]
  apply C.valid
  apply RS.edgeAdjacencyGraph_adj_of_mem_incidentEdges
    (by simpa only [RS.edge_alpha] using (edge_rho_ne cubic (RS.alpha d)).symm)
    (RS.mem_incidentEdges_iff.mpr ⟨RS.alpha d,RS.edge_alpha d,rfl⟩)
    (RS.mem_incidentEdges_iff.mpr ⟨RS.rho (RS.alpha d),rfl,RS.vert_rho _⟩)

/-- The predecessor is an actual power in the same facial orbit. -/
theorem predecessor_eq_power (d : RS.D) (n : Nat) (positive : 0 < n)
    (length : (RS.faceOrbit d).card = n) :
    (RS.phi ^ (n-1)) d = RS.phi.symm d := by
  have period := (faceOrbit_isCycleOn RS d).pow_card_apply (RS.mem_faceOrbit_self d)
  rw [length] at period
  apply RS.phi.injective
  calc
    RS.phi ((RS.phi ^ (n-1)) d) = (RS.phi ^ ((n-1)+1)) d := by
      rw [pow_succ',Perm.mul_apply]
    _ = (RS.phi ^ n) d := by rw [Nat.sub_add_cancel positive]
    _ = d := period
    _ = RS.phi (RS.phi.symm d) := by simp

/-- This length exclusion holds for every arc length and every palette. -/
theorem equal_continuations_exclude_length (cubic : Cubic3 RS)
    (C : RS.EdgeColoring A) (d : RS.D) (k : Nat)
    (same : C (RS.edgeOf ((RS.phi ^ k) d)) = C (RS.edgeOf (RS.phi.symm d))) :
    (RS.faceOrbit d).card ≠ k+2 := by
  intro length
  have predecessor := predecessor_eq_power RS d (k+2) (by omega) length
  have exponent : k+2-1 = k+1 := by omega
  rw [exponent] at predecessor
  have next : RS.phi ((RS.phi ^ k) d) = RS.phi.symm d := by
    rw [← Perm.mul_apply,← pow_succ']
    exact predecessor
  exact consecutive_colours_ne RS cubic C ((RS.phi ^ k) d) (by rwa [next])

/-- Four known facial edges force literal pentagonal closure. In particular
the two retained continuation readings name one edge, rather than merely
edges with equal colours. -/
theorem four_edge_arc_closes (cubic : Cubic3 RS) (C : RS.EdgeColoring A)
    (d : RS.D) (small : (RS.faceOrbit d).card = 5 ∨ (RS.faceOrbit d).card = 6)
    (same : C (RS.edgeOf ((RS.phi ^ 4) d)) = C (RS.edgeOf (RS.phi.symm d))) :
    (RS.faceOrbit d).card = 5 ∧ (RS.phi ^ 4) d = RS.phi.symm d := by
  have notSix := equal_continuations_exclude_length RS cubic C d 4 same
  have five := small.resolve_right notSix
  exact ⟨five,predecessor_eq_power RS d 5 (by omega) five⟩

/-- The same argument on a three-edge arc supplies a hexagon. Its next
edge has a different colour from the equal end continuations. -/
theorem three_edge_arc_forces_hexagon (cubic : Cubic3 RS) (C : RS.EdgeColoring A)
    (d : RS.D) (small : (RS.faceOrbit d).card = 5 ∨ (RS.faceOrbit d).card = 6)
    (same : C (RS.edgeOf ((RS.phi ^ 3) d)) = C (RS.edgeOf (RS.phi.symm d))) :
    (RS.faceOrbit d).card = 6 ∧
      C (RS.edgeOf ((RS.phi ^ 4) d)) ≠ C (RS.edgeOf (RS.phi.symm d)) := by
  have notFive := equal_continuations_exclude_length RS cubic C d 3 same
  refine ⟨small.resolve_left notFive,?_⟩
  have next := consecutive_colours_ne RS cubic C ((RS.phi ^ 3) d)
  have step : RS.phi ((RS.phi ^ 3) d) = (RS.phi ^ 4) d := by rfl
  rw [step,same] at next
  exact next.symm

/-- Four actual corner readings and two equally coloured continuations
force the missing edge identification. The conclusion supplies a wire;
the input does not assume it or assume that the resulting face is a pentagon. -/
theorem four_corner_wiring (cubic : Cubic3 RS) (C : RS.EdgeColoring A)
    (d₀ d₁ d₂ d₃ last outgoing : RS.D)
    (r₀ : RS.rho (RS.alpha d₀) = d₁)
    (r₁ : RS.rho (RS.alpha d₁) = d₂)
    (r₂ : RS.rho (RS.alpha d₂) = d₃)
    (r₃ : RS.rho (RS.alpha d₃) = last)
    (preceding : RS.rho outgoing = d₀)
    (small : (RS.faceOrbit d₀).card = 5 ∨ (RS.faceOrbit d₀).card = 6)
    (same : C (RS.edgeOf last) = C (RS.edgeOf outgoing)) :
    last = RS.alpha outgoing := by
  have first : RS.phi d₀ = d₁ := by simpa only [RotationSystem.phi_apply] using r₀
  have second : RS.phi d₁ = d₂ := by simpa only [RotationSystem.phi_apply] using r₁
  have third : RS.phi d₂ = d₃ := by simpa only [RotationSystem.phi_apply] using r₂
  have fourth : RS.phi d₃ = last := by simpa only [RotationSystem.phi_apply] using r₃
  have power : (RS.phi ^ 4) d₀ = last := by
    change RS.phi (RS.phi (RS.phi (RS.phi d₀))) = last
    rw [first,second,third,fourth]
  have prev : RS.phi.symm d₀ = RS.alpha outgoing := by
    apply RS.phi.injective
    rw [RS.phi.apply_symm_apply,RotationSystem.phi_apply,RS.alpha_involutive,preceding]
  have closed := (four_edge_arc_closes RS cubic C d₀ small
    (by rw [power,prev,RS.edge_alpha];exact same)).2
  exact power.symm.trans (closed.trans prev)

end
end Mettapedia.GraphTheory.FourColor.L0ForcedCapFace
