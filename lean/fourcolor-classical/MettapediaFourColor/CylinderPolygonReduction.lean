import MettapediaFourColor.HexagonTriangleBatch
import MettapediaFourColor.FiniteCylinder

/-!
# Two polygonal holes supply every six-column capped cylinder

The two poles are independent hexagonal centres. Central-triangle fillings
change exactly the six odd end vertices at each cap; every interior vertex
already has even degree. This supplies two actual polygonal reductions for
arbitrary cylinder length, with one shared reconstructed colouring.
-/

namespace FourColor.CylinderPolygonReduction
open Mettapedia.GraphTheory.FourColor EulerianSphere TriangularFlip
open GoertzelV24FaceDualConnectedness CylinderDarts PolygonHoleBatch
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

abbrev Column := FiniteCylinder.Column
abbrev R (k : ℕ) := FiniteCylinder.system k

def poleRow (k : ℕ) (pole : Bool) : Row k := if pole then Fin.last (k+1) else 0

theorem pole_edges (k : ℕ) (pole : Bool) (x : Vertex k Column) :
    (rotationPrimalGraph (R k)).Adj (.inr pole) x ↔ ∃ i, x = .inl (poleRow k pole,i) := by
  constructor
  · rintro ⟨d,src,dst⟩
    change source k FiniteCylinder.cycle d = .inr pole at src
    change source k FiniteCylinder.cycle (flip k FiniteCylinder.cycle d) = x at dst
    rw [reverse_source_target] at dst
    rcases d with ⟨⟨kind,p⟩,i⟩
    rcases kind with cap | ⟨side,r⟩
    · cases pole <;> cases cap <;> fin_cases p <;> simp [source] at src
      · exact ⟨i,by simpa [source,face,poleRow] using dst.symm⟩
      · exact ⟨FiniteCylinder.cycle i,by simpa [source,face,poleRow] using dst.symm⟩
    · cases side <;> fin_cases p <;> simp [source] at src
  · rintro ⟨i,rfl⟩
    cases pole
    · refine ⟨((.inl false,0),i),rfl,?_⟩
      change source k FiniteCylinder.cycle (flip k FiniteCylinder.cycle ((.inl false,0),i)) =
        .inl (poleRow k false,i)
      rw [reverse_source_target]
      rfl
    · refine ⟨((.inl true,0),FiniteCylinder.cycle.symm i),rfl,?_⟩
      change source k FiniteCylinder.cycle
        (flip k FiniteCylinder.cycle ((.inl true,0),FiniteCylinder.cycle.symm i)) =
          .inl (poleRow k true,i)
      rw [reverse_source_target]
      simp [source,face,poleRow]

theorem pole_row_adjacent (k : ℕ) (pole : Bool) (r : Row k) (i : Column) :
    (rotationPrimalGraph (R k)).Adj (.inr pole) (.inl (r,i)) ↔ r = poleRow k pole := by
  rw [pole_edges]
  simp only [Sum.inl.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,same,_⟩; exact same
  · intro same; exact ⟨i,same,rfl⟩

def hubs (k : ℕ) : Fin 2 → Vertex k Column := ![.inr false,.inr true]

theorem admitted (k : ℕ) : Admissible (R k) (hubs k) where
  injective := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all [hubs]
  independent := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hubs,pole_edges]
  simple i := by
    intro a b ha hb same
    apply CylinderDarts.source_pair_injective k FiniteCylinder.cycle
      FiniteCylinder.no_fixed FiniteCylinder.no_two
    exact Prod.ext (ha.trans hb.symm) same
  large i := by
    fin_cases i <;> change 5 ≤ degree (CylinderDarts.system k FiniteCylinder.cycle 0
      FiniteCylinder.no_fixed) (.inr _) <;> rw [degree_pole] <;> decide

theorem hexagonal (k : ℕ) (i : Fin 2) : degree (R k) (hubs k i) = 6 := by
  fin_cases i <;> change degree (CylinderDarts.system k FiniteCylinder.cycle 0
    FiniteCylinder.no_fixed) (.inr _) = 6 <;> rw [degree_pole] <;> rfl

theorem cancellation (k : ℕ) (x : Vertex k Column) (kept : x ∈ Kept (hubs k)) :
    (degree (R k) x + ∑ i : Fin 2, if (rotationPrimalGraph (R k)).Adj (hubs k i) x then 1 else 0)
      % 2 = 0 := by
  rcases x with ⟨r,i⟩ | pole
  · rw [Fin.sum_univ_two]
    change (degree (CylinderDarts.system k FiniteCylinder.cycle 0 FiniteCylinder.no_fixed)
      (.inl (r,i)) + _) % 2 = 0
    rw [row_degree]
    simp only [hubs,Matrix.cons_val_zero,Matrix.cons_val_one,pole_row_adjacent,poleRow]
    have ends : (0 : Row k) ≠ Fin.last (k+1) := by simp [Row,Fin.ext_iff]
    by_cases top : r = 0
    · subst r
      simp [ends]
    · by_cases bottom : r = Fin.last (k+1)
      · subst r
        simp [top]
      · simp [top,bottom]
  · cases pole
    · exact False.elim (kept 0 rfl)
    · exact False.elim (kept 1 rfl)

theorem supplied_program (k : ℕ) :
    ∃ p : PolygonHoleBatch.Program (R k) (FiniteCylinder.native_geometry k) (hubs k),
      p.output.Cancel := by
  obtain ⟨p,spec⟩ := HexagonTriangleBatch.program_exists (R k) (FiniteCylinder.native_geometry k)
    (hubs k) (admitted k) (hexagonal k)
  refine ⟨p,?_⟩
  intro x kept
  have sum : (∑ i : Fin 2, p.output.contribution i x) =
      ∑ i : Fin 2, if (rotationPrimalGraph (R k)).Adj (hubs k i) x then 1 else 0 :=
    Finset.sum_congr rfl (fun i _ => spec x kept i)
  rw [sum]
  exact cancellation k x kept

theorem exact_reduction (k : ℕ) :
    ∃ out : Output (R k) (hubs k), out.Cancel ∧
      Fintype.card out.rotation.D + 12 = Fintype.card (R k).D ∧
      (rotationPrimalGraph (R k)).Colorable 4 := by
  obtain ⟨p,cancel⟩ := supplied_program k
  exact ⟨p.output,cancel,p.output.darts,p.output.four_colourable (admitted k) cancel⟩

theorem unbounded_supplied_reduction (bound : ℕ) :
    ∃ k, bound < Fintype.card (Vertex k Column) ∧
      ∃ out : Output (R k) (hubs k), out.Cancel ∧
        Fintype.card out.rotation.D < Fintype.card (R k).D := by
  obtain ⟨out,cancel,_,_⟩ := exact_reduction bound
  refine ⟨bound,?_,out,cancel,out.strict_darts (by decide)⟩
  rw [FiniteCylinder.vertices]
  omega

end
end FourColor.CylinderPolygonReduction
