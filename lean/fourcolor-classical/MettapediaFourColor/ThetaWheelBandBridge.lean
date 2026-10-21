import MettapediaFourColor.ThetaWheelSuccessiveExample
import MettapediaFourColor.AlternatingAnnularBand
import MettapediaFourColor.QuotientGraphTransport

/-!
# The actual two-step quotient is a uniform annular base

The smaller graph after the two coupled-rim operations is identified with
one member of the complete alternating-band family. Its analytic bit
colouring supplies a whole witness, transported through both repairs.
No colouring search or independent boundary marginals are used here.
-/

namespace FourColor.ThetaWheelBandBridge

open SimpleGraph

set_option backward.isDefEq.respectTransparency false

abbrev V := ThetaWheelSuccessiveExample.V
abbrev G := ThetaWheelSuccessiveExample.graph
abbrev P := ThetaWheelSuccessiveExample.occurrence
abbrev BandV := AlternatingAnnularBand.Vertex 0 7
abbrev band := AlternatingAnnularBand.graph 0 7

noncomputable section

instance : DecidablePred (· ∈ P.cluster) := fun v =>
  inferInstanceAs (Decidable (9 ≤ v.val ∧ v.val < 29))

def toBand : P.Vertex → BandV
  | none => .inl true
  | some v =>
    if zero : v.val.val = 0 then .inl false
    else if low : v.val.val < 9 then .inr (.inl (false,⟨v.val.val - 1,by omega⟩))
    else if high : v.val.val < 37 then
      .inr (.inl (true,⟨36 - v.val.val,by
        have outside := v.property
        change ¬ (9 ≤ v.val.val ∧ v.val.val < 29) at outside
        omega⟩))
    else .inr (.inr (0,⟨v.val.val - 37,by
      change v.val.val - 37 < 16
      have bound := v.val.isLt
      change v.val.val < 53 at bound
      omega⟩))

def fromBand : BandV → P.Vertex
  | .inl false => some ⟨0,by decide +kernel⟩
  | .inl true => none
  | .inr (.inl (false,j)) => some ⟨⟨j.val + 1,by omega⟩,by
      change ¬ (9 ≤ j.val + 1 ∧ j.val + 1 < 29)
      omega⟩
  | .inr (.inl (true,j)) => some ⟨⟨36 - j.val,by omega⟩,by
      change ¬ (9 ≤ 36 - j.val ∧ 36 - j.val < 29)
      omega⟩
  | .inr (.inr (_,c)) => some ⟨⟨37 + c.val,by
      have bound := c.isLt
      change c.val < 16 at bound
      omega⟩,by
      change ¬ (9 ≤ 37 + c.val ∧ 37 + c.val < 29)
      omega⟩

def indexEquiv : P.Vertex ≃ BandV where
  toFun := toBand
  invFun := fromBand
  left_inv := by
    rintro (_ | v)
    · rfl
    · have outside := v.property
      change ¬ (9 ≤ v.val.val ∧ v.val.val < 29) at outside
      by_cases zero : v.val.val = 0
      · simp only [toBand,dite_eq_left zero,fromBand]
        apply congrArg Option.some
        apply Subtype.ext
        apply Fin.ext
        exact zero.symm
      by_cases low : v.val.val < 9
      · simp only [toBand,dite_eq_right zero,dite_eq_left low,fromBand]
        apply congrArg Option.some
        apply Subtype.ext
        apply Fin.ext
        change v.val.val - 1 + 1 = v.val.val
        omega
      by_cases high : v.val.val < 37
      · simp only [toBand,dite_eq_right zero,dite_eq_right low,dite_eq_left high,fromBand]
        apply congrArg Option.some
        apply Subtype.ext
        apply Fin.ext
        change 36 - (36 - v.val.val) = v.val.val
        omega
      · simp only [toBand,dite_eq_right zero,dite_eq_right low,dite_eq_right high,fromBand]
        apply congrArg Option.some
        apply Subtype.ext
        apply Fin.ext
        change 37 + (v.val.val - 37) = v.val.val
        omega
  right_inv := by decide +kernel

def project (v : V) : BandV :=
  if h : v ∈ P.cluster then .inl true else toBand (some ⟨v,h⟩)

theorem quotient_observation (v : V) : toBand (P.quotient v) = project v := by
  by_cases inside : v ∈ P.cluster
  · rw [P.quotient_inside inside]
    simp only [toBand,project,dite_eq_left inside]
  · have value := SingleClusterQuotient.quotient_outside P.cluster inside
    change P.quotient v = some ⟨v,inside⟩ at value
    rw [value]
    simp only [project,dite_eq_right inside]

def freeLift : Fin 8 → V := ![20, 19, 18, 17, 16, 15, 14, 13]
def rowLift : Fin 16 → V := ![
    21, 28, 28, 27, 27, 26, 26, 25, 25, 24, 24, 23,
    23, 22, 22, 21
  ]

def rightLift : BandV → V
  | .inr (.inl (true,j)) => freeLift j
  | .inr (.inr (_,c)) => rowLift c
  | _ => 9

def edgeLift : BandV → BandV → V
  | .inl false, _ => 0
  | .inl true, y => rightLift y
  | .inr (.inl (false,j)), _ => ⟨j.val + 1,by omega⟩
  | .inr (.inl (true,j)), _ => ⟨36 - j.val,by omega⟩
  | .inr (.inr (_,c)), _ => ⟨37 + c.val,by
      have bound := c.isLt
      change c.val < 16 at bound
      omega⟩

theorem original_edges : ∀ u v : V, G.Adj u v →
    project u = project v ∨ band.Adj (project u) (project v) := by decide +kernel

theorem lifted_edges : ∀ u v : BandV, band.Adj u v →
    G.Adj (edgeLift u v) (edgeLift v u) ∧
      project (edgeLift u v) = u ∧ project (edgeLift v u) = v := by decide +kernel

/-- Exact ordered cap/row coordinates, verified against every original
edge and actual edge lift, supply the terminal graph identification. -/
def sourceIso : P.source ≃g band :=
  QuotientGraphTransport.iso G band P.quotient indexEquiv
    (by
      intro x y edge
      change toBand (P.quotient x) = toBand (P.quotient y) ∨
        band.Adj (toBand (P.quotient x)) (toBand (P.quotient y))
      rw [quotient_observation,quotient_observation]
      exact original_edges x y edge)
    edgeLift (by
      intro x y edge
      change G.Adj (edgeLift x y) (edgeLift y x) ∧
        toBand (P.quotient (edgeLift x y)) = x ∧ toBand (P.quotient (edgeLift y x)) = y
      rw [quotient_observation,quotient_observation]
      exact lifted_edges x y edge)

/-- One uniform, explicitly constructed whole band field supplies the
last quotient. The subsequent repairs remain valid for every such field. -/
def terminalColouring : P.source.Coloring Color :=
  (AlternatingAnnularBand.colouring 0 7).comp sourceIso.toHom

theorem original_coloured : Nonempty (ThetaWheelFiveSevenExample.graph.Coloring Color) := by
  obtain ⟨_middle,full,_second,_first⟩ :=
    ThetaWheelSuccessiveExample.two_step_reconstruct terminalColouring
  exact ⟨full⟩

end
end FourColor.ThetaWheelBandBridge
