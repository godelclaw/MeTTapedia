import MettapediaFourColor.JunctionStripPatterns

/-!
# A strip transition from the junction witness to a three-colour field

The identity-phase junction state is converted to the ordinary source
three-colouring by one intermediate column. Both complete rails remain
fixed. The resulting field is proper at every strip length, with the
original periodic witness on the first three columns and the source field
from column four onward.

The transition supplies a literal common field. It does not assert that a
spherical map supplies a strip of the required width or a compatible core.
-/
namespace FourColor.NeutralStripTransition
open TriangularColourFlux TriangularStripFlux PeriodicTriangularStrip

def middle : Fin 7 → Colour := ![0,2,1,3,2,1,0]

def value (x y : ℕ) : Colour :=
  if x < 3 then JunctionStripPatterns.colour 0 (index x)
    ⟨y % 7,Nat.mod_lt _ (by decide)⟩
  else if x = 3 then middle ⟨y % 7,Nat.mod_lt _ (by decide)⟩
  else (hue x y).castSucc

private theorem prefix_vertical : ∀ (x : Fin 4) (y : Fin 6),
    value x.val y.val ≠ value x.val (y.val+1) := by decide +kernel

private theorem prefix_horizontal : ∀ (x : Fin 4) (y : Fin 7),
    value x.val y.val ≠ value (x.val+1) y.val := by decide +kernel

private theorem prefix_diagonal : ∀ (x : Fin 4) (y : Fin 6),
    value x.val (y.val+1) ≠ value (x.val+1) y.val := by decide +kernel

theorem original {x : ℕ} (small : x < 3) (y : ℕ) :
    value x y = (JunctionStripPatterns.strip 0 x).value x y := by
  simp [value,small,JunctionStripPatterns.strip,PeriodicTriangularStrip.colouring,
    PeriodicTriangularStrip.value]

theorem neutral {x : ℕ} (large : 4 ≤ x) (y : ℕ) :
    value x y = (hue x y).castSucc := by
  simp [value,show ¬x < 3 by omega,show x ≠ 3 by omega]

/-- One transition works at every length; no new field is selected when
the tail is extended. -/
def colouring (length : ℕ) : TriangularStripFlux.Colouring length 6 where
  value := value
  vertical := by
    intro x _ y hy
    by_cases small : x < 4
    · exact prefix_vertical ⟨x,small⟩ ⟨y,hy⟩
    · rw [neutral (by omega),neutral (by omega)]
      exact fun same => hue_vertical x y
        (Fin.ext (congrArg (fun c : Colour => c.val) same))
  horizontal := by
    intro x _ y hy
    by_cases small : x < 4
    · exact prefix_horizontal ⟨x,small⟩ ⟨y,by omega⟩
    · rw [neutral (by omega),neutral (by omega)]
      exact fun same => hue_horizontal x y
        (Fin.ext (congrArg (fun c : Colour => c.val) same))
  diagonal := by
    intro x _ y hy
    by_cases small : x < 4
    · exact prefix_diagonal ⟨x,small⟩ ⟨y,hy⟩
    · rw [neutral (by omega),neutral (by omega)]
      exact fun same => hue_diagonal x y
        (Fin.ext (congrArg (fun c : Colour => c.val) same))

private theorem prefix_rails : ∀ x : Fin 4,
    value x.val 0 = (hue x.val 0).castSucc ∧
    value x.val 6 = (hue x.val 6).castSucc := by decide +kernel

theorem rails (x : ℕ) :
    value x 0 = (hue x 0).castSucc ∧ value x 6 = (hue x 6).castSucc := by
  by_cases small : x < 4
  · exact prefix_rails ⟨x,small⟩
  · exact ⟨neutral (by omega) _,neutral (by omega) _⟩

end FourColor.NeutralStripTransition
