import MettapediaFourColor.FourCycleKempeStates
import MettapediaFourColor.GraphTraceAlignment

/-!
# Complete compatible colouring witnesses across a four-cycle

Both diagonal fillings of each shore supply different boundary alternatives.
The three-state Kempe law selects one common trace. A single translation of
the complete right colouring then aligns every shared boundary vertex.
The diagonal colourings and geometric Kempe closure remain explicit inputs;
this theorem does not supply smaller spherical maps or recursive admission.
-/
namespace FourColor.FourCycleJointColouring

open Color KempeBoundarySplit FourCycleKempeStates

private theorem diagonal02 : ∀ a b c d : Color,
    a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c →
      (∃ x y : Color, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
        trace [a,b,c,d] = word .second x y) ∨
      (∃ x y : Color, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
        trace [a,b,c,d] = word .distinct x y) := by decide +kernel

private theorem diagonal13 : ∀ a b c d : Color,
    a ≠ b → b ≠ c → c ≠ d → d ≠ a → b ≠ d →
      (∃ x y : Color, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
        trace [a,b,c,d] = word .first x y) ∨
      (∃ x y : Color, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
        trace [a,b,c,d] = word .distinct x y) := by decide +kernel

variable {V : Type*} (G : SimpleGraph V) (ports : Fin 4 → V)

def BoundaryCycle : Prop := G.Adj (ports 0) (ports 1) ∧
  G.Adj (ports 1) (ports 2) ∧ G.Adj (ports 2) (ports 3) ∧ G.Adj (ports 3) (ports 0)

theorem alternatives02 (closed : KempeClosed (GraphTrace G (List.ofFn ports)))
    (cycle : BoundaryCycle G ports) (k : G.Coloring Color)
    (diagonal : k (ports 0) ≠ k (ports 2)) :
    Supports (GraphTrace G (List.ofFn ports)) .second ∨
      Supports (GraphTrace G (List.ofFn ports)) .distinct := by
  have reading : (List.ofFn ports).map k =
      [k (ports 0),k (ports 1),k (ports 2),k (ports 3)] := by
    simp [List.ofFn_succ]
  rcases diagonal02 _ _ _ _ (k.valid cycle.1) (k.valid cycle.2.1)
    (k.valid cycle.2.2.1) (k.valid cycle.2.2.2) diagonal with alt | alt
  all_goals
    obtain ⟨x,y,hx,hy,different,same⟩ := alt
    have member : GraphTrace G (List.ofFn ports) (trace
        [k (ports 0),k (ports 1),k (ports 2),k (ports 3)]) := ⟨k,by rw [reading]⟩
    rw [same] at member
  · exact Or.inl (canonical closed .second x y hx hy different member)
  · exact Or.inr (canonical closed .distinct x y hx hy different member)

theorem alternatives13 (closed : KempeClosed (GraphTrace G (List.ofFn ports)))
    (cycle : BoundaryCycle G ports) (k : G.Coloring Color)
    (diagonal : k (ports 1) ≠ k (ports 3)) :
    Supports (GraphTrace G (List.ofFn ports)) .first ∨
      Supports (GraphTrace G (List.ofFn ports)) .distinct := by
  have reading : (List.ofFn ports).map k =
      [k (ports 0),k (ports 1),k (ports 2),k (ports 3)] := by
    simp [List.ofFn_succ]
  rcases diagonal13 _ _ _ _ (k.valid cycle.1) (k.valid cycle.2.1)
    (k.valid cycle.2.2.1) (k.valid cycle.2.2.2) diagonal with alt | alt
  all_goals
    obtain ⟨x,y,hx,hy,different,same⟩ := alt
    have member : GraphTrace G (List.ofFn ports) (trace
        [k (ports 0),k (ports 1),k (ports 2),k (ports 3)]) := ⟨k,by rw [reading]⟩
    rw [same] at member
  · exact Or.inl (canonical closed .first x y hx hy different member)
  · exact Or.inr (canonical closed .distinct x y hx hy different member)

/-- All four boundary colours agree in two complete actual graph witnesses. -/
theorem compatible {W : Type*} (H : SimpleGraph W) (other : Fin 4 → W)
    (left : KempeClosed (GraphTrace G (List.ofFn ports)))
    (right : KempeClosed (GraphTrace H (List.ofFn other)))
    (leftCycle : BoundaryCycle G ports) (rightCycle : BoundaryCycle H other)
    (a02 a13 : G.Coloring Color) (b02 b13 : H.Coloring Color)
    (aDiagonal02 : a02 (ports 0) ≠ a02 (ports 2))
    (aDiagonal13 : a13 (ports 1) ≠ a13 (ports 3))
    (bDiagonal02 : b02 (other 0) ≠ b02 (other 2))
    (bDiagonal13 : b13 (other 1) ≠ b13 (other 3)) :
    ∃ a : G.Coloring Color, ∃ b : H.Coloring Color, ∀ i, a (ports i) = b (other i) := by
  obtain ⟨_,⟨a,atA⟩,⟨b,atB⟩⟩ := common_state left right
    (alternatives13 G ports left leftCycle a13 aDiagonal13)
    (alternatives02 G ports left leftCycle a02 aDiagonal02)
    (alternatives13 H other right rightCycle b13 bDiagonal13)
    (alternatives02 H other right rightCycle b02 bDiagonal02)
  obtain ⟨aligned,agrees⟩ := GraphTraceAlignment.align (List.ofFn other) b
    ((List.ofFn ports).map a) (by simp) (atB.symm.trans atA)
  have pointwise : (fun i => aligned (other i)) = (fun i => a (ports i)) :=
    List.ofFn_injective (by simpa only [List.map_ofFn,Function.comp_def] using agrees)
  exact ⟨a,aligned,fun i => (congrFun pointwise i).symm⟩

end FourColor.FourCycleJointColouring
