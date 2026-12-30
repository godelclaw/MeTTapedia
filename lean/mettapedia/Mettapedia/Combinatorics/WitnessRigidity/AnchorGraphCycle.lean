import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphFlip

/-!
# The eight-cycle with all eight vertices marked
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Eight

abbrev Site := Fin 8
abbrev Plane := Bits Site

def edge (i j : Site) := j = i + 1 ∨ j = i + 7

def step (i : Site) (v : Plane) := xor (v (i+1)) (v (i+7))

theorem neighbors (i : Site) : nb edge i = {i+1,i+7} := by
  ext j
  simp [edge]

theorem update : neighborBit edge = step := by
  have hn : ∀ i : Fin 8, i+1 ≠ i+7 := by decide
  funext i v
  unfold neighborBit step
  rw [neighbors]
  cases he : v (i+1) <;> cases hf : v (i+7) <;>
    simp [filter_insert,filter_singleton,he,hf,hn]

theorem bipartite : ∀ i j, edge i j → i.val % 2 ≠ j.val % 2 := by
  unfold edge
  decide +kernel

theorem two (i : Site) : (nb edge i).card = 2 := by
  have hn : ∀ j : Fin 8, j+1 ≠ j+7 := by decide
  simp [neighbors,hn]

def Good (w : Plane) := ∀ i, w i = true → step i w = true

abbrev Related := Touch (neighborBit edge) (fun _ => true)

theorem iff_good (u v : Plane) : Related u v ↔ Good (add u v) := by
  rw [Related,(graph_linear edge).change,update]
  simp [Good]

theorem all_words (P : Plane → Prop)
    (test : ∀ a b c d e f g h, P ![a,b,c,d,e,f,g,h]) : ∀ w, P w := by
  intro w
  have he : ![w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7] = w := by
    funext i
    fin_cases i <;> rfl
  exact he ▸ test (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)

end Eight

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
