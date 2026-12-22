import MettapediaFourColor.LocalLadderRail

/-! The cap budget follows from two path counts and the imbalance of the crossbars. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

structure RailBound (x y d s : ℕ) : Prop where
  imbalance : 2*x ≤ d+s+2*y ∧ 2*y ≤ d+s+2*x
  ends : x+y = 0 ∨ d+s ≥ 2
  tips : d ≤ 2 ∧ (x = 0 → d = 0)
  large : s = 0 → x = 0 ∨ 24 ≤ x+2

theorem rail_bound (P : Finset (X k)) (D : Finset (Y k)) :
    RailBound P.card D.card (tips P) (railCost P D) := by
  have large : railCost P D = 0 → P.card = 0 ∨ 24 ≤ P.card+2 := by
    intro w
    rcases no_split w with a|a
    · simp [a]
    rw [a,Finset.card_univ,Fintype.card_fin]
    have := wide k
    omega
  have s (q : Bool) := spread_count P q
  have sum : railCost P D + tips P +
      2 * (((spread P false) ∩ D).card + ((spread P true) ∩ D).card) =
      2*P.card + 2*D.card := by
    have := xor_size (spread P false) D
    have := xor_size (spread P true) D
    have := s false
    have := s true
    unfold railCost tips
    omega
  have a : 2*P.card ≤ tips P+railCost P D+2*D.card ∧
      2*D.card ≤ tips P+railCost P D+2*P.card := by
    have := xor_lower (spread P false) D
    have := xor_lower (spread P true) D
    have := s false
    have := s true
    unfold railCost tips
    omega
  refine ⟨a,?_,?_,large⟩
  · have l : tips P + railCost P D ≠ 0 ∨ P.card = 0 := by
      by_cases z : tips P + railCost P D = 0
      · right
        rcases no_split (D := D) (P := P) (by omega) with e|e
        · simp [e]
        simp [tips,tipCount,e] at z
      exact .inl z
    omega
  constructor
  · unfold tips tipCount
    split_ifs <;> omega
  intro u
  simp [tips,tipCount,Finset.card_eq_zero.mp u]

set_option maxHeartbeats 650000 in
-- The integer proof splits on which rails are nonempty and which end ports are occupied.
theorem cap_bound {x y d s u v e t r : ℕ}
    (a : RailBound x y d s) (b : RailBound u v e t)
    (j : y ≤ v + r) (l : v ≤ y + r) (small : x + u + d + e + s + t + r ≤ 5) :
    let c := x+u+d+e+s+t+r
    let area := x+y+u+v
    (area = 0 ∨ (3 ≤ c ∧ area+2 ≤ c)) ∧
    (c ≤ 4 → x+u ≤ 1) ∧ x+u+d+e ≤ 3 := by
  dsimp only
  rcases a with ⟨a,f,i,o⟩
  rcases b with ⟨b,g,p,q⟩
  rcases f with f|f <;> rcases g with g|g
  · omega
  · omega
  · omega
  have h : x+u ≤ 1 := by omega
  have z : x+y ≥ 1 → u+v ≥ 1 → x+y+u+v ≤ 3 := by omega
  omega

end
end FourColor.Augment.Local.Ladder
