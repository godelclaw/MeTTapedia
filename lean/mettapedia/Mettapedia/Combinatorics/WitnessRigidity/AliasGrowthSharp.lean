import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthUpper
import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthLower
import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthWiring

/-!
# Sharp growth in free branching program size under identification of sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory SkipProgram ProbeProjection Replication
open scoped Classical

noncomputable section

theorem ratio {q s b : ℕ} (hq : q ≤ 2 + 200*b*((b+b)*2))
    (hs : (40*b*b+1)*2^b ≤ s*2) : q*2^b ≤ 40*s := by
  have hh : q ≤ 20*(40*b*b+1) := hq.trans (by nlinarith)
  calc
    _ ≤ 20*(40*b*b+1)*2^b := Nat.mul_le_mul_right _ hh
    _ = 20*((40*b*b+1)*2^b) := mul_assoc ..
    _ ≤ 20*(s*2) := Nat.mul_le_mul_left _ hs
    _ = _ := by ring

/-- All input bits are copied positively. The number of duplicated
source sites is exact. The physical computation is globally read-once. -/
theorem sharp (b : ℕ) (hb : 0 < b) :
    ∃ (I J Q : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype Q)
      (p : Wiring I J) (M : Machine J Q),
      Fintype.card I = b+200*b*b ∧ Fintype.card J = 400*b*b ∧
      (∀ j, p.mask j = false ∧ p.tap j ≠ none) ∧ (aliases p univ).card = b ∧
      Free M ∧ Fintype.card Q ≤ 800*b*b+2 ∧
      ∀ (T : Type) [Fintype T] (P : Machine I T),
        Wins P = project p (Wins M) → Free P → Fintype.card Q * 2^b ≤ 40 * Fintype.card T := by
  let I := Fin b
  let R := Fin (200*b)
  have he : Fintype.card I = b := Fintype.card_fin _
  have hr : Fintype.card R = 200*b := Fintype.card_fin _
  obtain ⟨u,hu⟩ := choose_rows I R he hb hr
  have hc := middle u hr he hb hu
  obtain ⟨Q,hq,M,hm,hw,hn⟩ := upper u I
  rw [hr,he] at hn
  refine ⟨I ⊕ (R × I),R × (I ⊕ I),Q,inferInstance,inferInstance,hq,wire I R I,M,
    ?_,?_,fun _ => ⟨rfl,by simp [wire]⟩,?_,hm,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_prod,he,hr]
  · rw [Fintype.card_prod,Fintype.card_sum,he,hr]
    ring
  · rw [exact_aliases I I (R := R) (by omega),he]
  · exact hn.trans (by nlinarith)
  intro T _ P hp hf
  rw [hw,projected] at hp
  have hh := hc.free hp hf
  rw [he] at hh
  exact ratio hn hh

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
