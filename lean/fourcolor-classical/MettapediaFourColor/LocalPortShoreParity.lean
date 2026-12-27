import MettapediaFourColor.LocalPortShorePiece
import MettapediaFourColor.LocalPortRingParity
import MettapediaFourColor.LocalEscortTarget

/-!
# Parity and single crossings of arbitrary cubic cuts
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Shore
open Fence Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M B H : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {a : F2} {R S D : Finset V} {x y : V}

omit [DecidableRel G.Adj] in
theorem split (H : SimpleGraph V) (S : Finset V) :
    ∃ k : ℕ, incident H S = 2 * k + ports H S := by
  obtain ⟨k,e⟩ := Ring.even_sum H S
  refine ⟨k,?_⟩
  rw [← e,ports,sum_exits,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have z : Ring.near H S i = H.neighborFinset i ∩ S := by
    ext; simp [Ring.near,and_comm]
  rw [z,Finset.card_inter_add_card_sdiff]

omit [DecidableRel G.Adj] in
theorem additive (sub : B ≤ G) (R : Finset V) :
    ports G R = ports B R + ports (G \ B) R := by
  simp only [ports,sum_exits]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have k : B.neighborFinset i \ R ⊆ G.neighborFinset i \ R := by
    intro j h
    simp only [Finset.mem_sdiff,mem_neighborFinset] at h ⊢
    exact ⟨sub h.1,h.2⟩
  have eq : ((G \ B).neighborFinset i \ R) =
      (G.neighborFinset i \ R) \ (B.neighborFinset i \ R) := by
    ext; simp; tauto
  rw [eq,add_comm,Finset.card_sdiff_add_card_eq_card k]

omit [DecidableRel G.Adj] in
theorem parity (b : Full G B) (R : Finset V) : R.card % 2 = ports B R % 2 := by
  obtain ⟨k,e⟩ := split B R
  rw [perfect b] at e
  omega

omit [DecidableRel G.Adj] in
theorem single (B : SimpleGraph V) (R : Finset V) (h : ports B R = 1) :
    ∃ i j, i ∈ R ∧ j ∉ R ∧ B.Adj i j ∧
      ∀ ⦃x y⦄, B.Adj x y → x ∈ R → y ∉ R → x = i ∧ y = j := by
  unfold ports cost at h
  obtain ⟨d,k⟩ := Finset.card_eq_one.mp h
  have q := mem_exits.mp (show d ∈ exits B R by rw [k]; simp)
  refine ⟨_,_,q.1,q.2,d.adj,?_⟩
  intro x y e u v
  have m : (⟨(x,y),e⟩ : B.Dart) ∈ exits B R := mem_exits.mpr ⟨u,v⟩
  rw [k,Finset.mem_singleton] at m
  exact ⟨congrArg (fun z : B.Dart => z.fst) m,congrArg (fun z : B.Dart => z.snd) m⟩

omit [DecidableEq V] in
theorem third (g : Geometry G) (b : Full G B) (h : Full (G \ B) H) :
    Full (G \ B) ((G \ B) \ H) := by
  have k := Escort.third g b (lift_full h) (fun _ _ e l => (h.sub l).2 e)
  have e : (G \ (B ⊔ H)) = (G \ B) \ H := by ext; simp; tauto
  rw [e] at k
  exact ⟨⟨sdiff_le,k.unique⟩,k.hit⟩

theorem one_of_four (g : Geometry G) (b : Full G B) (h : Full (G \ B) H)
    (odd : R.card % 2 = 1) (four : ports (G \ B) R ≤ 4) :
    ∃ K, Full (G \ B) K ∧ ports K R = 1 := by
  have k := third g b h
  have := parity h R
  have := parity k R
  have := additive h.sub R
  by_cases z : ports H R = 1
  · exact ⟨_,h,z⟩
  exact ⟨_,k,by omega⟩

end Shore

end
end FourColor.Augment.Local.Port.Height
