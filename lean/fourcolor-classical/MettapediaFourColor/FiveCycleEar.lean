import MettapediaFourColor.FiveCycleFields
import MettapediaFourColor.SingletonKempeRecolour

/-!
# A degree-three boundary vertex supplies the missing change of trace
-/
namespace FourColor.FiveCycleChoice

open Color KempeBoundarySplit KempeMatchingChromogram
open Fin.NatCast Fin.CommRing

open SimpleGraph BirkhoffFiveBasis
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {V : Type} {G : SimpleGraph V} (u : Fin 5 → V)

set_option maxHeartbeats 1300000 in
-- In B, the central port is a singleton between equal neighbours.
theorem repeated : ∀ (c : Fin 5 → Color) (i : Fin 5),
    Reading c = word (i-2) (i + 1) → c (i - 1) = c (i + 1) ∧ RootDifferent c i := by
  decide +kernel

/-- Two of the three neighbours agree, so the component containing
the central site in the old and spare colours is a singleton. -/
theorem spare [Finite V] (k : G.Coloring Color) {x y z : V}
    (xy : G.Adj x y) (xz : G.Adj x z) (ne : y ≠ z) (same : k y = k z)
    (low : (G.neighborSet x).ncard ≤ 3) :
    ∃ d : G.Coloring Color, ∃ h : History k d, h.length ≤ 1 ∧
      d x ≠ k x ∧ ∀ w, w ≠ x → d w = k w := by
  classical
  let _ := Fintype.ofFinite V
  let s := G.neighborFinset x
  have n : s.card ≤ 3 := by
    rw [← Set.fintypeCard_eq_ncard,card_neighborSet_eq_degree] at low
    exact (G.card_neighborFinset_eq_degree x).trans_le low
  have few : (s.image k).card < s.card := by
    refine lt_of_le_of_ne Finset.card_image_le ?_
    intro eq
    exact ne ((Finset.card_image_iff.mp eq) ((G.mem_neighborFinset _ _).mpr xy)
      ((G.mem_neighborFinset _ _).mpr xz) same)
  have miss : ∃ c : Color, c ∉ insert (k x) (s.image k) := by
    by_contra! none
    have le := Finset.card_le_card
      (show Finset.univ ⊆ insert (k x) (s.image k) from fun v _ => none v)
    rw [Finset.card_univ,show Fintype.card Color = 4 by decide] at le
    have bound := Finset.card_insert_le (k x) (s.image k)
    omega
  obtain ⟨c,hc⟩ := miss
  have allowed (w : V) (adj : G.Adj x w) : k w ≠ c :=
    fun hw => hc (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨w,(G.mem_neighborFinset _ _).mpr adj,hw⟩))
  obtain ⟨d,h,cost,read⟩ := SingletonKempeRecolour.recolour k x c allowed
  refine ⟨d,h,cost,?_,fun w diff => by rw [read,ite_eq_right diff]⟩
  rw [read,ite_eq_left rfl]
  exact fun eq => hc (Finset.mem_insert.mpr (.inl eq))

theorem ear [Finite V] (inject : Function.Injective u)
    (edges : ∀ i, G.Adj (u i) (u (i + 1))) (closed : KempeClosed (Side G u))
    (i : Fin 5) (low : (G.neighborSet (u i)).ncard ≤ 3)
    (state : B (Side G u) i) : A (Side G u) (i-2) ∨ A (Side G u) (i+2) := by
  obtain ⟨k,read⟩ := state
  rw [List.map_ofFn] at read
  obtain ⟨same,diff⟩ := repeated (view u k) i read.symm
  have left : G.Adj (u i) (u (i - 1)) := by simpa using (edges (i - 1)).symm
  have split : i-1 ≠ i+1 := (by decide : ∀ a : Fin 5, a-1 ≠ a+1) i
  obtain ⟨d,_,_,fresh,rest⟩ := spare k left (edges i) (inject.ne split) same low
  have missing : Cone (view u d) := by
    refine ⟨k (u i), fun j => ?_⟩
    by_cases e : i = j
    · exact e ▸ fresh
    · change d (u j) ≠ k (u i)
      rw [rest _ (inject.ne (Ne.symm e))]
      exact (diff j e).symm
  have again : d (u (i - 1)) = d (u (i + 1)) := by
    have away : ∀ a : Fin 5, a-1 ≠ a ∧ a+1 ≠ a := by decide
    rw [rest _ (inject.ne (away i).1),rest _ (inject.ne (away i).2)]
    exact same
  obtain ⟨j,h | h⟩ := classify _ (proper u edges d)
  · have actual : A (Side G u) j := named u closed d h.2.2
    rcases h.2.1 i again with rfl | rfl
    · exact .inl actual
    · exact .inr actual
  · exact (h.1 missing).elim

end FourColor.FiveCycleChoice
