import Mettapedia.Combinatorics.WitnessRigidity.PortLineSize

/-!
# A compact hard family of satisfiable grids for every polynomial menu bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap TripleCNF
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I K Q V H : Type} [Fintype I] [Fintype K] {G : I → I → Prop}
variable {s : Slots I I 100} {side : I → Bool} {l : ℕ}

def original {I : Type} (z : Bits (Site I 100)) : Bits (I × Addr) :=
  fun p => data z p.1 p.2

theorem original_injective {I : Type} (s : Slots I I 100) :
    Function.Injective (original ∘ wire s) := by
  intro u v he
  funext i a
  exact congrFun he (i,a)

def Both {I : Type} [Fintype I] (G : I → I → Prop) (s : Slots I I 100) (l n d : ℕ) :=
  ∀ (K : Type) [Fintype K], Fintype.card K ≤ length n ^ d →
    (∀ F : K → Finset (Bits (Site I 100)), Demands G s l
      (fun g => Isolation.Success (models g) F) (fun u j => wire s u ∈ F j)) ∧
    (∀ F : K → Finset (Bits (I × Addr)), Demands G s l
      (fun g => Isolation.Success (view original g) F) (fun u j => original (wire s u) ∈ F j))

theorem Panel.both (hg : Panel G side s l) {d : ℕ} (hn : start d ≤ Fintype.card I) :
    Both G s l (Fintype.card I) d := by
  intro K _ hk
  have he := lt_of_le_of_lt (Nat.mul_le_mul_left 40401 hk) (power I hn)
  refine ⟨fun F => ?_,fun F => hg.fixed original (original_injective s) F he⟩
  simpa only [view_id,id_eq] using hg.fixed id (wire_injective s) F he

theorem all_large :
    ∃ B : ℕ, 0 < B ∧ ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let I := SkipHosts.Vertex (Fin m)
      let n := m+m
      let Y := Site I 100
      let J := Fields I
      Fintype.card Y = 1 + 1120*n ∧ Fintype.card J = 1 + 4129*n ∧
      size Y J = length n ∧ Nonempty (Y ↪ Bits (Names Y)) ∧
      HasMenu (models (Y := Y) (J := J)) ∧ HasMenu (view (original (I := I)) (J := J)) ∧
      ∃ (G : I → I → Prop) (s : Slots I I 100),
        Panel G SkipHosts.color s (n/B) ∧ Both G s (n/B) n d := by
  obtain ⟨B,hB,m₀,_,h⟩ := panels
  refine ⟨B,hB,fun d => ⟨m₀+start d+64,?_⟩⟩
  intro m hm
  obtain ⟨G,s,hg⟩ := h m (by omega)
  let I := SkipHosts.Vertex (Fin m)
  have he : Fintype.card I = m+m := by simp [I,SkipHosts.Vertex]
  have hb := hg.both (d := d) (by change start d ≤ Fintype.card I;omega)
  have hu := sites I
  have hv := fields I
  have hw := bits I
  obtain ⟨hh,hj⟩ := menus I (by omega)
  change Both G s _ (Fintype.card I) d at hb
  rw [he] at hu hv hw hb
  exact ⟨hu,hv,hw,names _,hh,hj,G,s,hg,hb⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
