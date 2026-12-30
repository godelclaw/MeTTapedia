import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleLarge
import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankDimension

/-!
# A logarithmic witness length and sublinear number of positive indices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation PrefixFormula PrefixFormula.Form ProbeProjection ProbeProjection.Rows WitnessCut SkipTrace SkipLoad SkipSparse
open scoped Classical

noncomputable section

variable {I W : Type*} [Fintype I] {G : I → I → Prop} {x : Bits I}
variable {m h r : ℕ}

open ArcSample (Arc)

open ArcSample (Header)

abbrev Vars (m j : ℕ) := Fin (dimension m (m/j+1))

def size (G : I → I → Prop) (m j : ℕ) :=
  capacity (Fintype.card I) ((arcs G).card + width m * slots m (m/j+1))
    (dimension m (m/j+1))

structure Achieved (G : I → I → Prop) (m j : ℕ) : Prop where
  indices : width m * m ≤ 32*Fintype.card I
  bits : j * Fintype.card (Vars m j) ≤ 17*j + (2*j+8)*m
  realized : ∃ (z : Tag (Vars m j) ↪ Bits (Header (Vars m j)))
    (d : Bits (Vars m j)) (F : Index (Bits (Vars m j)) m → Finset (Bits (Vars m j)))
    (a : Scheme (Vars m j) I) (p : Wiring I (Address (size G m j) (Header (Vars m j)))),
      Physical G m (2*j) z F d a p

theorem upper (hv : 2^14 ≤ Fintype.card I) (ha : (arcs G).card ≤ 100 * Fintype.card I)
    (hd : 0 < (arcs G).card) (j : ℕ) (hj : 0 < j) :
    Achieved G (Nat.log 2 (Fintype.card I)) j := by
  let m := Nat.log 2 (Fintype.card I)
  obtain ⟨hm,hv',hv''⟩ := logs hv
  obtain ⟨hh,hw,he⟩ := rates hj hv'
  obtain ⟨e⟩ := encode ha hv'' (m/j+1)
  obtain ⟨z⟩ := ArcSample.header (Vars m j)
  have hc : capacity (Fintype.card I) (Fintype.card (Cell G m (m/j+1)))
      (Fintype.card (Vars m j)) ≤ size G m j := by simp only [cells,Vars,Fintype.card_fin,size,le_refl]
  obtain ⟨a,p,hp⟩ := physical ha hd hm hh hv'' e z hc
  exact ⟨hw,by simpa only [Vars,Fintype.card_fin] using he,
    z,e none,filters e,a,p,hp⟩

def Example (I : Type) [Fintype I] :=
  ∃ (G : I → I → Prop) (s : ℕ),
    Sparse G s ∧ 99*Fintype.card I ≤ (arcs G).card ∧
    ∀ j : ℕ, 0 < j → Achieved G (Nat.log 2 (Fintype.card I)) j

theorem all_large :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Example (SkipHosts.Vertex (Fin n)) := by
  obtain ⟨_,_,_,_,n₀,_,h⟩ := AdviceChannel.geometric
  refine ⟨max (2^14) n₀,?_⟩
  intro n hn
  obtain ⟨G,_,s,hg,_,_⟩ := h n (by omega)
  have he : 99 * Fintype.card (SkipHosts.Vertex (Fin n)) ≤ (arcs G).card := by
    have := hg.dense
    omega
  have hv : 2^14 ≤ Fintype.card (SkipHosts.Vertex (Fin n)) := by
    simp only [SkipHosts.Vertex,Fintype.card_sum,Fintype.card_fin]
    omega
  exact ⟨G,s,hg.toSparse,he,upper hv (arc_limit hg.degree) (by omega)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
