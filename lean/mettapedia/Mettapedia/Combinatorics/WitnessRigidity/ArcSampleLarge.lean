import Mettapedia.Combinatorics.WitnessRigidity.AdviceForest
import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleBoth

/-!
# A polynomial fixed list with bounded-error and exact costs on all large even sizes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArcSample
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation PrefixFormula PrefixFormula.Form ProbeProjection ProbeProjection.Rows WitnessCut SkipTrace SkipLoad SkipSparse
open scoped Classical

noncomputable section

variable {I K : Type*} [Fintype I] {G : I → I → Prop} {x y : Bits I}
variable {F : K → Finset (Bits I)} {m n : ℕ}


abbrev Header (I : Type*) [Fintype I] := Fin (Nat.clog 2 (Fintype.card I + 4))

theorem header (I : Type*) [Fintype I] : Nonempty (Tag I ↪ Bits (Header I)) := by
  apply Function.Embedding.nonempty_of_card_le
  apply Scale.tag_count.trans
  simpa only [Bits,Header,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card I + 4)

def sizeLimit (v : ℕ) := 5 + 408*v

theorem size_bound {s : ℕ} (hg : Sparse G s) : slots G ≤ sizeLimit (Fintype.card I) := by
  have := arc_limit hg.degree
  unfold slots sizeLimit
  omega

theorem list_length {Z : Type*} [Fintype Z] (G : I → I → Prop) (n : ℕ) :
    Fintype.card (Index G (Aux I Z n)) = (arcs G).card +
      (Fintype.card I+2) * (8*(n*(Fintype.card Z+1)+1)) + 1 := by
  rw [length]
  simp only [Aux,Menu,Fintype.card_prod,Fintype.card_fin]

def Example (I : Type) [Fintype I] :=
  ∃ (G : I → I → Prop) (e : Tag I ↪ Bits (Header I))
    (F : Aux I (Header I) (sizeLimit (Fintype.card I)) → Finset (Bits I))
    (a : Scheme I I) (p : Wiring I (Address (sizeLimit (Fintype.card I)) (Header I))),
    (arcs G).card ≤ 100 * Fintype.card I ∧
    a.size ≤ sizeLimit (Fintype.card I) ∧ a.uses = univ.toList ∧
    Tracks (solution G) a ∅ ∧ Narrow 0 a ∅ ∧
    (∀ x, dom e (sizeLimit (Fintype.card I)) (p.bit x)) ∧
    Comparison p (sat e (sizeLimit (Fintype.card I))) G F

theorem all_large :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Example (SkipHosts.Vertex (Fin m)) := by
  obtain ⟨_,_,_,_,m₀,hm₀,h⟩ := AdviceChannel.geometric
  refine ⟨m₀,?_⟩
  intro m hm
  have : NeZero m := ⟨by omega⟩
  obtain ⟨G,paint,s,hg,hr,_⟩ := h m hm
  have hb : Balanced G SkipHosts.color paint s := ⟨hg,hr,even_right _⟩
  obtain ⟨e⟩ := header (SkipHosts.Vertex (Fin m))
  obtain ⟨F,a,p,ha,hu,ht,hn,hp,hc⟩ := physical hb e (size_bound hg.toSparse)
  exact ⟨G,e,F,a,p,arc_limit hg.degree,ha,hu,ht,hn,hp,hc⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArcSample
