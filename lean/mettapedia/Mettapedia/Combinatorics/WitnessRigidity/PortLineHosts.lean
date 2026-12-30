import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockHosts
import Mettapedia.Combinatorics.WitnessRigidity.PortLineTest

/-!
# Eight-bit parity witnesses on the hard graph family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead SkipLaw SkipTrace SkipEdge SkipLoad RereadGap BinaryLock FiniteCoupling SkipProgram ProbeProjection
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I : Type} [Fintype I] {G : I → I → Prop} {x : Bits I}
variable {side : I → Bool} {paint : I × I → SkipHosts.Dye} {k : ℕ}

variable {A K V : Type} [Fintype A] [Fintype K]
variable {l : ℕ} {s : TripleCNF.Slots I I 100}

structure Panel (G : I → I → Prop) (side : I → Bool) (s : TripleCNF.Slots I I 100)
    (l : ℕ) : Prop where
  graph : ∃ (paint : I × I → SkipHosts.Dye) (k : ℕ), Host G side paint k
  hard : ResidualMemory.Hard G side l
  list : Listing s G

theorem panels :
    ∃ B : ℕ, 0 < B ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀,
      ∃ (G : SkipHosts.Vertex (Fin m) → SkipHosts.Vertex (Fin m) → Prop), ∃ s,
        Panel G SkipHosts.color s ((m+m)/B) := by
  obtain ⟨B,_,hb,_,m₀,hm₀,h⟩ := AdviceChannel.geometric
  refine ⟨ResidualMemory.budget B,by unfold ResidualMemory.budget;omega,
    m₀+ResidualMemory.budget B,by omega,?_⟩
  intro m hm
  obtain ⟨G,paint,k,hg,hfull,hu,_⟩ := h m (by omega)
  have he : Fintype.card (SkipHosts.Vertex (Fin m)) = m+m := by simp [SkipHosts.Vertex]
  have h' : Balanced G SkipHosts.color paint k := ⟨hg,hfull,even_right m⟩
  obtain ⟨s,hs⟩ := listing hg.degree
  exact ⟨G,s,⟨paint,k,hg⟩,he ▸ ResidualMemory.hard h' (B := B) (by rwa [he]) (by omega),hs⟩

theorem Panel.select (hg : Panel G side s l) (ha : Fintype.card A = 8)
    (e : K → (I → Bits A) → V) (F : K → Finset V) (b r : K → ℕ)
    (he : ∀ j, Load (e j) (F j) (b j))
    (hk : 40401 * (∑ j, b j * r j) < 2^level (Fintype.card I)) :
    ∃ d : I → Bits A, ∀ (J Q : Type) (p : Wiring I J) (M : Machine J Q) (out : Q → K),
      (∀ x, Legal G x ∨ ¬ Allowed G x → Returns M out (p.bit x)
        (fun j => Few (observed (feasible s) (e j) d x) (F j) (r j))) →
      Solves G p (relabel M (fun q => e (out q) d ∈ F (out q))) := by
  obtain ⟨_,_,hh⟩ := hg.graph
  obtain ⟨d,hd⟩ := hg.list.locality.decode hh ha e F b r he hk
  exact ⟨d,fun _ _ _ _ o hr => solves (out := o) hd hr⟩

theorem Panel.isolate (hg : Panel G side s l) (ha : Fintype.card A = 8)
    (e : (I → Bits A) → V) (he : Function.Injective e) (F : K → Finset V)
    (hk : 40401 * Fintype.card K < 2^level (Fintype.card I)) :
    ∃ d : I → Bits A, ∀ (J Q : Type) (p : Wiring I J) (M : Machine J Q) (out : Q → K),
      (∀ x, Legal G x ∨ ¬ Allowed G x → Returns M out (p.bit x)
        (Isolation.Success (observed (feasible s) e d x) F)) →
      Solves G p (relabel M (fun q => e d ∈ F (out q))) := by
  obtain ⟨_,_,hh⟩ := hg.graph
  obtain ⟨d,hd⟩ := hg.list.locality.isolate hh ha e he F hk
  exact ⟨d,fun _ _ _ _ o hr => solves (out := o) hd hr⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
