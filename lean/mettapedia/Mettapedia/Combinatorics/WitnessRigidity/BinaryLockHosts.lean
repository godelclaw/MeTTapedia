import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockOverlap

/-!
# A single binary witness construction for every precommitted menu
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad RereadGap SkipProgram ProbeProjection ResidualMemory
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I J Q A K : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {p : Wiring I J} {M : Machine J Q} {out : Q → K}
variable {ok : Bits I → K → Prop} {yes : K → Prop} {l b h : ℕ}

structure Family (G : I → I → Prop) (side : I → Bool) (l : ℕ) : Prop where
  sym : ∀ i j, G i j → G j i
  across : Across G side
  degree : ∀ i, (nb G i).card ≤ 100
  dense : Dense G side
  hard : ResidualMemory.Hard G side l

theorem families :
    ∃ B : ℕ, 0 < B ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀,
      ∃ (G : SkipHosts.Vertex (Fin m) → SkipHosts.Vertex (Fin m) → Prop),
        Family G SkipHosts.color ((m+m)/B) := by
  obtain ⟨B,_,hb,_,m₀,hm₀,h⟩ := AdviceChannel.geometric
  refine ⟨ResidualMemory.budget B,by unfold ResidualMemory.budget;omega,
    m₀+ResidualMemory.budget B,by omega,?_⟩
  intro m hm
  obtain ⟨G,paint,s,hg,hfull,hu,_⟩ := h m (by omega)
  have he : Fintype.card (SkipHosts.Vertex (Fin m)) = m+m := by simp [SkipHosts.Vertex]
  have h' : Balanced G SkipHosts.color paint s := ⟨hg,hfull,even_right m⟩
  exact ⟨G,hg.sym,hg.across,hg.degree,dense hg.degree hfull h'.sides (by omega),
    he ▸ ResidualMemory.hard h' (B := B) (by rwa [he]) (by omega)⟩

variable {L V : Type} [Fintype L] [Fintype K]

theorem Family.select (hg : Family G side l) (hb : Fintype.card L = 2)
    (e : K → Labels G L → V) (F : K → Finset V)
    (a r : K → ℕ) (he : ∀ j, Load (e j) (F j) (a j))
    (hk : ∑ j, a j * r j ≤ 2^(Fintype.card I / 8)) :
    ∃ d : Labels G L, ∀ (J Q : Type) (p : Wiring I J) (M : Machine J Q) (out : Q → K),
      (∀ x, Legal G x ∨ ¬ Allowed G x → Returns M out (p.bit x)
        (fun j => Few (fiber (restriction G L) (e j) d x) (F j) (r j))) →
      Solves G p (relabel M (fun q => e (out q) d ∈ F (out q))) := by
  obtain ⟨d,hd⟩ := decode hg.sym hg.degree hg.across hg.dense hb e F a r he hk
  exact ⟨d,fun _ _ _ _ o hr => solves (out := o) hd hr⟩

theorem Family.isolation (hg : Family G side l) (hb : Fintype.card L = 2)
    (e : Labels G L → V) (he : Function.Injective e) (F : K → Finset V)
    (hk : Fintype.card K ≤ 2^(Fintype.card I / 8)) :
    ∃ d : Labels G L, ∀ (J Q : Type) (p : Wiring I J) (M : Machine J Q) (out : Q → K),
      (∀ x, Legal G x ∨ ¬ Allowed G x → Returns M out (p.bit x)
        (Isolation.Success (fiber (restriction G L) e d x) F)) →
      Solves G p (relabel M (fun q => e d ∈ F (out q))) := by
  obtain ⟨d,hd⟩ := injective hg.sym hg.degree hg.across hg.dense hb e he F hk
  exact ⟨d,fun _ _ _ _ o hr => solves (out := o) hd hr⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
