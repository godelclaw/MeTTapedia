import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockVisits
import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryLocal
import Mettapedia.Combinatorics.WitnessRigidity.ResidualMemoryPull
import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockDecode

/-!
# The accepted language of an unrestricted selector after decoding
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad RereadGap SkipProgram ProbeProjection ResidualMemory
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I J Q A K : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {p : Wiring I J} {M : Machine J Q} {out : Q → K}
variable {ok : Bits I → K → Prop} {yes : K → Prop} {l b h : ℕ}

def Returns (M : Machine J Q) (out : Q → K) (w : Bits J) (good : K → Prop) :=
  ∃ path z, Halt M w M.start path z ∧ good (out z)

theorem wins_iff (M : Machine J Q) (out : Q → K) (yes : K → Prop) (w : Bits J) :
    Wins (relabel M (yes ∘ out)) w ↔ Returns M out w yes := by
  constructor
  · rintro ⟨t,hq,hf⟩
    obtain ⟨path,ht,_⟩ := reached hq
    exact ⟨path,_,Halt.relabel_iff.mp ht,hf⟩
  rintro ⟨path,z,ht,hz⟩
  have he := (Halt.relabel_iff (yes := yes ∘ out)).mpr ht
  refine ⟨path.length,?_⟩
  erw [atState,he.runs.1]
  exact ⟨he.terminal,hz⟩

def Solves (G : I → I → Prop) (p : Wiring I J) (M : Machine J Q) :=
  (∀ x, Legal G x → Wins M (p.bit x)) ∧ (∀ x, Wins M (p.bit x) → Allowed G x)

theorem solves (hd : Separates ok yes (Legal G) (Allowed G))
    (hr : ∀ x, Legal G x ∨ ¬ Allowed G x → Returns M out (p.bit x) (ok x)) :
    Solves G p (relabel M (yes ∘ out)) := by
  refine ⟨fun x hx => (wins_iff ..).mpr ?_,fun x hw => by_contra (fun hn => ?_)⟩
  · obtain ⟨path,z,ht,hz⟩ := hr x (.inl hx)
    exact ⟨path,z,ht,(hd _ _ hz).1 hx⟩
  obtain ⟨path,z,ht,hz⟩ := hr x (.inr hn)
  obtain ⟨_,u,hu,hy⟩ := (wins_iff ..).mp hw
  obtain ⟨_,rfl⟩ := ht.unique hu
  exact hn ((hd _ _ hz).2 hy)

theorem Solves.pull [Fintype Q] (hs : Solves G p M) :
    (∀ x, Legal G x → Wins (p.pull M) x) ∧ (∀ x, Wins (p.pull M) x → Allowed G x) := by
  exact ⟨fun x hx => (accepted p M x).mpr (hs.1 x hx),fun x hx => hs.2 x ((accepted p M x).mp hx)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
