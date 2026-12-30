import Mettapedia.Combinatorics.WitnessRigidity.BinaryLockBanks

/-!
# Residuals at actual physical histories with all copies kept consistent
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
open Finset CrossRead Real ReadProduct FiniteCoupling SkipLaw SkipTrace SkipLoad RereadGap SkipProgram ProbeProjection ResidualMemory
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I J Q A K : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {p : Wiring I J} {M : Machine J Q} {out : Q → K}
variable {ok : Bits I → K → Prop} {yes : K → Prop} {l b h : ℕ}

def remainder (p : Wiring I J) (M : Machine J Q) (x : Bits I) (t : ℕ) : Test I :=
  fun y => Wins M (p.bit (fun i => if i ∈ p.support (seen M (p.bit x) t) then x i else y i))

def questions (p : Wiring I J) (M : Machine J Q) (q : Q) :=
  univ.filter fun f : Test I => ∃ x t, Wins M (p.bit x) ∧ atState M (p.bit x) t = q ∧
    f = remainder p M x t

def Used (p : Wiring I J) (M : Machine J Q) (q : Q) (j : J) :=
  ∃ x t, Wins M (p.bit x) ∧ atState M (p.bit x) t = q ∧ j ∈ seen M (p.bit x) t

def Next (p : Wiring I J) (M : Machine J Q) (q : Q) (j : J) :=
  ∃ x t u, Wins M (p.bit x) ∧ atState M (p.bit x) t = q ∧ j ∈ SkipProgram.read M (p.bit x) q u

variable [Fintype Q]

theorem consistent (p : Wiring I J) (M : Machine J Q) (q : Q) :
    atLabel (p.pull M) (atState (p.pull M)) q ⊆ questions p M q := by
  intro f hf
  obtain ⟨x,t,hx,hq,rfl⟩ := mem_label.mp hf
  obtain ⟨k,hk,he⟩ := visits p M x t
  refine mem_filter.mpr ⟨mem_univ _,x,k,(accepted ..).mp hx,hk.trans hq,?_⟩
  funext y
  rw [remainder,he,after]
  exact propext (accepted ..)

theorem both {q : Q} {i : I} (h : i ∈ live (p.pull M) (atState (p.pull M)) q) :
    ∃ j k, Used p M q j ∧ Next p M q k ∧ p.tap j = some i ∧ p.tap k = some i := by
  obtain ⟨⟨x,t,hx,ht,hi⟩,⟨y,u,v,hy,hu,hv⟩⟩ := mem_live.mp h
  obtain ⟨m,hm,he⟩ := visits p M x t
  obtain ⟨n,hn,_⟩ := visits p M y u
  obtain ⟨w,_,hw⟩ := history p M y q v
  rw [← he,Wiring.mem_support] at hi
  rw [hu,← hw,Wiring.mem_support] at hv
  obtain ⟨j,hj,hj'⟩ := hi
  obtain ⟨k,hk,hk'⟩ := hv
  exact ⟨j,k,⟨x,m,(accepted ..).mp hx,hm.trans ht,hj⟩,
    ⟨y,n,w,(accepted ..).mp hy,hn.trans hu,hk⟩,hj',hk'⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BinaryLock
