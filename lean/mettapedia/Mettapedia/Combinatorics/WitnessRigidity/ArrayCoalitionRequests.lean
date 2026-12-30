import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionPanel

/-!
# Exact public-coin success when the pair table selects the questions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section


variable {I U M : Type} [Fintype I] [Fintype U] [Fintype M] {d : ℕ} {s : ℝ}
variable (q : PublicRequest I U d)

omit [Fintype M] in
theorem PublicRequest.translate {Ω : Type} [Fintype Ω] (C : Family I I) (hd : C.weight = d)
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (h : ℕ) :
    Protocol Minimum q.responses joint M (Reliable (within h) p s) ↔
    Protocol Minimum q.switches joint M (Reliable (closeWord (I := U) h) p s) := by
  constructor
  · apply recodeWith p hp (fun u v i => Function.invFun (tailValue d (q.level u i)) (v i))
    intro V hv v hg
    refine le_trans (card_le_card ?_) hg
    intro i hi
    obtain ⟨hm,hh⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hm,fun h' => hh ?_⟩
    rw [q.values C hd hv i] at h'
    exact (Function.leftInverse_invFun (tail_injective (q.high _ i)) (q.switches V i)).symm.trans
      (congrArg (Function.invFun (tailValue d (q.level (joint V) i))) h')
  apply recodeWith p hp (fun u v i => tailValue d (q.level u i) (v i))
  intro V hv v hg
  refine le_trans (card_le_card ?_) hg
  intro i hi
  obtain ⟨hm,hh⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hm,fun h' => hh ?_⟩
  exact (q.values C hd hv i).trans (congrArg _ h')

theorem PublicRequest.criterion [Nonempty M] (C : Family I I) (hl : C.label = id)
    (hd : C.weight = d) (h : ℕ) :
    Protocol Minimum q.responses joint M (Reliable (within h) (uniformMass (U → Bool)) s) ↔
      Attain M (closeWord (I := U) h) s :=
  (q.translate C hd _ (fun _ => by unfold uniformMass; positivity) h).trans
    ((translateWords h).sharp (q.section_map C hl hd))

def PublicRequest.possible (M : Type) (h : ℕ) (s : ℝ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ), (∀ w, 0 ≤ p w) ∧ (∑ w, p w = 1) ∧
    Protocol Minimum q.responses joint M (Reliable (within h) p s)

theorem PublicRequest.code [Nonempty M] (C : Family I I) (hl : C.label = id)
    (hd : C.weight = d) (h : ℕ) :
    q.possible M h s ↔ Attain M (closeWord (I := U) h) s := by
  constructor
  · rintro ⟨Ω,_,p,hp,ht,hs⟩
    exact (q.section_map C hl hd).bound _ p hp ht s ((q.translate C hd p hp h).mp hs)
  intro ha
  exact ⟨U → Bool,inferInstance,uniformMass _,fun _ => by unfold uniformMass; positivity,
    uniform_sum,(q.criterion C hl hd h).mpr ha⟩

theorem requests (r : ℕ) :
    ∃ (I : Type) (_ : Fintype I), Fintype.card I = 71*4^r ∧
      (∃ V : Finset (Finset I), Minimum V) ∧
      ∀ (U M : Type) [Fintype U] [Fintype M] [Nonempty M]
        (q : PublicRequest I U ((71*4^r+1)/3)) (h : ℕ) (s : ℝ),
        (q.possible M h s ↔ Attain M (closeWord (I := U) h) s) ∧
        (q.possible M 0 s ↔ s ≤ 1 ∧ (2 : ℝ)^Fintype.card U*s ≤ Fintype.card M) := by
  obtain ⟨I,_,C,hc,hl⟩ := cube r
  have hd : C.weight = (71*4^r+1)/3 := by
    have := (C.valid fun _ => false).size
    omega
  refine ⟨I,_,hc,⟨_,C.minimal fun _ => false⟩,?_⟩
  intro U M _ _ _ a h s
  refine ⟨a.code C hl hd h,?_⟩
  rw [a.code C hl hd 0,zero_error,exact_chance]
  simp

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
