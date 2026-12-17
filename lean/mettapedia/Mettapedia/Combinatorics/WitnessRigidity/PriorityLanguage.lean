import Mettapedia.Combinatorics.WitnessRigidity.PriorityClause
import Mettapedia.Combinatorics.WitnessRigidity.TwoEquations

/-!
# Certificates for signed instances and the support dichotomy

A predicate captured at degree q gives certificates for every signed
instance. For nonconstant ternary supports through three halves the
same q is attainable by a single signed clause.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {J : Type*} [Fintype J] [DecidableEq J] {K : Type*} [Field K]
  {A D E : Finset (Finset J)} {x y : Finset J} {k d : ℕ}
variable {I : Type*} [LinearOrder I] {S : Finset I} {B : I → Finset J → Prop}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ι → Prop}
  {f : Finset ι → F} {m q : ℕ}

open Corner

omit [LinearOrder I] in
theorem Captures.certifies (h : Captures P q) (g : Instances P B S)
    (D : Set (Finset J)) : Certifies (space F (terms J q)) B D S := by
  intro i hi x _ b
  obtain ⟨p,hp,e⟩ := g i hi
  obtain ⟨u,hu,ne,zero⟩ := h (p x) (fun ok => ((e x).mp ok) b)
  exact ⟨_,compose_mem hu hp,ne,fun y _ good => zero _ ((e y).mpr good)⟩

theorem Captures.linear (h : Closed P) : Captures P 1 := by
  intro x bad
  have b : ¬ Hull P x := fun a => bad (h _ a)
  unfold Hull at b
  push Not at b
  obtain ⟨L,hL,g,ne⟩ := b
  exact ⟨L,hL.cost.degree,ne,g⟩

theorem Captures.two {C : Prop} (h : Presentation f C) :
    Captures (fun x => f x ≠ 0) 2 := by
  obtain ⟨L,u,v,lin,hu,hv,e,_⟩ := h
  intro x bad
  by_cases a : ∀ i, L i x = 0
  · by_cases b : u x = 0
    · exact ⟨v,hv,fun z => bad ((e x).mpr ⟨a,b,z⟩),fun _ h => ((e _).mp h).2.2⟩
    exact ⟨u,hu,b,fun _ h => ((e _).mp h).2.1⟩
  push Not at a
  obtain ⟨i,b⟩ := a
  exact ⟨L i,((lin i).cost.mono (by decide : 1 ≤ 2)).degree,b,fun _ h => ((e _).mp h).1 i⟩

def Nonconstant (P : Finset ι → Prop) := (∃ x, P x) ∧ (∃ x, ¬ P x)

theorem exact_degree (h : DegreeLE f d) (hn : Fintype.card ι = d+m)
    (t : 2 * weight f ≤ 3 * 2^m) (live : Nonconstant (fun x => f x ≠ 0)) :
    let R := fun x => f x ≠ 0
    (Closed R ∧ ExactDegree R 1) ∨ (¬ Closed R ∧ ExactDegree R 2) := by
  by_cases b : Closed fun x => f x ≠ 0
  · obtain ⟨⟨a,ha⟩,⟨z,hz⟩⟩ := live
    exact Or.inl ⟨b,Captures.linear b,one_clause ha hz⟩
  exact Or.inr ⟨b,Captures.two (h.two_equations hn t),two_clause b (stable h hn t)⟩

theorem exact_indicator (h : DegreeLE f d) (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (t : 2 * weight f < 3 * 2^m) (live : Nonconstant (fun x => f x ≠ 0)) :
    ExactDegree (fun x => f x ≠ 0) 1 := by
  rcases exact_degree h hn t.le live with e|e
  · exact e.2
  exact (e.1 (strict_indicator h hf hn t)).elim

theorem Captures.relative (h : Captures P q) (g : Instances P B S)
    (d : Downward D) (e : Downward E) (eq : solutions B D S = ↑E) (k : ℕ) :
    Generated (terms J q) D E ∧
    (core B D k S).card ≤ k * ((terms J q ∩ D) \ E).card :=
  ⟨generated (h.certifies g _) d e eq,gap_faces (h.certifies g _) d e eq k⟩

omit [Fintype ι] in
theorem Clause.sharp (h : Clause P q) (ready : Generated (terms J q) D E)
    (d : Downward D) (e : Downward E) (p : 0 < k) :
    let b := forbidden (terms J q) D E k
    Instances P b univ ∧ solutions b D univ = ↑E ∧
    ∀ T, Preserves b D k univ T → T.card = k * ((terms J q ∩ D) \ E).card :=
  ⟨h.examples,ready.tight d e p⟩

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
