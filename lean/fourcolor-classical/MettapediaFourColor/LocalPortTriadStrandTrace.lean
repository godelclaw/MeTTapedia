import MettapediaFourColor.LocalPortTriadStrandRules

/-!
# Growing the least simultaneous choice from either end of a shared fault
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore Gram
namespace Strand
variable {W : Type} {G : SimpleGraph W} {i j k : W} {s t : Spot G}
  {a b c : W → W → Trit} {U V : Spot G → Prop}


inductive Forces (a b c : W → W → Trit) : (Bool × Spot G) → (Bool × Spot G) → Prop
  | left {s t : Spot G} : Joined a s t → Forces a b c (false,s) (false,t)
  | right {s t : Spot G} : Joined c s t → Forces a b c (true,s) (true,t)
  | send {t : Spot G} : Gram.sample t b + Gram.sample t a = 0 → Forces a b c (false,t) (true,t)
  | back {t : Spot G} : Gram.sample t b + Gram.sample t c = 0 → Forces a b c (true,t) (false,t)

def reaches (a b c : W → W → Trit) (r : Spot G) (d k : Bool) (t : Spot G) :=
  ReflTransGen (Forces a b c) (d, r) (k,t)

def Conflict (a b c : W → W → Trit) (r : Spot G) (d : Bool) :=
  ∃ t, Gram.sample t b + Gram.sample t a + Gram.sample t c = 0 ∧
    reaches a b c r d false t ∧ reaches a b c r d true t

def picked (U V : Spot G → Prop) : Bool × Spot G → Prop
  | (false,s) => U s
  | (true,s) => V s

variable {r : Spot G} {d k : Bool}

theorem Resolved.step (h : Resolved a b c U V) {v w : Bool × Spot G}
    (m : Forces a b c v w) : picked U V v → picked U V w := by
  cases m with
  | left e => exact h.left e
  | right e => exact h.right e
  | send e => exact h.sends _ e
  | back e => exact h.returns _ e

theorem Resolved.seed (h : Resolved a b c U V) (q : picked U V (d, r))
    (p : reaches a b c r d k t) : picked U V (k,t) := by
  have aux {w} (j : ReflTransGen (Forces a b c) (d, r) w) : picked U V w := by
    induction j with
    | refl => exact q
    | tail _ m ih => exact h.step m ih
  exact aux p

theorem Resolved.clear (h : Resolved a b c U V) (q : picked U V (d, r)) :
    ¬ Conflict a b c r d := by
  rintro ⟨t,z,l,m⟩
  exact h.clash t z (h.seed q l) (h.seed q m)

structure Rooted (a b c : W → W → Trit) (r : Spot G) : Prop where
  fault : Gram.sample r b = 0
  links : ∀ t, Gram.sample t b = 0 → Joined a r t ∧ Joined c r t

theorem Rooted.grow (h : Rooted a b c r) (q : ¬ Conflict a b c r d) :
    Resolved a b c (reaches a b c r d false) (reaches a b c r d true) := by
  refine ⟨fun _ _ m k => ReflTransGen.tail k (.left m),
    fun _ _ m k => ReflTransGen.tail k (.right m),?_,
    fun _ e k => ReflTransGen.tail k (.send e),fun _ e k => ReflTransGen.tail k (.back e),
    fun t e l m => q ⟨t,e,l,m⟩⟩
  intro t e
  obtain ⟨l,m⟩ := h.links t e
  cases d
  · exact .inl (ReflTransGen.single (.left l))
  · exact .inr (ReflTransGen.single (.right m))

theorem criterion (h : Rooted a b c r) :
    (∃ U V : Spot G → Prop, Whole a U ∧ Whole c V ∧ Regular G (merge a b c U V)) ↔
      ∃ d, ¬ Conflict a b c r d := by
  constructor
  · rintro ⟨U,V,w⟩
    have e := exact_rules.mpr w
    rcases e.hole r h.fault with p|p
    · exact ⟨false,e.clear (d := false) p⟩
    · exact ⟨true,e.clear (d := true) p⟩
  · rintro ⟨d,q⟩
    exact ⟨_,_,exact_rules.mp (h.grow q)⟩

end Strand

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
