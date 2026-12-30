import Mettapedia.Combinatorics.WitnessRigidity.TriggerAmbiguity

/-!
# Decision certificates with ambiguity and arbitrary observation blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw ProbeProjection FiberReserve FiberCorner SkipProgram Replication FiberMonitor
open scoped Classical

noncomputable section

variable {I J A K Y : Type} [Fintype I] [Fintype J] {G : I → I → Prop}
variable {p : Wiring I J} {g h r D m L b : ℕ} {P : Finset Y → Prop}
variable {V Q : A → Type} [∀ j, AddCommGroup (V j)] [∀ j, Fintype (Q j)]
variable {v : ∀ j, J → V j} {s : ∀ j, V j} {M : ∀ j, Machine J (Q j)}
variable {out : ∀ j, Q j → K} {dom : Bits J → Prop} {sat : Bits J → Y → Prop}
variable {F : A → K → Finset Y}

variable {E : Type} [Fintype E] {T : I → Finset E}
variable {a : Setting E r} {W : Word E r → Finset Y} {z : Y} {R : Bits I → Y → Prop}

def Useful (M : ∀ j, Machine J (Q j)) (out : ∀ j, Q j → K) (j : A) (k : K) :=
  ∃ q, (M j).query q = none ∧ out j q = k

def permits (P : Finset Y → Prop) (M : ∀ j, Machine J (Q j))
    (out : ∀ j, Q j → K) (F : A → K → Finset Y)
    (R : Bits I → Y → Prop) (j : A) (x : Bits I) (k : K) :=
  Useful M out j k ∧ Returns P (R x) (F j k)

omit [Fintype I] [Fintype J] [∀ j, Fintype (Q j)] in
theorem Rich.certifies (hr : Rich G T W a z R) (ht : Represents T (Legal G))
    (hp : Antitone P) (j : A)
    (hd : ∀ q, z ∈ F j (out j q) → center a ∈ heavy P W (F j (out j q)))
    (hm : ∀ q, (missing (heavy P W (F j (out j q))) a).card ≤ g) :
    Certifies G (permits P M out F R j) g := by
  rintro x hx _ ⟨⟨q,_,rfl⟩,ho⟩
  have he := hd q (hr.forces hx ho)
  obtain ⟨U,hu,hz,hh⟩ := zeros ht hx (missing (heavy P W (F j (out j q))) a)
  refine ⟨U,hu.trans (hm q),hz,?_⟩
  intro u hw hk
  apply (ht u).mpr
  rintro ⟨e,he'⟩
  exact hh u hw e (hr.confined hp he' hk.2 he) he'

omit [Fintype E] [∀ j, Fintype (Q j)] in
theorem Bounded.cover (hm : Bounded P v s M out dom sat F (Fintype.card I / 95))
    (hp : p.Separate univ) (hw : ∀ x, dom (p.bit x))
    (hr : Rich G T W a z (sat ∘ p.bit)) :
    Covers p G v s M out (permits P M out F (sat ∘ p.bit)) (Fintype.card I / 95) := by
  constructor
  · intro x _
    obtain ⟨j,hj,l,q,ht,hb⟩ := hm.fast _ (hw x) ⟨_,hr.always x⟩
    refine ⟨j,hj,l,q,ht,(cost_bound _ _ _ hb).trans ((min_le_right _ _).trans ?_)⟩
    rw [(aliases_empty _ _).mpr hp,card_empty,zero_add]
  intro j x hj l q ht
  exact ⟨⟨q,ht.terminal,rfl⟩,hm.sound j _ (hw x) ⟨_,hr.always x⟩ hj _ _ ht⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
