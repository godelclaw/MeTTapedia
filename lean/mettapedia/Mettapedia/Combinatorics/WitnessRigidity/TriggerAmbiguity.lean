import Mettapedia.Combinatorics.WitnessRigidity.TriggerCovering

/-!
# Terminal guarantees on arbitrary hereditary classes of answer sets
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

def Returns (P : Finset Y → Prop) (R : Y → Prop) (U : Finset Y) :=
  (∃ z ∈ U, R z) ∧ P (U.filter R)

/-- An answer must be nonempty and obey a promise on its entire surviving set. -/
structure Bounded (P : Finset Y → Prop) (v : ∀ j, J → V j) (s : ∀ j, V j)
    (M : ∀ j, Machine J (Q j)) (out : ∀ j, Q j → K)
    (dom : Bits J → Prop) (sat : Bits J → Y → Prop)
    (F : A → K → Finset Y) (b : ℕ) : Prop where
  fast : ∀ u, dom u → (∃ y, sat u y) → ∃ j, cell (v j) (s j) u ∧
    ∃ l z, Halt (M j) u (M j).start l z ∧ (reused l).card ≤ b
  sound : ∀ j u, dom u → (∃ y, sat u y) → cell (v j) (s j) u →
    ∀ l z, Halt (M j) u (M j).start l z → Returns P (sat u) (F j (out j z))

variable {E : Type} [Fintype E] {T : I → Finset E}
variable {a : Setting E r} {W : Word E r → Finset Y} {z : Y}

/-- Each independent input has just z. Each enabled label admits a
whole block of observations for each of its singleton hits. -/
structure Rich (G : I → I → Prop) (T : I → Finset E) (W : Word E r → Finset Y)
    (a : Setting E r) (z : Y) (R : Bits I → Y → Prop) : Prop where
  always : ∀ x, R x z
  unique : ∀ x, Legal G x → Alone (R x) z
  hit : ∀ x e, Enabled T x e → ∀ y, Single a y e → ∀ w ∈ W y, R x w

def Expandable (G : I → I → Prop) (T : I → Finset E) (W : Word E r → Finset Y)
    (dom : Bits J → Prop) (sat : Bits J → Y → Prop) :=
  ∀ a : Setting E r, ∀ z ∈ W (center a), ∃ p : Wiring I J, p.Separate univ ∧
    (∀ x, dom (p.bit x)) ∧ Rich G T W a z (sat ∘ p.bit)

def heavy (P : Finset Y → Prop) (W : Word E r → Finset Y) (U : Finset Y) :=
  univ.filter fun y => ¬ P (W y ∩ U)

variable {R : Bits I → Y → Prop} {U : Finset Y}

omit [Fintype E] [Fintype I] in
theorem Rich.forces (hr : Rich G T W a z R) {x : Bits I} (hx : Legal G x)
    (ho : Returns P (R x) U) : z ∈ U := by
  obtain ⟨y,hy,he⟩ := ho.1
  rwa [← (hr.unique x hx y).mp he]

omit [Fintype I] in
theorem Rich.confined (hr : Rich G T W a z R) (hp : Antitone P) {x : Bits I}
    {e : E} (he : Enabled T x e) (ho : Returns P (R x) U)
    (hd : center a ∈ heavy P W U) : e ∈ missing (heavy P W U) a := by
  refine mem_missing.mpr ⟨hd,?_⟩
  rintro ⟨y,hy,hs⟩
  apply (mem_filter.mp hy).2
  refine hp ?_ ho.2
  intro w hw
  obtain ⟨hw,hu⟩ := mem_inter.mp hw
  exact mem_filter.mpr ⟨hu,hr.hit x e he y hs w hw⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
