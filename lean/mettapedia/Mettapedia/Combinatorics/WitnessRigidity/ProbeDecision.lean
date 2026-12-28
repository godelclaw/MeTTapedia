import Mettapedia.Combinatorics.WitnessRigidity.ProbeRestore

/-!
# Decoding a relation through a restricted input representation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
open Finset CrossRead SkipProgram
open scoped Classical

noncomputable section

variable {I J Q A : Type*} {M : Machine J Q} {x : Bits J} {s z : Q} {l : List J}

def relabel (M : Machine J Q) (yes : Q → Prop) : Machine J Q :=
  { M with final := yes }

theorem Halt.relabel_iff {yes : Q → Prop} :
    Halt (relabel M yes) x s l z ↔ Halt M x s l z := by
  constructor
  · intro h
    induction h with
    | stop e => exact .stop e
    | ask e _ ih => exact .ask e ih
  · intro h
    induction h with
    | stop e => exact .stop e
    | ask e _ ih => exact .ask e ih

/-- A terminal produces one allowed answer. The decision label is ignored. -/
def Selects (M : Machine J Q) (out : Q → A) (x : Bits J) (ok : A → Prop) (r : ℕ) :=
  ∃ l z, Halt M x M.start l z ∧ ok (out z) ∧ Wiring.repeats l ≤ r

theorem selects_iff (out : Q → A) (ok : A → Prop) (r : ℕ) :
    Selects M out x ok r ↔
      ∃ t, M.query (run M x M.start t) = none ∧ ok (out (run M x M.start t)) ∧
        t ≤ (SkipProgram.read M x M.start t).card + r := by
  constructor
  · rintro ⟨l,z,h,hz,hr⟩
    obtain ⟨he,hd⟩ := h.runs
    refine ⟨l.length,?_⟩
    rw [he,hd]
    unfold Wiring.repeats at hr
    exact ⟨h.terminal,hz,by omega⟩
  · rintro ⟨t,he,hz,ht⟩
    obtain ⟨l,h,hr,hp⟩ := reached he
    refine ⟨l,_,h,hz,?_⟩
    rw [hr] at ht
    have := probes_le M x M.start t
    unfold Wiring.repeats
    omega

/-- A decoder must account for *every* valid answer to each encoded instance. -/
def Decodes (ok : Bits I → A → Prop) (yes : A → Prop) (P : Bits I → Prop) :=
  ∀ x a, ok x a → (yes a ↔ P x)

/-- A decoder exists precisely when no answer is shared across the cut. -/
theorem decodes_iff (ok : Bits I → A → Prop) (P : Bits I → Prop) :
    (∃ yes, Decodes ok yes P) ↔
      ∀ x y a, ok x a → ok y a → P x → P y := by
  constructor
  · rintro ⟨yes,h⟩ x y a hx hy hp
    exact (h y a hy).mp ((h x a hx).mpr hp)
  · intro h
    refine ⟨fun a => ∃ x, ok x a ∧ P x,?_⟩
    intro x a hx
    exact ⟨fun ⟨y,hy,hp⟩ => h y x a hy hx hp,fun hp => ⟨x,hx,hp⟩⟩

/-- Partial correctness under a promise. Only positive inputs must terminate. -/
def Decides (M : Machine I Q) (P : Bits I → Prop) (r : ℕ) :=
  (∀ x t, accept M (run M x M.start t) → P x) ∧
  ∀ x, P x → Within M x M.start r

variable [Fintype Q] {out : Q → A} {ok : Bits I → A → Prop}
variable {p : Wiring I J} {P : Bits I → Prop} {yes : A → Prop} {r : ℕ}

theorem Wiring.decision
    (hd : Decodes ok yes P)
    (hs : ∀ x l z, Halt M (p.bit x) M.start l z → ok x (out z))
    (ht : ∀ x, P x → ∃ l z, Halt M (p.bit x) M.start l z ∧ repeats (p.trace l) ≤ r) :
    Decides (p.pull (relabel M (yes ∘ out))) P r := by
  constructor
  · intro x t ha
    have hw : Within (p.pull (relabel M (yes ∘ out))) x M.start t :=
      ⟨t,ha,Nat.le_add_left _ _⟩
    obtain ⟨l,z,h,hz,_⟩ := cost_iff.mp hw
    exact (hd x _ (hs x l z (Halt.relabel_iff.mp h))).mp hz
  · intro x hx
    obtain ⟨l,z,h,hr⟩ := ht x hx
    apply cost_iff.mpr
    exact ⟨l,z,Halt.relabel_iff.mpr h,(hd x _ (hs x l z h)).mpr hx,
      by rw [← p.conservation]; exact Nat.add_le_add_right hr _⟩

theorem Wiring.selector [Fintype J] {b : ℕ}
    (hd : Decodes ok yes P) (hs : ∀ x, Selects M out (p.bit x) (ok x) b)
    (hr : b + p.duplicates univ ≤ r) :
    Decides (p.pull (relabel M (yes ∘ out))) P r := by
  apply decision hd
  · intro x l z h
    obtain ⟨l',z',h',hz',_⟩ := hs x
    obtain ⟨_,rfl⟩ := h.unique h'
    exact hz'
  · intro x _
    obtain ⟨l,z,h,_,hb⟩ := hs x
    exact ⟨l,z,h,((p.overhead (subset_univ _)).trans (Nat.add_le_add_right hb _)).trans hr⟩


end

end Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection
