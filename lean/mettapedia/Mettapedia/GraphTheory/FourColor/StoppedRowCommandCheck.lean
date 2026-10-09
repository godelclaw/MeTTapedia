import Mettapedia.GraphTheory.FourColor.RotationPatchCommands
import Mettapedia.GraphTheory.FourColor.CubicRotationByteCertificate

/-!
# Compact replay of actual stopped-row inputs

The checks use the literal three cyclic slots at each retained vertex.
An incidence correspondence pulls an actual smaller-map colouring back to
the original retained side. Every repair stage then uses one shared field
on original edges. These checks verify supplied finite histories; existence
of useful histories for a geometric family remains a separate theorem.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedRowCommandCheck

open CubicRotationByteCertificate RotationPatchCommands RotationPatchKempe
open GoertzelV24FiniteTransitionWeakSelfLoop
open GoertzelV24HexagonPairingTargetAwareBoundary

def colour (word : ByteArray) (i : Nat) : Color :=
  match (word.get! i).toNat with
  | 1 => red
  | 2 => blue
  | 3 => purple
  | _ => 0

def field {m : Nat} (word : ByteArray) : Fin m → Color := fun e => colour word e.val

def retained {n : Nat} (word : ByteArray) (v : Fin n) : Prop :=
  (word.get! v.val).toNat = 1

instance {n : Nat} (word : ByteArray) : DecidablePred (@retained n word) :=
  fun v => inferInstanceAs (Decidable ((word.get! v.val).toNat = 1))

def selected {n : Nat} (word : ByteArray) (v : Fin n) : Bool :=
  (word.get! v.val).toNat == 1

variable {n m : Nat} [NeZero n] [NeZero m]

/-- A linear collection of three-slot checks avoids a global dart-pair scan. -/
def StarProper (c : Code n m) (keep : Fin n → Prop) (f : Fin m → Color) : Prop :=
  ∀ v, keep v → (∀ i, f (c.edge (v, i)) ≠ 0) ∧
    ∀ i j, i ≠ j → f (c.edge (v, i)) ≠ f (c.edge (v, j))

instance (c : Code n m) (keep : Fin n → Prop) [DecidablePred keep]
    (f : Fin m → Color) : Decidable (StarProper c keep f) := by
  unfold StarProper
  infer_instance

theorem starProper_local (c : Code n m) (hc : c.Valid)
    (keep : Fin n → Prop) (f : Fin m → Color) (h : StarProper c keep f) :
    LocalProper (c.rotation hc) keep f := by
  constructor
  · rintro ⟨v, i⟩ hv
    exact (h v hv).1 i
  · rintro ⟨v, i⟩ ⟨w, j⟩ hv he hn
    change v = w at he
    subst w
    exact (h v hv).2 i j (fun hij => hn (Prod.ext rfl hij))

instance (c : Code n m) (hc : c.Valid)
    (keep : Fin n → Prop) [DecidablePred keep]
    (before after : Fin m → Color) (pair : TaitColorPair) (flags : Fin n → Bool) :
    Decidable (Admitted (c.rotation hc) keep before after pair flags) := by
  unfold Admitted
  infer_instance

/-- A supplied stage is an actual switch of one saturated region on the
retained tangle. The witness includes the same intermediate edge fields. -/
def PhysicalStage (c : Code n m) (hc : c.Valid) (keep : Fin n → Prop)
    (before after : Fin m → Color) (pair : TaitColorPair) : Prop :=
  ∃ h : Region (c.rotation hc) keep before pair (changed before after),
    colouring (c.rotation hc) keep after =
      GoertzelV24PortTangleCommonKempeWeb.switchRegion (tangle (c.rotation hc) keep)
        (colouring (c.rotation hc) keep before) pair
        (fun d => changed before after ((c.rotation hc).edgeOf
          (underlying (c.rotation hc) keep d)))
        (region_common_web (c.rotation hc) keep before pair _ h)

theorem stage_physical (c : Code n m) (hc : c.Valid) (keep : Fin n → Prop)
    (before after : Fin m → Color) (pair : TaitColorPair) (flags : Fin n → Bool)
    (h : Admitted (c.rotation hc) keep before after pair flags) :
    PhysicalStage c hc keep before after pair :=
  ⟨admitted_region (c.rotation hc) keep before after pair flags h,
   admitted_physical (c.rotation hc) keep before after pair flags h⟩

/-- Only the original incidences observed at retained vertices are pulled back.
Values at omitted-only edges do not enter the retained tangle. -/
def pullback {m' : Nat} [NeZero m'] (edges : Table) (f : Fin m' → Color) :
    Fin m → Color := fun e => f (Fin.ofNat m' (edges.read e.val))

/-- Every retained cyclic slot names the same smaller-map edge as the edge
pullback. In particular both ends of an unchanged source edge share a value. -/
def IncidencePullback {n' m' : Nat} [NeZero n'] [NeZero m']
    (c : Code n m) (small : Code n' m') (keep : Fin n → Prop)
    (vertices edges : Table) : Prop :=
  ∀ v, keep v → ∀ i : Fin 3,
    Fin.ofNat m' (edges.read (c.edge (v, i)).val) =
      small.edge (Fin.ofNat n' (vertices.read v.val), i)

instance {n' m' : Nat} [NeZero n'] [NeZero m']
    (c : Code n m) (small : Code n' m')
    (keep : Fin n → Prop) [DecidablePred keep] (vertices edges : Table) :
    Decidable (IncidencePullback c small keep vertices edges) := by
  unfold IncidencePullback
  infer_instance

/-- An actual smaller-map colouring supplies proper retained source stars. -/
theorem pullback_proper {n' m' : Nat} [NeZero n'] [NeZero m']
    (c : Code n m) (hc : c.Valid) (small : Code n' m')
    (keep : Fin n → Prop) (vertices edges : Table) (f : Fin m' → Color)
    (incidence : IncidencePullback c small keep vertices edges)
    (proper : StarProper small (fun _ => True) f) :
    LocalProper (c.rotation hc) keep (pullback edges f) := by
  apply starProper_local c hc keep
  intro v hv
  constructor
  · intro i
    change f (Fin.ofNat m' (edges.read (c.edge (v, i)).val)) ≠ 0
    rw [incidence v hv i]
    exact (proper _ trivial).1 i
  · intro i j hij
    change f (Fin.ofNat m' (edges.read (c.edge (v, i)).val)) ≠
      f (Fin.ofNat m' (edges.read (c.edge (v, j)).val))
    rw [incidence v hv i, incidence v hv j]
    exact (proper _ trivial).2 i j hij

/-- Reconstruction fills only the omitted part and retains the last shared
field at every original incidence in the exterior. -/
def Retains (c : Code n m) (keep : Fin n → Prop)
    (before after : Fin m → Color) : Prop :=
  ∀ v, keep v → ∀ i : Fin 3, after (c.edge (v, i)) = before (c.edge (v, i))

instance (c : Code n m) (keep : Fin n → Prop) [DecidablePred keep]
    (before after : Fin m → Color) : Decidable (Retains c keep before after) := by
  unfold Retains
  infer_instance

theorem retains_dart (c : Code n m) (hc : c.Valid) (keep : Fin n → Prop)
    (before after : Fin m → Color) (h : Retains c keep before after)
    (d : Position n) (hd : keep ((c.rotation hc).vertOf d)) :
    after ((c.rotation hc).edgeOf d) = before ((c.rotation hc).edgeOf d) :=
  h d.1 hd d.2

/-- The literal one-port shift pairs left position `i` with right position
`i+1`, retaining the original alternating order of all exposed incidences. -/
def onePortPartner (k : Nat) [NeZero (2 * k)] (j : Fin (2 * k)) : Fin (2 * k) :=
  Fin.ofNat (2 * k) (if j.val % 2 = 0 then 2 * ((j.val / 2 + 1) % k) + 1
    else 2 * ((j.val / 2 + k - 1) % k))

def vertex {s t : Nat} [NeZero t] (table : Table) (v : Fin s) : Fin t :=
  Fin.ofNat t (table.read v.val)

/-- The deleted vertices are exactly the supplied simple ring. At every
deleted vertex its two ring neighbours and its retained port exhaust the
three source incidences. -/
def RingCut (c : Code n m) (keep : Fin n → Prop)
    (k : Nat) [NeZero (2 * k)] (chart row ports : Table) : Prop :=
  (∀ v, ¬ keep v → v = vertex row (Fin.ofNat (2 * k) (chart.read v.val))) ∧
  ∀ j : Fin (2 * k),
    ¬ keep (vertex row j) ∧
    Fin.ofNat (2 * k) (chart.read (vertex row j : Fin n).val) = j ∧
    keep (position n (ports.read j.val)).1 ∧
    (c.mate (position n (ports.read j.val))).1 = vertex row j ∧
    ∀ i : Fin 3,
      (c.mate (vertex row j, i)).1 = vertex row (j + 1) ∨
      (c.mate (vertex row j, i)).1 = vertex row (j - 1) ∨
      (vertex row j, i) = c.mate (position n (ports.read j.val))

instance (c : Code n m) (keep : Fin n → Prop) [DecidablePred keep]
    (k : Nat) [NeZero (2 * k)] (chart row ports : Table) :
    Decidable (RingCut c keep k chart row ports) := by
  unfold RingCut
  infer_instance

/-- All retained slots survive in place. Intact source edges keep their
opposite slot; exposed slots receive exactly the declared one-port partner.
The inverse chart also certifies that no retained vertex is lost or added. -/
def LiteralDeletion {n' m' : Nat} [NeZero n'] [NeZero m']
    (c : Code n m) (small : Code n' m') (keep : Fin n → Prop) [DecidablePred keep]
    (k : Nat) [NeZero (2 * k)] (chart embedding row ports : Table) : Prop :=
  n = n' + 2 * k ∧ RingCut c keep k chart row ports ∧
  (∀ v : Fin n', keep (vertex embedding v) ∧
    vertex chart (vertex embedding v : Fin n) = v) ∧
  (∀ v : Fin n, keep v → vertex embedding (vertex chart v : Fin n') = v) ∧
  ∀ d : Position n, keep d.1 →
    if keep (c.mate d).1 then
      small.mate (vertex chart d.1, d.2) =
        (vertex chart (c.mate d).1, (c.mate d).2)
    else
      d = position n (ports.read (Fin.ofNat (2 * k)
        (chart.read (c.mate d).1.val)).val) ∧
      small.mate (vertex chart d.1, d.2) =
        (vertex chart (position n (ports.read (onePortPartner k
          (Fin.ofNat (2 * k) (chart.read (c.mate d).1.val))).val)).1,
         (position n (ports.read (onePortPartner k
          (Fin.ofNat (2 * k) (chart.read (c.mate d).1.val))).val)).2)

instance {n' m' : Nat} [NeZero n'] [NeZero m']
    (c : Code n m) (small : Code n' m') (keep : Fin n → Prop) [DecidablePred keep]
    (k : Nat) [NeZero (2 * k)] (chart embedding row ports : Table) :
    Decidable (LiteralDeletion c small keep k chart embedding row ports) := by
  unfold LiteralDeletion
  infer_instance

omit [NeZero m] in
/-- The literal deleted ring provides a strict decrease independently of
any repair choices or any colouring of the source. -/
theorem literal_deletion_strict {n' m' : Nat} [NeZero n'] [NeZero m']
    (c : Code n m) (small : Code n' m') (keep : Fin n → Prop) [DecidablePred keep]
    (k : Nat) [NeZero (2 * k)] (chart embedding row ports : Table)
    (h : LiteralDeletion c small keep k chart embedding row ports) :
    Fintype.card (Fin n') < Fintype.card (Fin n) := by
  simp only [Fintype.card_fin]
  have hp := NeZero.pos (2 * k)
  have hn := h.1
  omega

omit [NeZero m] in
theorem embedding_injective {n' m' : Nat} [NeZero n'] [NeZero m']
    (c : Code n m) (small : Code n' m') (keep : Fin n → Prop) [DecidablePred keep]
    (k : Nat) [NeZero (2 * k)] (chart embedding row ports : Table)
    (h : LiteralDeletion c small keep k chart embedding row ports) :
    Function.Injective (@vertex n' n _ embedding) := by
  intro v w hvw
  exact (h.2.2.1 v).2.symm.trans ((congrArg (vertex chart) hvw).trans
    (h.2.2.1 w).2)

omit [NeZero m] in
/-- Every intact original opposite incidence is preserved, including any
chord joining retained vertices. -/
theorem intact_mate_preserved {n' m' : Nat} [NeZero n'] [NeZero m']
    (c : Code n m) (small : Code n' m') (keep : Fin n → Prop) [DecidablePred keep]
    (k : Nat) [NeZero (2 * k)] (chart embedding row ports : Table)
    (h : LiteralDeletion c small keep k chart embedding row ports)
    (d : Position n) (hd : keep d.1) (ha : keep (c.mate d).1) :
    small.mate (vertex chart d.1, d.2) =
      (vertex chart (c.mate d).1, (c.mate d).2) := by
  simpa only [ha, ite_true] using h.2.2.2.2 d hd

end Mettapedia.GraphTheory.FourColor.StoppedRowCommandCheck
