import MettapediaFourColor.BoundaryTriangleRepair

/-!
# Contraction repair descends through a boundary triangle

The contraction is a relation on actual edges. A complete assignment has
equal endpoint colours exactly on those selected edges and unequal colours
on every other edge. Subdividing a boundary triangle extends the same
assignment, keeping every selected old edge and marking no new edge.

If the larger disk repairs these assignments, the smaller disk does too.
The proof uses one common exterior relation and its split chromogram.
It does not assert arbitrary degree monotonicity: merging exterior
attachments is a different graph operation.
-/

namespace FourColor.BoundaryTriangleContractRepair

open Color KempeBoundarySplit
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision

variable {V : Type*}

/-- All contracted and uncontracted edges use one complete vertex field. -/
def Assignment (G : SimpleGraph V) (marked : V → V → Prop) :=
  {k : V → Color // ∀ x y, G.Adj x y → (k x = k y ↔ marked x y)}

def ContractTrace (G : SimpleGraph V) (marked : V → V → Prop)
    (ports : List V) (et : List Color) : Prop :=
  ∃ k : Assignment G marked, et = trace (ports.map k.val)

def RepairsContract (G : SimpleGraph V) (marked : V → V → Prop)
    (ports : List V) : Prop :=
  ∀ et, ContractTrace G marked ports et → KempeCoclosure (GraphTrace G ports) et

/-- Every new spoke remains uncontracted. -/
def lifted (marked : V → V → Prop) : Option V → Option V → Prop
  | some x, some y => marked x y
  | _, _ => False

instance (marked : V → V → Prop) [DecidableRel marked] : DecidableRel (lifted marked) :=
  fun x y => by cases x <;> cases y <;> dsimp [lifted] <;> infer_instance

private def fourth (a b c : Color) : Color :=
  if a ≠ c0 ∧ b ≠ c0 ∧ c ≠ c0 then c0
  else if a ≠ c1 ∧ b ≠ c1 ∧ c ≠ c1 then c1
  else if a ≠ c2 ∧ b ≠ c2 ∧ c ≠ c2 then c2
  else c3

private theorem fourth_ne : ∀ a b c : Color,
    fourth a b c ≠ a ∧ fourth a b c ≠ b ∧ fourth a b c ≠ c := by
  decide +kernel

/-- The chosen fourth colour changes no retained vertex or contract. -/
def extend (G : SimpleGraph V) (marked : V → V → Prop) (a b c : V)
    (k : Assignment G marked) :
    Assignment (subdivide G a b c) (lifted marked) :=
  ⟨fun v => v.elim (fourth (k.val a) (k.val b) (k.val c)) k.val, by
    rintro (_ | x) (_ | y) h
    · exact False.elim h
    · rcases h with rfl | rfl | rfl
      · exact iff_false_intro (fourth_ne _ _ _).1
      · exact iff_false_intro (fourth_ne _ _ _).2.1
      · exact iff_false_intro (fourth_ne _ _ _).2.2
    · rcases h with rfl | rfl | rfl
      · exact iff_false_intro (fourth_ne _ _ _).1.symm
      · exact iff_false_intro (fourth_ne _ _ _).2.1.symm
      · exact iff_false_intro (fourth_ne _ _ _).2.2.symm
    · exact k.property x y h.1⟩

private theorem trace_path (a b : Color) (tail : List Color) :
    trace (a :: b :: tail) = (a+b) :: pairmap (·+·) b (tail ++ [a]) := by
  simp only [trace_cons, List.cons_append, pairmap_cons]

private theorem trace_long (a fresh b : Color) (tail : List Color) :
    trace (a :: fresh :: b :: tail) =
      (a+fresh) :: (fresh+b) :: pairmap (·+·) b (tail ++ [a]) := by
  simp only [trace_cons, List.cons_append, pairmap_cons]

private theorem edge_colours : ∀ a b fresh : Color,
    a ≠ b → fresh ≠ a → fresh ≠ b →
    a+fresh ≠ 0 ∧ fresh+b ≠ 0 ∧ a+fresh ≠ fresh+b ∧
      (a+fresh)+(fresh+b)=a+b := by decide +kernel

/-- The two split colours and all old contraction choices have one witness. -/
theorem source_lift (G : SimpleGraph V) (marked : V → V → Prop)
    (a b c : V) (tail : List V) (ab : G.Adj a b) (off : ¬ marked a b)
    (k : Assignment G marked) :
    ∃ x y t, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      trace ((a :: b :: tail).map k.val) = (x+y) :: t ∧
      ContractTrace (subdivide G a b c) (lifted marked)
        (BoundaryTriangleRepair.ports a b tail) (x :: y :: t) := by
  let fresh := fourth (k.val a) (k.val b) (k.val c)
  have ab_ne : k.val a ≠ k.val b := fun h => off ((k.property a b ab).mp h)
  obtain ⟨hx,hy,hxy,hsum⟩ := edge_colours (k.val a) (k.val b) fresh ab_ne
    (fourth_ne _ _ _).1 (fourth_ne _ _ _).2.1
  let rest := pairmap (·+·) (k.val b) ((tail.map k.val) ++ [k.val a])
  refine ⟨k.val a+fresh,fresh+k.val b,rest,hx,hy,hxy,?_,extend G marked a b c k,?_⟩
  · simp only [List.map_cons, trace_path, hsum, rest]
  · simp only [BoundaryTriangleRepair.ports, List.map_cons, List.map_map, trace_long]
    rfl

/-- One large contraction-repair law is shared by every boundary-triangle
descent for which the removed boundary edge is uncontracted. -/
theorem descent (G : SimpleGraph V) (marked : V → V → Prop)
    (a b c : V) (tail : List V) (ab : G.Adj a b) (off : ¬ marked a b)
    (repair : RepairsContract (subdivide G a b c) (lifted marked)
      (BoundaryTriangleRepair.ports a b tail)) :
    RepairsContract G marked (a :: b :: tail) := by
  rintro _ ⟨k,rfl⟩
  obtain ⟨x,y,t,hx,hy,hxy,word,source⟩ := source_lift G marked a b c tail ab off k
  rw [word]
  exact coclosure_collapse (BoundaryTriangleRepair.reconstruct G a b c tail)
    x y t hx hy hxy (repair _ source)

/-- Cyclic alignment transports both the reducer's complete assignment
and the repaired graph field through the same exterior. -/
theorem transport {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (markedG : V → V → Prop) (markedH : W → W → Prop)
    (marks : ∀ x y, markedG x y ↔ markedH (e x) (e y))
    (ports : List V) (target : List W) (shift : ℕ)
    (alignment : (ports.map e).rotate shift = target)
    (base : RepairsContract H markedH target) : RepairsContract G markedG ports := by
  rintro et ⟨k,hk⟩
  let pushed : Assignment H markedH := ⟨fun w => k.val (e.symm w), by
    intro x y edge
    have h := k.property _ _ (e.symm.map_rel_iff.mpr edge)
    exact h.trans (by simpa only [e.apply_symm_apply] using marks (e.symm x) (e.symm y))⟩
  have source : ContractTrace H markedH (ports.map e) et := by
    refine ⟨pushed, ?_⟩
    simpa only [pushed, List.map_map, Function.comp_def, e.symm_apply_apply] using hk
  have repaired : KempeCoclosure (GraphTrace H (ports.map e)) et := by
    apply graph_rotate_back shift
    rw [alignment]
    apply base
    obtain ⟨p,hp⟩ := source
    refine ⟨p,?_⟩
    rw [← alignment, List.map_rotate, trace_rotate, ← hp]
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repaired outside closed start
  exact ⟨es,(BoundaryRepairTransport.trace_iff e ports es).mpr hs,ho⟩

/-- A repair on a rotated ring gives the repair on the original ring. -/
theorem rotate_back (G : SimpleGraph V) (marked : V → V → Prop)
    (ports : List V) (shift : ℕ)
    (base : RepairsContract G marked (ports.rotate shift)) :
    RepairsContract G marked ports := by
  rintro et ⟨k,hk⟩
  apply graph_rotate_back shift
  apply base
  refine ⟨k,?_⟩
  rw [List.map_rotate, trace_rotate, ← hk]

end FourColor.BoundaryTriangleContractRepair
