import MettapediaFourColor.BoundaryTriangleContractRepair

/-!
# Reflection of complete Kempe boundary relations

A noncrossing matching is parsed as a forest of signed nested chords and
unmatched ports. Reflection reverses that forest and each chord, retaining
its endpoint parity. This keeps the entire matching language, including all
simultaneous responses. No bound on nesting depth or ring length is used.
-/

namespace FourColor.KempeBoundaryReflection

open Color KempeBoundarySplit

private def pop (b : Bool) : GramSymbol := if b then .pop1 else .pop0

private inductive Diagram
  | empty
  | skip
  | pair (bit : Bool) (inside : Diagram)
  | cat (left right : Diagram)

private def Diagram.word : Diagram → Chromogram
  | .empty => []
  | .skip => [.skip]
  | .pair b t => .push :: t.word ++ [pop b]
  | .cat t u => t.word ++ u.word

private def Pair (b : Bool) (e f : Color) : Prop :=
  e.hi = true ∧ f.hi = true ∧ if b then e ≠ f else e = f

private theorem pair_symm (b : Bool) (e f : Color) : Pair b e f ↔ Pair b f e := by
  unfold Pair
  cases b <;> cases e <;> cases f <;> decide

private inductive Matches : Diagram → List Color → Prop
  | empty : Matches .empty []
  | skip : Matches .skip [c1]
  | pair {b t e f xs} : Pair b e f → Matches t xs →
      Matches (.pair b t) (e :: xs ++ [f])
  | cat {t u xs ys} : Matches t xs → Matches u ys → Matches (.cat t u) (xs ++ ys)

private inductive Runs : List Bool → List Color → Chromogram → List Bool → Prop
  | empty (bs) : Runs bs [] [] bs
  | step {bs next out e s es w} : matchStep e s bs = some next →
      Runs next es w out → Runs bs (e :: es) (s :: w) out

private theorem runs_nil {bs et out} (h : Runs bs et [] out) : et = [] ∧ out = bs := by
  cases h
  exact ⟨rfl,rfl⟩

private theorem runs_cons {bs out e s es w} :
    Runs bs (e :: es) (s :: w) out ↔
      ∃ next, matchStep e s bs = some next ∧ Runs next es w out := by
  constructor
  · intro h; cases h with | step hs ht => exact ⟨_,hs,ht⟩
  · rintro ⟨_,hs,ht⟩; exact .step hs ht

private theorem runs_append {bs mid out xs ys u v}
    (left : Runs bs xs u mid) (right : Runs mid ys v out) :
    Runs bs (xs ++ ys) (u ++ v) out := by
  induction left with
  | empty => exact right
  | step hs _ ih => exact .step hs (ih right)

private theorem runs_split (u : Chromogram) {bs out et v}
    (h : Runs bs et (u ++ v) out) :
    ∃ xs ys mid, et = xs ++ ys ∧ Runs bs xs u mid ∧ Runs mid ys v out := by
  induction u generalizing bs et with
  | nil => exact ⟨[],et,bs,rfl,.empty _,h⟩
  | cons s u ih =>
    cases et with
    | nil => cases h
    | cons e et =>
      obtain ⟨next,hs,ht⟩ := runs_cons.mp h
      obtain ⟨xs,ys,mid,rfl,hx,hy⟩ := ih ht
      exact ⟨e :: xs,ys,mid,rfl,.step hs hx,hy⟩

private theorem runs_single {bs et s out} (h : Runs bs et [s] out) :
    ∃ e, et = [e] ∧ matchStep e s bs = some out := by
  cases et with
  | nil => cases h
  | cons e et =>
    obtain ⟨next,hs,ht⟩ := runs_cons.mp h
    obtain ⟨rfl,rfl⟩ := runs_nil ht
    exact ⟨e,rfl,hs⟩

private theorem pair_steps (bs out : List Bool) (b : Bool) (e f : Color) :
    (∃ mid, matchStep e .push bs = some mid ∧
      matchStep f (pop b) mid = some out) ↔ out = bs ∧ Pair b e f := by
  cases b <;> cases e <;> cases f <;> simp [pop, matchStep, Pair, eq_comm]

private theorem runs_word (t : Diagram) (bs out : List Bool) (et : List Color) :
    Runs bs et t.word out ↔ out = bs ∧ Matches t et := by
  induction t generalizing bs out et with
  | empty =>
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := runs_nil h
      exact ⟨rfl,.empty⟩
    · rintro ⟨rfl,h⟩; cases h; exact .empty _
  | skip =>
    constructor
    · intro h
      obtain ⟨e,rfl,hs⟩ := runs_single h
      cases e <;> simp only [matchStep, Option.some.injEq, reduceCtorEq] at hs
      subst out
      exact ⟨rfl,.skip⟩
    · rintro ⟨rfl,h⟩; cases h
      exact .step rfl (.empty _)
  | cat t u iht ihu =>
    constructor
    · intro h
      obtain ⟨xs,ys,mid,rfl,hx,hy⟩ := runs_split t.word h
      obtain ⟨rfl,ht⟩ := (iht _ _ _).mp hx
      obtain ⟨rfl,hu⟩ := (ihu _ _ _).mp hy
      exact ⟨rfl,.cat ht hu⟩
    · rintro ⟨rfl,h⟩
      cases h with
      | cat ht hu =>
        exact runs_append ((iht _ _ _).mpr ⟨rfl,ht⟩) ((ihu _ _ _).mpr ⟨rfl,hu⟩)
  | pair b t ih =>
    constructor
    · intro h
      cases et with
      | nil => cases h
      | cons e et =>
        obtain ⟨mid,hpush,ht⟩ := runs_cons.mp h
        obtain ⟨xs,ys,next,rfl,hx,hy⟩ := runs_split t.word ht
        obtain ⟨rfl,hinside⟩ := (ih _ _ _).mp hx
        obtain ⟨f,rfl,hpop⟩ := runs_single hy
        obtain ⟨rfl,hpair⟩ := (pair_steps bs out b e f).mp ⟨_,hpush,hpop⟩
        exact ⟨rfl,.pair hpair hinside⟩
    · rintro ⟨rfl,h⟩
      cases h with
      | pair hp hi =>
        obtain ⟨mid,hpush,hpop⟩ := (pair_steps _ _ b _ _).mpr ⟨rfl,hp⟩
        exact .step hpush (runs_append ((ih _ _ _).mpr ⟨rfl,hi⟩)
          (.step hpop (.empty _)))

private theorem matchg_runs (w : Chromogram) (bs : List Bool) (et : List Color) :
    matchg bs et w ↔ Runs bs et w [] := by
  induction w generalizing bs et with
  | nil =>
    cases et with
    | nil =>
      constructor
      · intro h
        have hb : bs = [] := by simpa [matchg] using h
        subst hb; exact .empty _
      · intro h; obtain ⟨_,rfl⟩ := runs_nil h; rfl
    | cons e et => constructor <;> intro h <;> cases h
  | cons s w ih =>
    cases et with
    | nil => constructor <;> intro h <;> cases h
    | cons e et =>
      rw [runs_cons, matchg_cons]
      cases hs : matchStep e s bs with
      | none => simp
      | some next => simpa only [Option.elim, Option.some.injEq,
          exists_eq_left', true_and] using ih next et

private def depthOk : ℕ → Chromogram → Bool
  | d, [] => d == 0
  | d, .skip :: w => depthOk d w
  | d, .push :: w => depthOk (d + 1) w
  | 0, .pop0 :: _ => false
  | 0, .pop1 :: _ => false
  | d+1, .pop0 :: w => depthOk d w
  | d+1, .pop1 :: w => depthOk d w

private theorem depth_step {bs next : List Bool} {e s}
    (h : matchStep e s bs = some next) (w : Chromogram) :
    depthOk bs.length (s :: w) = depthOk next.length w := by
  cases e <;> cases s <;> rcases bs with _ | ⟨b,bs⟩ <;> (try cases b) <;>
    simp [matchStep] at h <;> subst next <;> rfl

private theorem runs_depth {bs et w out} (h : Runs bs et w out) :
    depthOk bs.length w = out.isEmpty := by
  induction h with
  | empty bs => cases bs <;> rfl
  | step hs _ ih => rw [depth_step hs,ih]

private theorem split_top (w : Chromogram) (d : ℕ) (h : depthOk (d + 1) w) :
    ∃ t : Diagram, ∃ b rest, w = t.word ++ pop b :: rest ∧ depthOk d rest := by
  cases w with
  | nil => simp [depthOk] at h
  | cons s w =>
    cases s with
    | skip =>
      obtain ⟨t,b,rest,hw,hr⟩ := split_top w d h
      exact ⟨.cat .skip t,b,rest,by simp [Diagram.word,hw],hr⟩
    | push =>
      obtain ⟨inside,b,rest,hw,hr⟩ := split_top w (d + 1) h
      obtain ⟨after,q,tail,hw',ht⟩ := split_top rest d hr
      refine ⟨.cat (.pair b inside) after,q,tail,?_,ht⟩
      simp [Diagram.word,hw,hw',List.append_assoc]
    | pop0 => exact ⟨.empty,false,w,rfl,h⟩
    | pop1 => exact ⟨.empty,true,w,rfl,h⟩
termination_by w.length
decreasing_by all_goals (simp_all [List.length_append] <;> omega)

private theorem parse (w : Chromogram) (h : depthOk 0 w) :
    ∃ t : Diagram, t.word = w := by
  cases w with
  | nil => exact ⟨.empty,rfl⟩
  | cons s w =>
    cases s with
    | skip =>
      obtain ⟨t,ht⟩ := parse w h
      exact ⟨.cat .skip t,by simp [Diagram.word,ht]⟩
    | push =>
      obtain ⟨inside,b,rest,hw,hr⟩ := split_top w 0 h
      obtain ⟨after,ha⟩ := parse rest hr
      exact ⟨.cat (.pair b inside) after,by simp [Diagram.word,hw,ha]⟩
    | pop0 => simp [depthOk] at h
    | pop1 => simp [depthOk] at h
termination_by w.length
decreasing_by all_goals (simp_all [List.length_append] <;> omega)

private def Diagram.mirror : Diagram → Diagram
  | .empty => .empty
  | .skip => .skip
  | .pair b t => .pair b t.mirror
  | .cat t u => .cat u.mirror t.mirror

private theorem mirror_mirror (t : Diagram) : t.mirror.mirror = t := by
  induction t <;> simp_all [Diagram.mirror]

private theorem matches_mirror {t et} (h : Matches t et) :
    Matches t.mirror et.reverse := by
  induction h with
  | empty => exact .empty
  | skip => exact .skip
  | pair hp _ ih =>
    simpa only [Diagram.mirror, List.reverse_cons, List.reverse_append,
      List.reverse_nil, List.nil_append, List.singleton_append, List.cons_append] using
      Matches.pair ((pair_symm _ _ _).mp hp) ih
  | cat _ _ iht ihu =>
    simpa only [Diagram.mirror, List.reverse_append] using Matches.cat ihu iht

private theorem matches_reflected (t : Diagram) (et : List Color) :
    Matches t.mirror et ↔ Matches t et.reverse := by
  constructor
  · intro h
    simpa only [mirror_mirror] using matches_mirror h
  · intro h
    simpa only [List.reverse_reverse] using matches_mirror h

private theorem matchg_word (t : Diagram) (et : List Color) :
    matchg [] et t.word ↔ Matches t et := by
  simpa only [true_and] using
    (matchg_runs t.word [] et).trans (runs_word t [] [] et)

/-- One reflected chromogram retains every matching response, at any depth. -/
theorem matching_reflection (w : Chromogram) (et : List Color)
    (h : matchg [] et w) :
    ∃ reflected : Chromogram, ∀ es,
      matchg [] es reflected ↔ matchg [] es.reverse w := by
  have depth : depthOk 0 w := by
    simpa only [List.length_nil, List.isEmpty_nil] using runs_depth ((matchg_runs w [] et).mp h)
  obtain ⟨t,ht⟩ := parse w depth
  refine ⟨t.mirror.word,?_⟩
  intro es
  rw [← ht, matchg_word, matchg_word]
  exact matches_reflected t es

/-- Reflect the joint relation, preserving its complete witnesses. -/
def Reflected (P : List Color → Prop) (et : List Color) : Prop := P et.reverse

@[simp] theorem reflected_twice (P : List Color → Prop) : Reflected (Reflected P) = P := by
  funext et
  simp only [Reflected,List.reverse_reverse]

theorem closed_reflected {P : List Color → Prop} (closed : KempeClosed P) :
    KempeClosed (Reflected P) := by
  intro et start
  obtain ⟨perms,w,hw,all⟩ := closed et.reverse start
  obtain ⟨reflected,hm⟩ := matching_reflection w et.reverse hw
  constructor
  · intro g
    simpa only [Reflected, List.map_reverse] using perms g
  · exact ⟨reflected,(hm et).mpr hw,fun es hs => all _ ((hm es).mp hs)⟩

theorem coclosure_reflected {P : List Color → Prop} {et : List Color}
    (repair : KempeCoclosure P et) : KempeCoclosure (Reflected P) et.reverse := by
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair (Reflected outside) (closed_reflected closed) start
  exact ⟨es.reverse,by simpa only [Reflected,List.reverse_reverse] using hs,ho⟩

/-- Vertex-ring reversal reverses edge traces and rotates them by one. -/
theorem graph_reverse_back {V : Type*} {G : SimpleGraph V} {ports : List V}
    {et : List Color}
    (repair : KempeCoclosure (GraphTrace G ports.reverse) (et.reverse.rotate 1)) :
    KempeCoclosure (GraphTrace G ports) et := by
  have reflected : KempeCoclosure (Reflected (GraphTrace G ports)) et.reverse := by
    apply coclosure_rotate_back (Q := GraphTrace G ports.reverse) (fun es h => ?_) repair
    obtain ⟨k,hk⟩ := h
    refine ⟨k,?_⟩
    rw [List.map_reverse, trace_reverse] at hk
    have h := List.rotate_injective 1 hk
    simpa only [List.reverse_reverse] using congrArg List.reverse h
  simpa only [reflected_twice,List.reverse_reverse] using coclosure_reflected reflected

/-- A reversed interface carries the same complete contracted assignment. -/
theorem contract_reverse_back {V : Type*} (G : SimpleGraph V)
    (marked : V → V → Prop) (ports : List V)
    (base : BoundaryTriangleContractRepair.RepairsContract G marked ports.reverse) :
    BoundaryTriangleContractRepair.RepairsContract G marked ports := by
  rintro et ⟨k,hk⟩
  apply graph_reverse_back
  apply base
  refine ⟨k,?_⟩
  rw [List.map_reverse, trace_reverse, ← hk]

/-- Exact graph and contract transport also allows a reflected cyclic ring. -/
theorem transport_reverse {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (markedG : V → V → Prop) (markedH : W → W → Prop)
    (marks : ∀ x y, markedG x y ↔ markedH (e x) (e y))
    (ports : List V) (target : List W) (shift : ℕ)
    (alignment : (ports.map e).reverse.rotate shift = target)
    (base : BoundaryTriangleContractRepair.RepairsContract H markedH target) :
    BoundaryTriangleContractRepair.RepairsContract G markedG ports := by
  apply contract_reverse_back
  exact BoundaryTriangleContractRepair.transport e markedG markedH marks ports.reverse target
    shift (by simpa only [List.map_reverse] using alignment) base

end FourColor.KempeBoundaryReflection
