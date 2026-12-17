import MettapediaFourColor.AugmentPaired

/-! # Kernel proofs from local Boolean constraints

CaDiCaL suggests a sequence of clauses by reverse unit propagation.
A clause is represented by a proof that falsifying all its literals leads
to False. Every propagation is ordinary implication elimination. No SAT
result, clause validity or compiled evaluation is assumed.
-/

namespace FourColor.Augment.Rup
open Lean Meta

private theorem clash (a : Bool) : a = true → a = false → False := by simp_all
private theorem nt (a : Bool) : a = true → (!a) = true → False := by simp_all
private theorem nf (a : Bool) : a = false → (!a) = false → False := by simp_all
private theorem al (a b : Bool) : a = false → (a && b) = true → False := by simp_all
private theorem ar (a b : Bool) : b = false → (a && b) = true → False := by simp_all
private theorem ab (a b : Bool) :
    a = true → b = true → (a && b) = false → False := by simp_all
private theorem ol (a b : Bool) : a = true → (a || b) = false → False := by simp_all
private theorem orr (a b : Bool) : b = true → (a || b) = false → False := by simp_all
private theorem ob (a b : Bool) :
    a = false → b = false → (a || b) = true → False := by simp_all
private theorem tt (a b : Bool) :
    a = true → b = true → (a == b) = false → False := by simp_all
private theorem tf (a b : Bool) :
    a = true → b = false → (a == b) = true → False := by simp_all
private theorem ft (a b : Bool) :
    a = false → b = true → (a == b) = true → False := by simp_all
private theorem ff (a b : Bool) :
    a = false → b = false → (a == b) = false → False := by simp_all

-- A positive index denotes an atom, a negative one its negation.
-- The proof takes one equality per index, in order, and concludes False.
private abbrev Clause := List Int × Expr

private structure Encoding where
  ids : Std.HashMap Expr Int := {}
  terms : Array Expr := #[mkConst ``Bool.true]
  proofs : Array Clause := #[([],mkConst ``False)]

private def Encoding.emit (s : Encoding) (xs : List Int) (pr : Expr) : Encoding :=
  {s with proofs := s.proofs.push (xs, pr)}

private partial def atom (a : Expr) : StateM Encoding Int := do
  if let some k := (← get).ids[a]? then return k
  let k := Int.ofNat (← get).terms.size
  modify fun s => {s with terms := s.terms.push a, ids := s.ids.insert a k}
  if a.isAppOf ``Bool.not then
    let x := a.appArg!
    let l ← atom x
    modify fun s => (s.emit [-l,-k] (mkApp (mkConst ``nt) x)).emit [l,k] (mkApp (mkConst ``nf) x)
  else if a.isAppOf ``Bool.and || a.isAppOf ``Bool.or || a.isAppOf ``BEq.beq then
    let x := a.appFn!.appArg!
    let y := a.appArg!
    let l ← atom x
    let r ← atom y
    let p := fun n => mkApp2 (mkConst n) x y
    if a.isAppOf ``Bool.and then
      modify fun s => ((s.emit [l,-k] (p ``al)).emit [r,-k] (p ``ar)).emit [-l,-r,k] (p ``ab)
    else if a.isAppOf ``Bool.or then
      modify fun s => ((s.emit [-l,k] (p ``ol)).emit [-r,k] (p ``orr)).emit [l,r,-k] (p ``ob)
    else
      modify fun s => (((s.emit [-l,-r,k] (p ``tt)).emit [-l,r,-k] (p ``tf)).emit
        [l,-r,-k] (p ``ft)).emit [l,r,k] (p ``ff)
  return k

private partial def encode (t h : Expr) : StateM Encoding Unit := do
  if let some (a,b) := t.and? then
    encode a (.proj ``And 0 h)
    encode b (.proj ``And 1 h)
  else if let some (_,a,b) := t.eq? then
    if b.isConstOf ``Bool.true then
      let x ← atom a
      modify fun s => s.emit [x] (mkApp2 (mkConst ``clash) a h)

-- Ask the bundled solver for plain RUP hints. Unused deletions are harmless
-- since the corresponding implications are already available.
private def suggestions (s : Encoding) : IO String := do
  let mut cnf := s!"p cnf {s.terms.size-1} {s.proofs.size-1}\n"
  for (xs,_) in s.proofs.extract 1 s.proofs.size do
    cnf := cnf ++ String.join (xs.map (fun x => s!"{x} ")) ++ "0\n"
  IO.FS.withTempFile fun f input => do
    f.putStr cnf
    f.flush
    IO.FS.withTempFile fun _ output => do
      let solver := (← Lean.findSysroot) / "bin" / "cadical"
      let proc ← IO.Process.output {
        cmd := solver.toString
        args := #["-q","--lrat","--no-binary","--plain",input.toString,output.toString]}
      unless proc.exitCode == 20 do throw <| IO.userError s!"No refutation. {proc.stderr}"
      IO.FS.readFile output

private def Encoding.assume (s : Encoding) (k : Int) : MetaM Expr :=
  mkEq (s.terms.getD k.natAbs (mkConst ``False))
    (mkConst (if k > 0 then ``Bool.false else ``Bool.true))

-- The dictionary records a proof of falsity for each key. If all but one
-- literal are false, assuming the last one false proves its opposite.
private def infer (s : Encoding) (units : Std.HashMap Int Expr) (hints : List Int) :
    MetaM Expr := do
  let mut d := units
  for i in hints do
    unless i > 0 && i.natAbs < s.proofs.size do throwError "invalid propagation index"
    let (xs, p) := (s.proofs.getD i.natAbs ([],mkConst ``False))
    if xs.any (fun x => d.contains (-x)) then continue
    let gap := xs.filter fun x => !d.contains x
    if gap.isEmpty then return mkAppN p (xs.toArray.map fun x => (d.get! x))
    let [k] := gap | throwError "expected a unit clause"
    let pr ← withLocalDeclD `h (← s.assume k) fun a =>
      mkLambdaFVars #[a] (mkAppN p (xs.toArray.map fun x => if x == k then a else (d.get! x)))
    let step := if k > 0 then ``Bool.eq_true_of_not_eq_false else ``Bool.eq_false_of_not_eq_true
    d := d.insert (-k) (mkApp2 (mkConst step) (s.terms.getD k.natAbs (mkConst ``False)) pr)
  throwError "missing contradiction"

private def learn (s : Encoding) (hints : List Int) : List Int → Std.HashMap Int Expr → MetaM Expr
  | [], d => infer s d hints
  | x :: xs, d => do
    withLocalDeclD `h (← s.assume x) fun a => do
      mkLambdaFVars #[a] (← learn s hints xs (d.insert x a))

private def refute (input : Encoding) : MetaM Expr := do
  let mut s := input
  for line in (← suggestions s).splitOn "\n" do
    let fields := (line.splitOn " ").filter (· != "")
    if fields.isEmpty || fields[1]? == some "d" then continue
    let some (id :: row) := fields.mapM String.toInt? | throwError "invalid instruction"
    unless id == Int.ofNat s.proofs.size do throwError "nonconsecutive clause"
    let xs := row.takeWhile (· != 0)
    let hints := (row.drop (xs.length+1)).takeWhile (· != 0)
    unless xs.all (fun x => x.natAbs < s.terms.size) do throwError "invalid atom index"
    let proof ← learn s hints xs {}
    if xs.isEmpty then return proof
    let ty ← xs.foldrM (fun x t => do mkArrow (← s.assume x) t) (mkConst ``False)
    -- Each learned clause becomes an ordinary shared lemma.
    s := s.emit xs (← mkAuxTheorem ty proof)
  throwError "expected an empty clause"

open Lean.Elab.Tactic in
elab "refute_rows " h:ident : tactic => withMainContext do
  let x ← getFVarId h
  let (_,s) := (encode (← x.getType) (mkFVar x)).run {}
  (← getMainGoal).assign (← refute s)
  replaceMainGoal []

end FourColor.Augment.Rup
