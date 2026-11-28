import Mettapedia.Languages.MeTTa.HE.HOLContract.DependentChecker

/-!
# Dependently typed HE MeTTa

HE types an application by matching its arguments' types against the head's arrow type and
instantiating the result type. `DependentTyped` reads that as λΠ's application rule for
declared telescopes, on closed terms and without conversion. `Typed` is the typing relation that
HE's `get-type`, automatic type checking and the interpreter's checks share, as HE's
specification states it under "Typing", for its strict fragment:

* **Declared types** (`Typed.constant`): a constant has an instance of its declared type, as HE
  makes a declaration's variables fresh at each use.
* **Variables** (`Typed.var`): a variable has the one type its context gives it at every
  occurrence.
* **Tuples** (`Typed.tuple`): a non-empty expression whose parts have types has the tuple of
  their types. A symbol declared with a telescope has no type of its own, so an application is
  not a tuple.
* **Applications** (`Typed.application`): a telescope position `(: $x A)` names its argument, so
  the result type mentions the argument itself: `(: Refl (-> (: $x $a) (Equal $x $x)))` gives
  `(Refl fact)` the type `(Equal fact fact)`. Variables of a declaration that no binder names,
  such as `$a` here, are implicit and are instantiated freely.
* **Conversion** (`Typed.conversion`): types are equal up to the program's equations. `Conv` is
  the equivalence closure of rewriting by equation instances, at the root or below it.
* **Equations** (`EquationChecked`): an equation is checked when its body has its pattern's type,
  with the pattern's variables and its head's type variables held fixed: the body must work for
  every value of them, as the declaration promises.
* **Let** (`let_as_application`): `(let $x value body)` is the application of a fresh function
  `k : (-> (: $x A) T)` whose equation `(= (k $x) body)` is checked, so the let has the type `T`
  with `value` for `$x`.

## Results
* `Typed.of_dependentTyped`: every typing of the dependent route is a typing here.
* `Typed.subst`: a typing in a context survives substituting typed terms for its variables.
* `Conv.subst_pointwise`: substituting convertible terms gives convertible types. This lets an
  argument step under a result type that mentions it.
* `subject_reduction`: a rewrite step preserves every type when root steps do.
* `rootPreserving_of_checked`: a checked equation whose pattern typing is principal preserves
  types at the root. With `subject_reduction`, evaluation by such equations preserves types.
* `Conv.joinable_of_confluent`, `Conv.eq_of_normal`: coherence. For a confluent program,
  convertible types share a reduct, so distinct normal types such as `(Equal 1 1)` and
  `(Equal 1 2)` never convert; HE converts a type by its unique normal form.
* `let_as_application`: the let rule is the application and equation rules of the lifted
  function, whose equation is the let's step.
* Golden derivations of the probe programs: `refl_fact`, `h_Z` by conversion, `drop_checked`,
  `needA_tuple` and `swap_checked`; and the refutations `dep_Z_not_checked`,
  `poly_Z_not_checked` and `swap_same_not_checked`.

The soundness claims concern this strict fragment: HE's `%Undefined%` and `Atom` are gradual and
match anything, and its nondeterministic types are outside `Confluent`.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.DependentTyping

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.HE.HOLContract
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type.RuntimeRefinement

/-! ## Substitution -/

private theorem atom_size_pos (atom : Atom) : 0 < sizeOf atom := by
  cases atom <;> simp

private theorem atom_size_lt_of_mem {atom : Atom} :
    ∀ {atoms : List Atom}, atom ∈ atoms → sizeOf atom < sizeOf atoms
  | head :: tail, hmem => by
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp
        omega
      · have hlt := atom_size_lt_of_mem htail
        simp
        omega

/-- Substituting after substituting is substituting the composite. -/
theorem applyTypeValuation_comp (outer inner : String → Atom) (atom : Atom) :
    applyTypeValuation outer (applyTypeValuation inner atom) =
      applyTypeValuation (fun name => applyTypeValuation outer (inner name)) atom := by
  suffices key : ∀ n (current : Atom), sizeOf current ≤ n →
      applyTypeValuation outer (applyTypeValuation inner current) =
        applyTypeValuation (fun name => applyTypeValuation outer (inner name)) current by
    exact key (sizeOf atom) atom le_rfl
  intro n
  induction n with
  | zero =>
      intro current hsize
      exact absurd hsize (by have := atom_size_pos current; omega)
  | succ n ih =>
      intro current hsize
      cases current with
      | symbol name => simp [applyTypeValuation]
      | var name => simp [applyTypeValuation]
      | grounded value => simp [applyTypeValuation]
      | expression atoms =>
          simp only [applyTypeValuation, List.map_map, Atom.expression.injEq]
          apply List.map_congr_left
          intro child hchild
          apply ih child
          have hlt := atom_size_lt_of_mem hchild
          have hatoms : sizeOf atoms ≤ n := by
            simp at hsize
            omega
          omega

/-- The valuation of a telescope applied to arguments: each binder names its argument, and
every other variable of the declaration is instantiated by `implicit`. -/
def telescopeValuation (implicit : String → Atom) :
    List (String × Atom) → List Atom → String → Atom
  | (bound, _) :: binders, argument :: arguments, other =>
      if other = bound then argument else telescopeValuation implicit binders arguments other
  | _, _, other => implicit other

/-- With implicit variables left as they are, the telescope valuation is the dependent route's. -/
theorem telescopeValuation_var :
    ∀ (binders : List (String × Atom)) (arguments : List Atom),
      telescopeValuation (fun name => .var name) binders arguments =
        argumentValuation binders arguments
  | (bound, _) :: binders, argument :: arguments => by
      funext other
      simp only [telescopeValuation, argumentValuation]
      rw [telescopeValuation_var binders arguments]
  | [], _ => by funext other; simp [telescopeValuation, argumentValuation]
  | _ :: _, [] => by funext other; simp [telescopeValuation, argumentValuation]

/-- Substituting into a telescope's instance instantiates it at the substituted arguments. -/
theorem applyTypeValuation_telescopeValuation (valuation implicit : String → Atom) :
    ∀ (binders : List (String × Atom)) (arguments : List Atom) (name : String),
      applyTypeValuation valuation (telescopeValuation implicit binders arguments name) =
        telescopeValuation (fun other => applyTypeValuation valuation (implicit other)) binders
          (arguments.map (applyTypeValuation valuation)) name
  | (bound, _) :: binders, argument :: arguments, name => by
      simp only [telescopeValuation, List.map_cons]
      split
      · rfl
      · exact applyTypeValuation_telescopeValuation valuation implicit binders arguments name
  | [], _, name => by simp [telescopeValuation]
  | _ :: _, [], name => by simp [telescopeValuation]

/-! ## Conversion -/

/-- An equation `(= lhs rhs)` of the program. -/
abbrev Equation := Atom × Atom

/-- A root rewrite: an instance of an equation of the program. -/
def RootStep (equations : List Equation) (term result : Atom) : Prop :=
  ∃ equation ∈ equations, ∃ valuation : String → Atom,
    term = applyTypeValuation valuation equation.1 ∧
      result = applyTypeValuation valuation equation.2

/-- One rewrite step, at the root or at one position below it. -/
inductive Step (equations : List Equation) : Atom → Atom → Prop where
  | root {term result : Atom} : RootStep equations term result → Step equations term result
  | inside {items : List Atom} {index : Nat} {result : Atom} (inItems : index < items.length) :
      Step equations items[index] result →
        Step equations (.expression items) (.expression (items.set index result))

/-- **Conversion**: equality of types up to the program's equations. -/
inductive Conv (equations : List Equation) : Atom → Atom → Prop where
  | step {left right : Atom} : Step equations left right → Conv equations left right
  | refl (atom : Atom) : Conv equations atom atom
  | symm {left right : Atom} : Conv equations left right → Conv equations right left
  | trans {left middle right : Atom} :
      Conv equations left middle → Conv equations middle right → Conv equations left right

/-! ## Typing -/

variable (declarations : String → Option DependentDeclaration) (equations : List Equation)

/-- **Dependent typing of HE MeTTa**, one constructor per rule. -/
inductive Typed (context : String → Option Atom) : Atom → Atom → Prop where
  /-- Rule 3: a variable has the type its context gives it. -/
  | var {name : String} {type : Atom} :
      context name = some type → Typed context (.var name) type
  /-- A constant has an instance of its declared type. -/
  | constant {name : String} {type : Atom} (implicit : String → Atom) :
      declarations name = some (.plain type) →
        Typed context (.symbol name) (applyTypeValuation implicit type)
  /-- Rule 1: an application has its telescope's result with the arguments substituted for the
  binders, when each argument has its binder's type under the same substitution. -/
  | application {name : String} {binders : List (String × Atom)} {result : Atom}
      {arguments : List Atom} (implicit : String → Atom) :
      declarations name = some (.telescope binders result) →
      binders.length = arguments.length →
      (∀ (index : Nat) (inBinders : index < binders.length) (inArguments : index < arguments.length),
        Typed context arguments[index]
          (applyTypeValuation (telescopeValuation implicit binders arguments) binders[index].2)) →
      Typed context (.expression (.symbol name :: arguments))
        (applyTypeValuation (telescopeValuation implicit binders arguments) result)
  /-- A non-empty expression whose parts have types has the tuple of their types. One context
  types all the parts, so they agree about their variables. -/
  | tuple {items types : List Atom} :
      items ≠ [] →
      items.length = types.length →
      (∀ (index : Nat) (inItems : index < items.length) (inTypes : index < types.length),
        Typed context items[index] types[index]) →
      Typed context (.expression items) (.expression types)
  /-- Rule 2: a term has every type its type converts to. -/
  | conversion {term type type' : Atom} :
      Typed context term type → Conv equations type type' → Typed context term type'

/-- The empty context, of closed terms. -/
def closed : String → Option Atom := fun _ => none

/-! ## Conservativity -/

/-- **Conservativity.** Every typing of the dependent route, λΠ's application rule without
conversion or variables, is a typing of closed terms here. -/
theorem Typed.of_dependentTyped {term type : Atom}
    (typed : DependentTyped declarations term type) :
    Typed declarations equations closed term type := by
  induction typed with
  | constant lookup =>
      have := Typed.constant (declarations := declarations) (equations := equations)
        (context := closed) (fun name => .var name) lookup
      simpa using this
  | application lookup lengths _ ih =>
      have := Typed.application (declarations := declarations) (equations := equations)
        (context := closed) (fun name => .var name) lookup lengths
        (by
          intro index inBinders inArguments
          rw [telescopeValuation_var]
          exact ih index inBinders inArguments)
      rwa [telescopeValuation_var] at this

/-! ## Substitution preserves typing -/

variable {declarations equations}

/-- Substituting into a step gives a step. -/
theorem Step.subst (valuation : String → Atom) {term result : Atom}
    (step : Step equations term result) :
    Step equations (applyTypeValuation valuation term) (applyTypeValuation valuation result) := by
  induction step with
  | root root =>
      obtain ⟨equation, member, inner, rfl, rfl⟩ := root
      exact .root ⟨equation, member, fun name => applyTypeValuation valuation (inner name),
        applyTypeValuation_comp _ _ _, applyTypeValuation_comp _ _ _⟩
  | @inside items index result inItems _ ih =>
      simp only [applyTypeValuation, List.map_set]
      have inMapped : index < (items.map (applyTypeValuation valuation)).length := by simpa using inItems
      have := Step.inside (equations := equations) inMapped (by simpa using ih)
      simpa using this

/-- Substituting into a conversion gives a conversion. -/
theorem Conv.subst (valuation : String → Atom) {left right : Atom}
    (conv : Conv equations left right) :
    Conv equations (applyTypeValuation valuation left) (applyTypeValuation valuation right) := by
  induction conv with
  | step step => exact .step (step.subst valuation)
  | refl atom => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- The type of a telescope position or result, after substitution, is its type at the
substituted arguments. -/
theorem applyTypeValuation_telescope_instance (valuation implicit : String → Atom)
    (binders : List (String × Atom)) (arguments : List Atom) (type : Atom) :
    applyTypeValuation valuation
        (applyTypeValuation (telescopeValuation implicit binders arguments) type) =
      applyTypeValuation
        (telescopeValuation (fun other => applyTypeValuation valuation (implicit other)) binders
          (arguments.map (applyTypeValuation valuation))) type := by
  rw [applyTypeValuation_comp]
  congr 1
  funext name
  exact applyTypeValuation_telescopeValuation valuation implicit binders arguments name

/-- **Substitution.** A typing in a context survives substituting, for each variable, a term of
the variable's (substituted) type. -/
theorem Typed.subst {context context' : String → Option Atom} {term type : Atom}
    (typed : Typed declarations equations context term type) (valuation : String → Atom)
    (typedVariables : ∀ name variableType, context name = some variableType →
      Typed declarations equations context' (valuation name)
        (applyTypeValuation valuation variableType)) :
    Typed declarations equations context' (applyTypeValuation valuation term)
      (applyTypeValuation valuation type) := by
  induction typed with
  | var lookup => simpa only [applyTypeValuation] using typedVariables _ _ lookup
  | @constant name type implicit lookup =>
      have symbol : applyTypeValuation valuation (.symbol name) = .symbol name := by
        simp [applyTypeValuation]
      rw [symbol, applyTypeValuation_comp]
      exact .constant (equations := equations) (context := context')
        (fun other => applyTypeValuation valuation (implicit other)) lookup
  | @application name binders result arguments implicit lookup lengths _ ih =>
      rw [applyTypeValuation_telescope_instance]
      simp only [applyTypeValuation, List.map_cons]
      refine .application (fun other => applyTypeValuation valuation (implicit other)) lookup
        (by simpa using lengths) ?_
      intro index inBinders inArguments
      have inOriginal : index < arguments.length := by simpa using inArguments
      rw [← applyTypeValuation_telescope_instance]
      simpa using ih index inBinders inOriginal
  | @tuple items types nonempty lengths _ ih =>
      simp only [applyTypeValuation]
      refine .tuple (by simpa using nonempty) (by simpa using lengths) ?_
      intro index inItems inTypes
      have inOriginal : index < items.length := by simpa using inItems
      have inOriginalTypes : index < types.length := by simpa using inTypes
      simpa using ih index inOriginal inOriginalTypes
  | conversion _ conv ih => exact .conversion ih (conv.subst valuation)

/-! ## Conversion is a congruence -/

/-- Converting one position of an expression converts the expression. -/
theorem Conv.inside {left right : Atom} (conv : Conv equations left right) :
    ∀ (items : List Atom) (index : Nat) (inItems : index < items.length),
      items[index] = left →
        Conv equations (.expression items) (.expression (items.set index right)) := by
  induction conv with
  | step step =>
      intro items index inItems at_index
      exact .step (.inside inItems (at_index ▸ step))
  | refl atom =>
      intro items index inItems at_index
      rw [← at_index, List.set_getElem_self]
      exact .refl _
  | @symm left right _ ih =>
      intro items index inItems at_index
      have inSet : index < (items.set index left).length := by simpa using inItems
      have back := ih (items.set index left) index inSet (by simp)
      rw [List.set_set] at back
      have restored : items.set index right = items := by
        rw [← at_index, List.set_getElem_self]
      rw [restored] at back
      exact .symm back
  | @trans left middle right _ _ ih₁ ih₂ =>
      intro items index inItems at_index
      have first := ih₁ items index inItems at_index
      have inSet : index < (items.set index middle).length := by simpa using inItems
      have second := ih₂ (items.set index middle) index inSet (by simp)
      rw [List.set_set] at second
      exact .trans first second

private theorem getElem_prefix (before rest : List Atom) (item : Atom)
    (inItems : before.length < (before ++ item :: rest).length) :
    (before ++ item :: rest)[before.length] = item := by
  simp

private theorem set_prefix (before rest : List Atom) (item item' : Atom) :
    (before ++ item :: rest).set before.length item' = before ++ item' :: rest := by
  induction before with
  | nil => simp
  | cons head tail ih => simp [ih]

/-- Expressions whose positions convert pointwise convert. -/
theorem Conv.expression_pointwise :
    ∀ (items items' : List Atom) (before : List Atom),
      items.length = items'.length →
      (∀ (index : Nat) (inItems : index < items.length) (inItems' : index < items'.length),
        Conv equations items[index] items'[index]) →
      Conv equations (.expression (before ++ items)) (.expression (before ++ items'))
  | [], [], before, _, _ => .refl _
  | item :: rest, item' :: rest', before, lengths, pointwise => by
      have inItems : before.length < (before ++ item :: rest).length := by simp
      have first := Conv.inside (pointwise 0 (by simp) (by simp)) (before ++ item :: rest)
        before.length inItems (getElem_prefix before rest item inItems)
      rw [set_prefix] at first
      have second := Conv.expression_pointwise rest rest' (before ++ [item'])
        (by simpa using lengths)
        (fun index inRest inRest' => by
          have shifted := pointwise (index + 1) (by simp; omega) (by simp; omega)
          simpa only [List.getElem_cons_succ] using shifted)
      simp only [List.append_assoc, List.singleton_append] at second
      exact .trans first second
  | [], _ :: _, _, lengths, _ => by simp at lengths
  | _ :: _, [], _, lengths, _ => by simp at lengths

/-- **Substituting convertible terms gives convertible types.** When each variable's two
values convert, so do the two instances of any type. -/
theorem Conv.subst_pointwise (valuation valuation' : String → Atom)
    (pointwise : ∀ name, Conv equations (valuation name) (valuation' name)) (atom : Atom) :
    Conv equations (applyTypeValuation valuation atom) (applyTypeValuation valuation' atom) := by
  suffices key : ∀ n (current : Atom), sizeOf current ≤ n →
      Conv equations (applyTypeValuation valuation current)
        (applyTypeValuation valuation' current) by
    exact key (sizeOf atom) atom le_rfl
  intro n
  induction n with
  | zero =>
      intro current hsize
      exact absurd hsize (by have := atom_size_pos current; omega)
  | succ n ih =>
      intro current hsize
      cases current with
      | symbol name => simpa [applyTypeValuation] using Conv.refl (equations := equations) _
      | var name => simpa [applyTypeValuation] using pointwise name
      | grounded value => simpa [applyTypeValuation] using Conv.refl (equations := equations) _
      | expression atoms =>
          simp only [applyTypeValuation]
          have := Conv.expression_pointwise (equations := equations)
            (atoms.map (applyTypeValuation valuation)) (atoms.map (applyTypeValuation valuation'))
            [] (by simp)
            (fun index inItems inItems' => by
              have inAtoms : index < atoms.length := by simpa using inItems
              simp only [List.getElem_map]
              apply ih
              have hlt := atom_size_lt_of_mem (List.getElem_mem inAtoms)
              have hatoms : sizeOf atoms ≤ n := by
                simp at hsize
                omega
              omega)
          simpa using this

/-! ## Subject reduction -/

/-- **Inversion.** A typed expression is an application of a symbol declared with a telescope,
whose instance converts to the type, or a tuple of typed parts, whose types convert to it. -/
theorem Typed.expression_inv {context : String → Option Atom} {items : List Atom} {type : Atom}
    (typed : Typed declarations equations context (.expression items) type) :
    (∃ (name : String) (arguments : List Atom) (binders : List (String × Atom)) (result : Atom)
      (implicit : String → Atom),
      items = .symbol name :: arguments ∧
      declarations name = some (.telescope binders result) ∧
      binders.length = arguments.length ∧
      (∀ (index : Nat) (inBinders : index < binders.length) (inArguments : index < arguments.length),
        Typed declarations equations context arguments[index]
          (applyTypeValuation (telescopeValuation implicit binders arguments) binders[index].2)) ∧
      Conv equations (applyTypeValuation (telescopeValuation implicit binders arguments) result) type)
    ∨ (∃ types : List Atom, items.length = types.length ∧
      (∀ (index : Nat) (inItems : index < items.length) (inTypes : index < types.length),
        Typed declarations equations context items[index] types[index]) ∧
      Conv equations (.expression types) type) := by
  generalize hterm : Atom.expression items = term at typed
  induction typed with
  | var _ => cases hterm
  | constant _ _ => cases hterm
  | @application name binders result arguments implicit lookup lengths premises _ =>
      cases hterm
      exact .inl ⟨name, arguments, binders, result, implicit, rfl, lookup, lengths, premises, .refl _⟩
  | @tuple items' types _ lengths premises _ =>
      cases hterm
      exact .inr ⟨types, lengths, premises, .refl _⟩
  | conversion _ conv ih =>
      rcases ih hterm with
        ⟨name, arguments, binders, result, implicit, shape, lookup, lengths, premises, conv'⟩ |
        ⟨types, lengths, premises, conv'⟩
      · exact .inl ⟨name, arguments, binders, result, implicit, shape, lookup, lengths, premises,
          .trans conv' conv⟩
      · exact .inr ⟨types, lengths, premises, .trans conv' conv⟩

/-- Stepping one argument changes a telescope's valuation only up to conversion. -/
theorem telescopeValuation_set_conv (implicit : String → Atom) :
    ∀ (binders : List (String × Atom)) (arguments : List Atom) (index : Nat)
      (inArguments : index < arguments.length) (result : Atom),
      Conv equations arguments[index] result → ∀ name,
        Conv equations (telescopeValuation implicit binders arguments name)
          (telescopeValuation implicit binders (arguments.set index result) name)
  | (bound, _) :: binders, argument :: arguments, 0, _, result, conv, name => by
      simp only [List.set_cons_zero, telescopeValuation]
      split
      · simpa using conv
      · exact .refl _
  | (bound, _) :: binders, argument :: arguments, index + 1, inArguments, result, conv, name => by
      simp only [List.set_cons_succ, telescopeValuation]
      split
      · exact .refl _
      · exact telescopeValuation_set_conv implicit binders arguments index
          (by simpa using inArguments) result (by simpa using conv) name
  | [], arguments, index, _, result, _, name => by
      simp only [telescopeValuation]
      exact .refl _

variable (declarations equations) in
/-- Root steps preserve every type. -/
def RootPreserving : Prop :=
  ∀ (context : String → Option Atom) (term result type : Atom),
    RootStep equations term result → Typed declarations equations context term type →
      Typed declarations equations context result type

variable (declarations equations) in
/-- No equation rewrites a symbol declared with a telescope on its own: a function is rewritten
only when it is applied. -/
def HeadsStay : Prop :=
  ∀ (name : String) (binders : List (String × Atom)) (type result : Atom),
    declarations name = some (.telescope binders type) → ¬ RootStep equations (.symbol name) result

variable (declarations equations) in
/-- **Subject reduction.** When root steps preserve types, every rewrite step does. An argument
that steps under a dependent function changes the instantiated result type, and the old and the
new instance convert (`Conv.subst_pointwise`). -/
theorem subject_reduction (preserving : RootPreserving declarations equations)
    (heads : HeadsStay declarations equations) {context : String → Option Atom}
    {term result : Atom} (step : Step equations term result) :
    ∀ {type : Atom}, Typed declarations equations context term type →
      Typed declarations equations context result type := by
  induction step with
  | root root => exact fun typed => preserving _ _ _ _ root typed
  | @inside items index stepped inItems inner ih =>
      intro type typed
      rcases typed.expression_inv with
        ⟨name, arguments, binders, resultType, implicit, rfl, lookup, lengths, premises, conv⟩ |
        ⟨types, lengths, premises, conv⟩
      rotate_left
      · -- A part of a tuple steps, and keeps its type.
        refine .conversion (.tuple (List.ne_nil_of_length_pos (by simp; omega))
          (by simpa using lengths) ?_) conv
        intro position inSet inTypes
        have inOld : position < items.length := by simpa using inSet
        by_cases same : index = position
        · subst same
          simp only [List.getElem_set_self]
          exact ih (premises index inOld inTypes)
        · simp only [List.getElem_set_ne same]
          exact premises position inOld inTypes
      cases index with
      | zero =>
          exfalso
          cases inner with
          | root root => exact heads name binders resultType stepped lookup root
      | succ index =>
          have inArguments : index < arguments.length := by simpa using inItems
          have convArgument : Conv equations arguments[index] stepped :=
            .step (by simpa using inner)
          have pointwise := telescopeValuation_set_conv (equations := equations) implicit binders
            arguments index inArguments stepped convArgument
          simp only [List.set_cons_succ]
          refine .conversion (.application implicit lookup (by simpa using lengths) ?_)
            (.trans (.symm (Conv.subst_pointwise _ _ pointwise resultType)) conv)
          intro position inBinders inSet
          have inOld : position < arguments.length := by simpa using inSet
          by_cases same : index = position
          · subst same
            have old := ih (by simpa using premises index inBinders inOld)
            simp only [List.getElem_set_self]
            exact .conversion old (Conv.subst_pointwise _ _ pointwise _)
          · simp only [List.getElem_set_ne same]
            exact .conversion (premises position inBinders inOld)
              (Conv.subst_pointwise _ _ pointwise _)

/-! ## Checked equations -/

variable (declarations equations) in
/-- **Rule 3 on equations.** An equation `(= (f p₁ … pₙ) body)` is checked when, in some
context, each pattern `pᵢ` has its binder's type and the body has the result type, with the
head's telescope instantiated generically: the declaration's own variables stay variables, so the
body must work for every instance of them, and the context's variables are fixed. -/
def EquationChecked (equation : Equation) : Prop :=
  ∃ (name : String) (arguments : List Atom) (binders : List (String × Atom)) (result : Atom)
    (context : String → Option Atom),
    equation.1 = .expression (.symbol name :: arguments) ∧
    declarations name = some (.telescope binders result) ∧
    binders.length = arguments.length ∧
    (∀ (index : Nat) (inBinders : index < binders.length) (inArguments : index < arguments.length),
      Typed declarations equations context arguments[index]
        (applyTypeValuation (telescopeValuation (fun name => .var name) binders arguments)
          binders[index].2)) ∧
    Typed declarations equations context equation.2
      (applyTypeValuation (telescopeValuation (fun name => .var name) binders arguments) result)

variable (declarations equations) in
/-- A pattern typing is principal when every typing of an instance of the pattern gives the
substituted variables their substituted types and converts from the substituted type. A pattern of
constructors and distinct variables has such a typing when its constructors' result types are
injective up to conversion. -/
def PrincipalPattern (equation : Equation) (context : String → Option Atom) (type : Atom) : Prop :=
  ∀ (valuation : String → Atom) (context' : String → Option Atom) (type' : Atom),
    Typed declarations equations context' (applyTypeValuation valuation equation.1) type' →
      (∀ name variableType, context name = some variableType →
        Typed declarations equations context' (valuation name)
          (applyTypeValuation valuation variableType)) ∧
      Conv equations (applyTypeValuation valuation type) type'

/-- **Checked equations preserve types at the root.** An equation whose body has the type of its
principally typed pattern rewrites every typed instance to a term of the same type. -/
theorem rootPreserving_of_checked
    (checked : ∀ equation ∈ equations, ∃ (context : String → Option Atom) (type : Atom),
      Typed declarations equations context equation.2 type ∧
        PrincipalPattern declarations equations equation context type) :
    RootPreserving declarations equations := by
  intro context' term result type' root typed
  obtain ⟨equation, member, valuation, rfl, rfl⟩ := root
  obtain ⟨context, type, body, principal⟩ := checked equation member
  obtain ⟨typedVariables, conv⟩ := principal valuation context' type' typed
  exact .conversion (body.subst valuation typedVariables) conv

/-- **Evaluation preserves types.** With every equation checked against a principal pattern
typing, and no function symbol rewritten on its own, each rewrite step keeps every type. -/
theorem step_preserves_types
    (checked : ∀ equation ∈ equations, ∃ (context : String → Option Atom) (type : Atom),
      Typed declarations equations context equation.2 type ∧
        PrincipalPattern declarations equations equation context type)
    (heads : HeadsStay declarations equations) {context : String → Option Atom}
    {term result type : Atom} (step : Step equations term result)
    (typed : Typed declarations equations context term type) :
    Typed declarations equations context result type :=
  subject_reduction declarations equations (rootPreserving_of_checked checked) heads step typed

/-! ## The probe programs -/

private def sym (name : String) : Atom := .symbol name

private def app (head : String) (arguments : List Atom) : Atom :=
  .expression (.symbol head :: arguments)

/-- `(: Refl (-> (: $x $a) (Equal $x $x)))` and `(: fact Fact)`. -/
def reflDeclarations : String → Option DependentDeclaration
  | "fact" => some (.plain (sym "Fact"))
  | "Refl" => some (.telescope [("x", .var "a")] (app "Equal" [.var "x", .var "x"]))
  | _ => none

/-- **Rule 1.** `(Refl fact)` has the type `(Equal fact fact)`, which mentions the argument,
where a non-dependent `(-> $a (Equal $a $a))` gives `(Equal Fact Fact)`. -/
theorem refl_fact :
    Typed reflDeclarations [] closed (app "Refl" [sym "fact"]) (app "Equal" [sym "fact", sym "fact"]) := by
  have typed := Typed.application (declarations := reflDeclarations) (equations := [])
    (context := closed) (name := "Refl") (binders := [("x", .var "a")])
    (result := app "Equal" [.var "x", .var "x"]) (arguments := [sym "fact"])
    (fun _ => sym "Fact") rfl rfl (by
      intro index inBinders _
      simp only [List.length_cons, List.length_nil] at inBinders
      obtain rfl : index = 0 := by omega
      have constant := Typed.constant (declarations := reflDeclarations) (equations := [])
        (context := closed) (name := "fact") (type := sym "Fact") (fun _ => sym "Fact") rfl
      simpa [sym, applyTypeValuation, telescopeValuation] using constant)
  simpa [app, sym, applyTypeValuation, telescopeValuation] using typed

/-- `(: Nat Type) (: Z Nat) (: h (-> (F True) Nat))` with `(= (F True) Nat)`. -/
def conversionDeclarations : String → Option DependentDeclaration
  | "Z" => some (.plain (sym "Nat"))
  | "h" => some (.telescope [("x", app "F" [sym "True"])] (sym "Nat"))
  | _ => none

/-- The program's one equation, `(= (F True) Nat)`. -/
def conversionEquations : List Equation := [(app "F" [sym "True"], sym "Nat")]

/-- **Rule 2.** `(h Z)` has the type `Nat`: `Z : Nat` is accepted for `(F True)` by
conversion. -/
theorem h_Z :
    Typed conversionDeclarations conversionEquations closed (app "h" [sym "Z"]) (sym "Nat") := by
  have computes : Conv conversionEquations (sym "Nat") (app "F" [sym "True"]) :=
    .symm (.step (.root ⟨(app "F" [sym "True"], sym "Nat"), by simp [conversionEquations],
      fun _ => sym "Nat", by simp [app, sym, applyTypeValuation],
      by simp [sym, applyTypeValuation]⟩))
  have typed := Typed.application (declarations := conversionDeclarations)
    (equations := conversionEquations) (context := closed) (name := "h")
    (binders := [("x", app "F" [sym "True"])]) (result := sym "Nat") (arguments := [sym "Z"])
    (fun name => .var name) rfl rfl (by
      intro index inBinders _
      simp only [List.length_cons, List.length_nil] at inBinders
      obtain rfl : index = 0 := by omega
      have constant := Typed.constant (declarations := conversionDeclarations)
        (equations := conversionEquations) (context := closed) (name := "Z") (type := sym "Nat")
        (fun name => .var name) rfl
      have converted := Typed.conversion (by simpa [sym, applyTypeValuation] using constant) computes
      simpa [app, sym, applyTypeValuation, telescopeValuation] using converted)
  simpa [app, sym, applyTypeValuation, telescopeValuation] using typed

/-- `Cons : (-> (: $h $t) (: $tl (Vec $t $n)) (Vec $t (S $n)))` and
`drop : (-> (: $v (Vec $t (S $n))) (Vec $t $n))`. -/
def vectorDeclarations : String → Option DependentDeclaration
  | "Cons" => some (.telescope [("h", .var "t"), ("tl", app "Vec" [.var "t", .var "n"])]
      (app "Vec" [.var "t", app "S" [.var "n"]]))
  | "drop" => some (.telescope [("v", app "Vec" [.var "t", app "S" [.var "n"]])]
      (app "Vec" [.var "t", .var "n"]))
  | _ => none

/-- The pattern context of `(drop (Cons $h $tl))`: `$h : $t` and `$tl : (Vec $t $n)`. -/
def dropContext : String → Option Atom
  | "h" => some (.var "t")
  | "tl" => some (app "Vec" [.var "t", .var "n"])
  | _ => none

/-- **Rule 3.** `(= (drop (Cons $h $tl)) $tl)` is checked: `Cons`'s type refines the pattern
variable `$tl` to `(Vec $t $n)`, the result type `drop` declares. -/
theorem drop_checked :
    EquationChecked vectorDeclarations [] (app "drop" [app "Cons" [.var "h", .var "tl"]], .var "tl") := by
  refine ⟨"drop", [app "Cons" [.var "h", .var "tl"]],
    [("v", app "Vec" [.var "t", app "S" [.var "n"]])], app "Vec" [.var "t", .var "n"], dropContext,
    rfl, rfl, rfl, ?_, ?_⟩
  rotate_left
  · simpa [app, applyTypeValuation, telescopeValuation] using
      Typed.var (declarations := vectorDeclarations) (equations := []) (context := dropContext)
        (name := "tl") (type := app "Vec" [.var "t", .var "n"]) rfl
  intro index inBinders _
  simp only [List.length_cons, List.length_nil] at inBinders
  obtain rfl : index = 0 := by omega
  have cons := Typed.application (declarations := vectorDeclarations) (equations := [])
    (context := dropContext) (name := "Cons")
    (binders := [("h", .var "t"), ("tl", app "Vec" [.var "t", .var "n"])])
    (result := app "Vec" [.var "t", app "S" [.var "n"]]) (arguments := [.var "h", .var "tl"])
    (fun name => .var name) rfl rfl (by
      intro index inBinders _
      simp only [List.length_cons, List.length_nil] at inBinders
      have : index = 0 ∨ index = 1 := by omega
      rcases this with rfl | rfl
      · simpa [app, applyTypeValuation, telescopeValuation] using
          Typed.var (declarations := vectorDeclarations) (equations := []) (context := dropContext)
            (name := "h") (type := .var "t") rfl
      · simpa [app, applyTypeValuation, telescopeValuation] using
          Typed.var (declarations := vectorDeclarations) (equations := []) (context := dropContext)
            (name := "tl") (type := app "Vec" [.var "t", .var "n"]) rfl)
  simpa [app, applyTypeValuation, telescopeValuation] using cons

/-! ## Coherence -/

/-- Rewriting by no equations does nothing. -/
theorem Step.not_nil {term result : Atom} : ¬ Step [] term result := by
  intro step
  induction step with
  | root root => obtain ⟨_, member, _⟩ := root; simp at member
  | inside _ _ ih => exact ih

/-- Without equations, conversion is equality. -/
theorem Conv.eq_of_nil {left right : Atom} (conv : Conv [] left right) : left = right := by
  induction conv with
  | step step => exact absurd step Step.not_nil
  | refl atom => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Rewriting in any number of steps. -/
inductive Star (equations : List Equation) : Atom → Atom → Prop where
  | refl (atom : Atom) : Star equations atom atom
  | step {first second last : Atom} :
      Step equations first second → Star equations second last → Star equations first last

theorem Star.trans {first middle last : Atom} (head : Star equations first middle)
    (tail : Star equations middle last) : Star equations first last := by
  induction head with
  | refl => exact tail
  | step step _ ih => exact .step step (ih tail)

theorem Star.conv {first last : Atom} (star : Star equations first last) :
    Conv equations first last := by
  induction star with
  | refl atom => exact .refl atom
  | step step _ ih => exact .trans (.step step) ih

variable (equations) in
/-- The program's rewriting is confluent: two ways of rewriting a term meet again. -/
def Confluent : Prop :=
  ∀ (atom left right : Atom), Star equations atom left → Star equations atom right →
    ∃ meet, Star equations left meet ∧ Star equations right meet

/-- **Coherence.** For a confluent program, convertible types rewrite to a common type. -/
theorem Conv.joinable_of_confluent (confluent : Confluent equations) {left right : Atom}
    (conv : Conv equations left right) :
    ∃ meet, Star equations left meet ∧ Star equations right meet := by
  induction conv with
  | @step left right step => exact ⟨right, .step step (.refl _), .refl _⟩
  | refl atom => exact ⟨atom, .refl _, .refl _⟩
  | symm _ ih =>
      obtain ⟨meet, left, right⟩ := ih
      exact ⟨meet, right, left⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨first, leftFirst, middleFirst⟩ := ih₁
      obtain ⟨second, middleSecond, rightSecond⟩ := ih₂
      obtain ⟨meet, firstMeet, secondMeet⟩ := confluent _ _ _ middleFirst middleSecond
      exact ⟨meet, leftFirst.trans firstMeet, rightSecond.trans secondMeet⟩

variable (equations) in
/-- A type is normal when no equation rewrites it. -/
def Normal (atom : Atom) : Prop := ∀ result, ¬ Step equations atom result

theorem Star.eq_of_normal {first last : Atom} (normal : Normal equations first)
    (star : Star equations first last) : first = last := by
  cases star with
  | refl => rfl
  | step step _ => exact absurd step (normal _)

/-- For a confluent program, distinct normal types are not convertible: conversion never
identifies `(Equal 1 1)` with `(Equal 1 2)`, or `Z` with `(S Z)`. HE converts a type by its unique
normal form, which is this joinability. -/
theorem Conv.eq_of_normal (confluent : Confluent equations) {left right : Atom}
    (normalLeft : Normal equations left) (normalRight : Normal equations right)
    (conv : Conv equations left right) : left = right := by
  obtain ⟨meet, leftMeet, rightMeet⟩ := conv.joinable_of_confluent confluent
  rw [leftMeet.eq_of_normal normalLeft, rightMeet.eq_of_normal normalRight]

/-- A typed constant has an instance of its declared type, up to conversion. -/
theorem Typed.symbol_inv {context : String → Option Atom} {name : String} {type : Atom}
    (typed : Typed declarations equations context (.symbol name) type) :
    ∃ (declared : Atom) (implicit : String → Atom),
      declarations name = some (.plain declared) ∧
        Conv equations (applyTypeValuation implicit declared) type := by
  generalize hterm : Atom.symbol name = term at typed
  induction typed with
  | var _ => cases hterm
  | constant implicit lookup =>
      cases hterm
      exact ⟨_, implicit, lookup, .refl _⟩
  | application _ _ _ _ _ => cases hterm
  | tuple _ _ _ _ => cases hterm
  | conversion _ conv ih =>
      obtain ⟨declared, implicit, lookup, conv'⟩ := ih hterm
      exact ⟨declared, implicit, lookup, .trans conv' conv⟩

/-- A typed variable has its context's type, up to conversion. -/
theorem Typed.var_inv {context : String → Option Atom} {name : String} {type : Atom}
    (typed : Typed declarations equations context (.var name) type) :
    ∃ declared, context name = some declared ∧ Conv equations declared type := by
  generalize hterm : Atom.var name = term at typed
  induction typed with
  | var lookup =>
      cases hterm
      exact ⟨_, lookup, .refl _⟩
  | constant _ _ => cases hterm
  | application _ _ _ _ _ => cases hterm
  | tuple _ _ _ _ => cases hterm
  | conversion _ conv ih =>
      obtain ⟨declared, lookup, conv'⟩ := ih hterm
      exact ⟨declared, lookup, .trans conv' conv⟩

/-! ## Rigid equations -/

/-- `(: Z Nat)`, `Refl : (-> (: $y $a) (Equal $y $y))`, `dep : (-> (: $x Nat) (Equal $x $x))`
and `poly : (-> (: $x $t) $t)`. -/
def rigidDeclarations : String → Option DependentDeclaration
  | "Z" => some (.plain (sym "Nat"))
  | "Refl" => some (.telescope [("y", .var "a")] (app "Equal" [.var "y", .var "y"]))
  | "dep" => some (.telescope [("x", sym "Nat")] (app "Equal" [.var "x", .var "x"]))
  | "poly" => some (.telescope [("x", .var "t")] (.var "t"))
  | _ => none

/-- **A dependent body must work for every index.** `(= (dep $n) (Refl Z))` is not checked:
the body has the type `(Equal Z Z)`, the pattern `(Equal $n $n)`, and `$n` is not `Z`. -/
theorem dep_Z_not_checked :
    ¬ EquationChecked rigidDeclarations [] (app "dep" [.var "n"], app "Refl" [sym "Z"]) := by
  rintro ⟨name, arguments, binders, result, context, shape, lookup, _, _, body⟩
  simp only [app, Atom.expression.injEq, List.cons.injEq, Atom.symbol.injEq] at shape
  obtain ⟨rfl, rfl⟩ := shape
  simp only [rigidDeclarations, Option.some.injEq, DependentDeclaration.telescope.injEq] at lookup
  obtain ⟨rfl, rfl⟩ := lookup
  rcases body.expression_inv with
    ⟨name', arguments', binders', result', implicit, shape', lookup', _, _, conv⟩ |
    ⟨types, lengths, premises, _⟩
  rotate_left
  · -- `Refl` has no type of its own, so `(Refl Z)` is not a tuple.
    have head := premises 0 (by simp) (by simp at lengths; omega)
    obtain ⟨declared, _, lookup', _⟩ := Typed.symbol_inv (by simpa using head)
    simp [rigidDeclarations] at lookup'
  simp only [sym, List.cons.injEq, Atom.symbol.injEq] at shape'
  obtain ⟨rfl, rfl⟩ := shape'
  simp only [rigidDeclarations, Option.some.injEq, DependentDeclaration.telescope.injEq] at lookup'
  obtain ⟨rfl, rfl⟩ := lookup'
  have := conv.eq_of_nil
  simp [app, applyTypeValuation, telescopeValuation] at this

/-- **A polymorphic body must work for every type.** `(= (poly $x) Z)` is not checked: the
declaration promises the type `$t` for every `$t`, and `Z` has the type `Nat`. -/
theorem poly_Z_not_checked :
    ¬ EquationChecked rigidDeclarations [] (app "poly" [.var "x"], sym "Z") := by
  rintro ⟨name, arguments, binders, result, context, shape, lookup, _, _, body⟩
  simp only [app, Atom.expression.injEq, List.cons.injEq, Atom.symbol.injEq] at shape
  obtain ⟨rfl, rfl⟩ := shape
  simp only [rigidDeclarations, Option.some.injEq, DependentDeclaration.telescope.injEq] at lookup
  obtain ⟨rfl, rfl⟩ := lookup
  obtain ⟨declared, implicit, lookup', conv⟩ := body.symbol_inv
  simp only [sym, rigidDeclarations, Option.some.injEq, DependentDeclaration.plain.injEq] at lookup'
  subst lookup'
  have := conv.eq_of_nil
  simp [applyTypeValuation, telescopeValuation] at this

/-! ## Tuples -/

/-- `(: a A)`, `needA : (-> (: $z A) B)` and `swap : (-> (: $p ($a $b)) ($b $a))`. -/
def tupleDeclarations : String → Option DependentDeclaration
  | "a" => some (.plain (sym "A"))
  | "needA" => some (.telescope [("z", sym "A")] (sym "B"))
  | "swap" => some (.telescope [("p", .expression [.var "a", .var "b"])]
      (.expression [.var "b", .var "a"]))
  | _ => none

/-- `$x : A`. -/
def needAContext : String → Option Atom
  | "x" => some (sym "A")
  | _ => none

/-- **Tuples.** `((needA $x) $x)` has the type `(B A)`: both parts use `$x` at the type `A`. -/
theorem needA_tuple :
    Typed tupleDeclarations [] needAContext (.expression [app "needA" [.var "x"], .var "x"])
      (.expression [sym "B", sym "A"]) := by
  have var : Typed tupleDeclarations [] needAContext (.var "x") (sym "A") := .var rfl
  have call := Typed.application (declarations := tupleDeclarations) (equations := [])
    (context := needAContext) (name := "needA") (binders := [("z", sym "A")]) (result := sym "B")
    (arguments := [.var "x"]) (fun name => .var name) rfl rfl (by
      intro index inBinders _
      simp only [List.length_cons, List.length_nil] at inBinders
      obtain rfl : index = 0 := by omega
      simpa [sym, applyTypeValuation, telescopeValuation] using var)
  refine .tuple (by simp) rfl ?_
  intro index inItems _
  simp only [List.length_cons, List.length_nil] at inItems
  have : index = 0 ∨ index = 1 := by omega
  rcases this with rfl | rfl
  · simpa [app, sym, applyTypeValuation, telescopeValuation] using call
  · simpa using var

/-- The pattern context of `(swap ($x $y))`: `$x : $a` and `$y : $b`. -/
def swapContext : String → Option Atom
  | "x" => some (.var "a")
  | "y" => some (.var "b")
  | _ => none

/-- A pair of variables has the pair of their types. -/
theorem Typed.var_pair {context : String → Option Atom} {first second : String}
    {firstType secondType : Atom} (typedFirst : context first = some firstType)
    (typedSecond : context second = some secondType) :
    Typed declarations equations context (.expression [.var first, .var second])
      (.expression [firstType, secondType]) := by
  refine .tuple (by simp) rfl ?_
  intro index inItems _
  simp only [List.length_cons, List.length_nil] at inItems
  have : index = 0 ∨ index = 1 := by omega
  rcases this with rfl | rfl
  · simpa using Typed.var (declarations := declarations) (equations := equations) typedFirst
  · simpa using Typed.var (declarations := declarations) (equations := equations) typedSecond

/-- Without equations, a pair of variables has exactly the pair of their types. -/
theorem Typed.var_pair_inv {context : String → Option Atom} {first second : String} {type : Atom}
    (typed : Typed declarations [] context (.expression [.var first, .var second]) type) :
    ∃ firstType secondType, context first = some firstType ∧ context second = some secondType ∧
      type = .expression [firstType, secondType] := by
  rcases typed.expression_inv with ⟨_, _, _, _, _, shape, _⟩ | ⟨types, lengths, premises, conv⟩
  · simp at shape
  · obtain ⟨firstType, secondType, rfl⟩ := List.length_eq_two.mp lengths.symm
    obtain ⟨first', lookupFirst, convFirst⟩ := (premises 0 (by simp) (by simp)).var_inv
    obtain ⟨second', lookupSecond, convSecond⟩ := (premises 1 (by simp) (by simp)).var_inv
    rw [convFirst.eq_of_nil] at lookupFirst
    rw [convSecond.eq_of_nil] at lookupSecond
    exact ⟨firstType, secondType, lookupFirst, lookupSecond, conv.eq_of_nil.symm⟩

/-- **Tuples in patterns.** `(= (swap ($x $y)) ($y $x))` is checked. -/
theorem swap_checked :
    EquationChecked tupleDeclarations []
      (app "swap" [.expression [.var "x", .var "y"]], .expression [.var "y", .var "x"]) := by
  refine ⟨"swap", [.expression [.var "x", .var "y"]], [("p", .expression [.var "a", .var "b"])],
    .expression [.var "b", .var "a"], swapContext, rfl, rfl, rfl, ?_, ?_⟩
  · intro index inBinders _
    simp only [List.length_cons, List.length_nil] at inBinders
    obtain rfl : index = 0 := by omega
    simpa [applyTypeValuation, telescopeValuation] using
      Typed.var_pair (declarations := tupleDeclarations) (equations := [])
        (context := swapContext) (first := "x") (second := "y") rfl rfl
  · simpa [applyTypeValuation, telescopeValuation] using
      Typed.var_pair (declarations := tupleDeclarations) (equations := [])
        (context := swapContext) (first := "y") (second := "x") rfl rfl

/-- **Tuples in patterns, refuting.** `(= (swap ($x $y)) ($x $y))` is not checked: the pattern
gives `$x` the type `$a`, and the body needs it at `$b`. -/
theorem swap_same_not_checked :
    ¬ EquationChecked tupleDeclarations []
      (app "swap" [.expression [.var "x", .var "y"]], .expression [.var "x", .var "y"]) := by
  rintro ⟨name, arguments, binders, result, context, shape, lookup, _, patterns, body⟩
  simp only [app, Atom.expression.injEq, List.cons.injEq, Atom.symbol.injEq] at shape
  obtain ⟨rfl, rfl⟩ := shape
  simp only [tupleDeclarations, Option.some.injEq, DependentDeclaration.telescope.injEq] at lookup
  obtain ⟨rfl, rfl⟩ := lookup
  have pattern := patterns 0 (by simp) (by simp)
  simp only [applyTypeValuation, telescopeValuation, List.map_cons, List.map_nil,
    List.getElem_cons_zero] at pattern body
  obtain ⟨x, y, lookupX, _, typeOfPattern⟩ := Typed.var_pair_inv pattern
  obtain ⟨x', y', lookupX', _, typeOfBody⟩ := Typed.var_pair_inv body
  simp only [Atom.expression.injEq, List.cons.injEq] at typeOfPattern typeOfBody
  obtain ⟨patternX, -⟩ := typeOfPattern
  obtain ⟨bodyX, -⟩ := typeOfBody
  subst patternX bodyX
  rw [lookupX] at lookupX'
  simp at lookupX'

/-! ## Let -/

/-- Rewriting by some equations is rewriting by more. -/
theorem Step.mono {equations' : List Equation} (subset : ∀ equation ∈ equations, equation ∈ equations')
    {term result : Atom} (step : Step equations term result) : Step equations' term result := by
  induction step with
  | root root =>
      obtain ⟨equation, member, valuation, rfl, rfl⟩ := root
      exact .root ⟨equation, subset equation member, valuation, rfl, rfl⟩
  | inside inItems _ ih => exact .inside inItems ih

theorem Conv.mono {equations' : List Equation} (subset : ∀ equation ∈ equations, equation ∈ equations')
    {left right : Atom} (conv : Conv equations left right) : Conv equations' left right := by
  induction conv with
  | step step => exact .step (step.mono subset)
  | refl atom => exact .refl atom
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- **Weakening.** A typing survives adding declarations and equations to the program. -/
theorem Typed.weaken {declarations' : String → Option DependentDeclaration}
    {equations' : List Equation}
    (agree : ∀ name declaration, declarations name = some declaration →
      declarations' name = some declaration)
    (subset : ∀ equation ∈ equations, equation ∈ equations')
    {context : String → Option Atom} {term type : Atom}
    (typed : Typed declarations equations context term type) :
    Typed declarations' equations' context term type := by
  induction typed with
  | var lookup => exact .var lookup
  | constant implicit lookup => exact .constant implicit (agree _ _ lookup)
  | application implicit lookup lengths _ ih =>
      exact .application implicit (agree _ _ lookup) lengths ih
  | tuple nonempty lengths _ ih => exact .tuple nonempty lengths ih
  | conversion _ conv ih => exact .conversion ih (conv.mono subset)

/-- The valuation giving `bound` the value `value`, and every other variable itself. -/
def bindValue (bound : String) (value : Atom) (name : String) : Atom :=
  if name = bound then value else .var name

/-- The context with `bound : type` added. -/
def extend (context : String → Option Atom) (bound : String) (type : Atom) (name : String) :
    Option Atom :=
  if name = bound then some type else context name

/-- The program's declarations with `lifted : (-> (: $bound type) result)` added. -/
def liftLet (declarations : String → Option DependentDeclaration) (lifted bound : String)
    (type result : Atom) (name : String) : Option DependentDeclaration :=
  if name = lifted then some (.telescope [(bound, type)] result) else declarations name

theorem telescopeValuation_single (bound : String) (type value : Atom) :
    telescopeValuation (fun name => .var name) [(bound, type)] [value] = bindValue bound value := by
  funext name
  simp only [telescopeValuation, bindValue]

/-- **Let is an application.** HE types `(let $x value body)` with `value : A` and `body : T`
under `$x : A` as the application of a fresh function `k : (-> (: $x A) T)` to `value`. In the
program with `k` and its equation `(= (k $x) body)` added, the equation is checked, the
application has the let's type, `T` with `value` for `$x`, and it steps to the let's result, the
body with `value` for `$x`. -/
theorem let_as_application {lifted bound : String} {value body valueType bodyType : Atom}
    {context : String → Option Atom} (fresh : declarations lifted = none)
    (avoids : applyTypeValuation (bindValue bound value) valueType = valueType)
    (typedValue : Typed declarations equations context value valueType)
    (typedBody : Typed declarations equations (extend context bound valueType) body bodyType) :
    EquationChecked (liftLet declarations lifted bound valueType bodyType)
        ((app lifted [.var bound], body) :: equations) (app lifted [.var bound], body) ∧
      Typed (liftLet declarations lifted bound valueType bodyType)
        ((app lifted [.var bound], body) :: equations) context (app lifted [value])
        (applyTypeValuation (bindValue bound value) bodyType) ∧
      Step ((app lifted [.var bound], body) :: equations) (app lifted [value])
        (applyTypeValuation (bindValue bound value) body) := by
  have agree : ∀ name declaration, declarations name = some declaration →
      liftLet declarations lifted bound valueType bodyType name = some declaration := by
    intro name declaration lookup
    have : name ≠ lifted := by rintro rfl; simp [fresh] at lookup
    simp [liftLet, this, lookup]
  have subset : ∀ equation ∈ equations, equation ∈ (app lifted [.var bound], body) :: equations :=
    fun _ member => List.mem_cons_of_mem _ member
  have lookup : liftLet declarations lifted bound valueType bodyType lifted =
      some (.telescope [(bound, valueType)] bodyType) := by simp [liftLet]
  have identity : bindValue bound (.var bound) = fun name => .var name := by
    funext name
    by_cases same : name = bound <;> simp [bindValue, same]
  refine ⟨⟨lifted, [.var bound], [(bound, valueType)], bodyType, extend context bound valueType,
    rfl, lookup, rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro index inBinders _
    simp only [List.length_cons, List.length_nil] at inBinders
    obtain rfl : index = 0 := by omega
    rw [telescopeValuation_single, identity]
    simpa using Typed.var (declarations := liftLet declarations lifted bound valueType bodyType)
      (equations := (app lifted [.var bound], body) :: equations)
      (context := extend context bound valueType) (name := bound) (type := valueType)
      (by simp [extend])
  · rw [telescopeValuation_single, identity]
    simpa using typedBody.weaken agree subset
  · have typed := Typed.application (declarations := liftLet declarations lifted bound valueType bodyType)
      (equations := (app lifted [.var bound], body) :: equations) (context := context)
      (fun name => .var name) lookup (by rfl : [(bound, valueType)].length = [value].length) (by
        intro index inBinders _
        simp only [List.length_cons, List.length_nil] at inBinders
        obtain rfl : index = 0 := by omega
        rw [telescopeValuation_single]
        simpa [avoids] using typedValue.weaken agree subset)
    rw [telescopeValuation_single] at typed
    simpa [app] using typed
  · exact .root ⟨(app lifted [.var bound], body), by simp, bindValue bound value,
      by simp [app, applyTypeValuation, bindValue], rfl⟩

end Mettapedia.Languages.MeTTa.HE.DependentTyping
