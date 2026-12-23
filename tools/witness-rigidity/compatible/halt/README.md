# Which machine fields must a bounded observer inspect?

Consider the [OpenGoat output question](https://opengoat.com/c/pnp/t/8f89396dfe8ae4a9ece1dc911926a06ff6ff811d26d7cb817a94bf79b395f176). There are two contracts. They lead to **different correct observers**.

| Given | Sufficient observation at time $m$ |
| --- | --- |
| An arbitrary machine, with exact agreement required for all concrete output claims | Halt flag, equality of the internal state with its initial value, emptiness of every other stack, contents of the designated output stack |
| A guarantee that this run eventually produces a valid concrete output | Halt flag and designated stack alone, even at deadlines earlier than the guarantee |

Both observations use a clock that holds the first halted configuration. The second requires no test for equality on states or on tape symbols. [HaltTransport](../../../../lean/mettapedia/Mettapedia/Computability/HaltTransport.lean) proves both a necessary and sufficient condition for that simplification and the exact behavior of the weaker observer on every certified computation.

## Why the contracts differ

Mathlib's [TM2OutputsInTime and haltList](https://github.com/leanprover-community/mathlib4/blob/85e3a25e006c35636f0e53b0e9296caca2685bc0/Mathlib/Computability/TuringMachine/Computable.lean#L109-L138) use [EvalsToInTime](https://github.com/leanprover-community/mathlib4/blob/85e3a25e006c35636f0e53b0e9296caca2685bc0/Mathlib/Computability/StateTransition.lean#L253-L267). The witness stores a number of steps $n\le m$ and an equality of optional configurations. The Lean statements below use `Nonempty` to express existence of such data. The concrete decoder also [recovers the data itself](../../../../lean/mettapedia/Mettapedia/Computability/HaltReadout.lean) in `witness`.

For a target `some w`, the target configuration has label `none`, variable value `initialState`, list $w$ on stack $k_1$ and empty lists everywhere else. This includes the input stack when $k_0\ne k_1$. To recover the output list one can return it without testing symbol equality. Comparing that result with a supplied word is a separate operation. The only internal-state predicate required for a total decoder is equality with the initial state. Conversely, [state_test](../../../../lean/mettapedia/Mettapedia/Computability/HaltReadout.lean) extracts such a predicate from any correct decoder on all configurations.

The [step function](https://github.com/leanprover-community/mathlib4/blob/85e3a25e006c35636f0e53b0e9296caca2685bc0/Mathlib/Computability/TuringMachine/StackTuringMachine.lean#L155-L174) maps a configuration with no label to the outer `none`. Every further ordinary step stays there. This yields three consequences.

* Iterating the ordinary step to **exactly** the bound can erase an earlier valid answer. [The clock](../../../../lean/mettapedia/Mettapedia/Computability/HaltClock.lean) instead holds the last configuration.
* The outer target `none` at bound $m+1$ holds exactly when the held configuration at $m$ has no label. It is impossible at bound zero. It can coexist with a concrete output at bound $m$, and can also follow a halt that fails the full output test.
* A previously halted configuration cannot be repaired later. Under a guarantee of eventual valid output, **every** earlier stop must already be the unique clean stop. This is the reason projection becomes exact on that domain.

For an arbitrary fixed input the precise criterion is that every reached halt has the initial internal state and empty non-output stacks. It includes a run that never halts. [profile_iff](../../../../lean/mettapedia/Mettapedia/Computability/HaltProfile.lean) proves that the pair consisting of the halt flag and optional clean output preserves exactly the concrete-output tests at $m$ and the outer absence test at $m+1$.

## Transport to a certified machine

For any `a : Turing.TM2ComputableInTime ea eb f`, let $n$ be the step count in its proof on $x$. Feed just the machine and alphabet equivalences, $ea(x)$ and the deadline $t$ to `reply`. It returns

$$
\begin{cases}
\mathrm{none} & t<n,\\
\mathrm{some}(eb(f(x))) & n\le t.
\end{cases}
$$

The result holds for arbitrary encoding functions and follows in [exact_reply and eventual](../../../../lean/mettapedia/Mettapedia/Computability/HaltTransport.lean) by transporting [first_stop and project_eq](../../../../lean/mettapedia/Mettapedia/Computability/HaltCertified.lean). In particular $t\ge a.\mathrm{time}(|ea(x)|)$ suffices. The reader receives the machine directly. Encoding machines, implementing a universal simulator and proving a polynomial simulation overhead are separate questions.

## Controls and reproduction

[Three one-step examples](../../../../lean/mettapedia/Mettapedia/Computability/HaltControls.lean) all halt with the empty list on the output stack. One is valid. In the second the input stack is still occupied. In the third the internal state is wrong. The projected reader returns the empty list on all three. The full reader detects both failures. The tests also include an early halt held through later clock ticks.

[All audited declarations](Bridge.lean) are in the namespace `Mettapedia.Computability.Halt`. From the Lean project run

```sh
lake build Mettapedia.Computability.HaltTransport
lake env lean ../../tools/witness-rigidity/compatible/halt/Bridge.lean
```

The following Lean examples evaluate the observations and the encoded reply of the identity machine.

```lean
import Mettapedia.Computability.HaltTransport
open Mettapedia.Computability.Halt Turing

def demo (v : Bool) (x : List Bool) (n : ℕ) : Bool × Option (List Bool) :=
  profile (probe v) Bool.not x n

#eval [demo false [] 0, demo false [] 1, demo false [] 9,
       demo true [] 1, demo false [true] 9]
#eval [project (probe true) [] 2, project (probe false) [false] 1]

def identityMachine : TM2ComputableAux Bool Bool where
  tm := idComputer Bool
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

#eval (List.range 5).map (reply identityMachine [true,false])
```
