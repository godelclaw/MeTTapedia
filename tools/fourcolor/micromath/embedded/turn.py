"""A concrete obstruction to extending the fixed-root guarantee to nineteen."""

import json
from pathlib import Path
from circuit import Terms, Order, TRUE, FALSE, RULES, AND
from sphere import encode, colour, require, run


def turn(base):
    stars = json.loads((Path(__file__).parent / "turn19.json").read_text())
    t = Terms(base, 19)
    nodes = []
    outcomes = []
    for first in (1, 2):
        names, edges, faces = encode(stars, 0, first)
        t.inputs = {k: TRUE if k in edges or k in faces else FALSE for k in t.inputs}
        o = Order(t, 19)
        rules = [run(19, edges, *policy) for policy in RULES]
        outcomes.append(
            {
                "start": first,
                "names": names,
                "lengths": list(map(len, rules)),
                "reconstruction": colour(stars, 0, first),
            }
        )
        if first == 1:
            require(not outcomes[-1]["reconstruction"], "all ten should fail")
            nodes.append(o.bad)
        else:
            require(outcomes[-1]["reconstruction"][0] == 1, "first schedule should finish")
            valid = t.conjoin([o.sym(x) for x in o.constraints[: o.before]])
            first_failure = o.sym(o.constraints[o.before])
            nodes.append(t.define(AND, valid, t.neg(first_failure)))
    return t.dump(t.conjoin(nodes)), outcomes
